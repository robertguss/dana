#![forbid(unsafe_code)]

#[path = "dry_run_render.rs"]
mod render;

use crate::db::DbBinding;
use crate::formats::fs_safe::{FileIdentity, HostFs};
use crate::formats::{ExactKeySet, StreamSinks, encode_payload_key};
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::runtime::args::{PreviewMode, RunConfig, parse_dry_run_args};
use crate::runtime::db_session::{DbReadSessions, DbTableTarget};
use crate::runtime::loader::load_entry_workspace;
use crate::runtime::preflight::{
    PreparedResources, prepare_resources, read_file_source, validate_supported_adapters,
};
use crate::runtime::{
    build_operator_secret_rules, redact_operator_diagnostic_with, redact_operator_error_with,
};
use crate::secret::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
use crate::vm::budget::{DEFAULT_MAX_MEMORY_BYTES, MemoryReservation, VmMemoryBudget, batch_bytes};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::{PushFlow, VmError};
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use dana_core::discover::catalog::entry_tags_within_grant;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::{ColLock, EntryLock, SchemaLock};
use dana_core::ir::integrity::job_outcome;
use dana_core::ir::{
    Adapter, Code, Context, Destination, Grant, Payload, Program, Sink, Source, TagSet, Target,
    Trust, Value, Wire,
};
use dana_core::oracle::observer::{StructurePolicy, TableVisibility, table_visibility};
use render::{
    HumanUpsertDiff, MAX_DIFF_SAMPLES, MAX_PREVIEW_ROWS, UpsertSample, render_human_sink_preview,
    render_sink_preview_bounded,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{self, Write};
use std::rc::Rc;

pub const PROTECTED_DRY_RUN_ACK: &str = "dry-run: protected transcript withheld\n";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DryRunUpsertDiff {
    pub inserts: usize,
    pub updates: usize,
    pub unchanged: usize,
}

pub fn dry_run_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_dry_run_args(rest)?;
    let out = dry_run_with_preview(&cfg.run, cfg.preview)?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn dry_run_with_config(cfg: &RunConfig) -> Result<String, String> {
    dry_run_with_preview(cfg, PreviewMode::Strict)
}

pub fn dry_run_with_preview(cfg: &RunConfig, preview: PreviewMode) -> Result<String, String> {
    if cfg.allow_export {
        return Err("--allow-export is not permitted on dry-run".into());
    }
    let secret_rules = build_operator_secret_rules(cfg);
    let bundle = load_entry_workspace(&cfg.file)
        .map_err(|e| redact_operator_error_with(&e, &secret_rules))?;
    dry_run_bundle_with_preview(&bundle, cfg, preview)
}

pub fn dry_run_source_with_config(bytes: &[u8], cfg: &RunConfig) -> Result<String, String> {
    dry_run_bundle_with_preview(
        &SourceBundle::unnamed(bytes.to_vec()),
        cfg,
        PreviewMode::Strict,
    )
}

pub fn dry_run_bundle_with_preview(
    bundle: &SourceBundle,
    cfg: &RunConfig,
    preview: PreviewMode,
) -> Result<String, String> {
    if cfg.allow_export {
        return Err("--allow-export is not permitted on dry-run".into());
    }
    let secret_rules = build_operator_secret_rules(cfg);
    let unit = check_bundle(bundle, &cfg.params, &cfg.policy, cfg.lock.as_ref())
        .map_err(|d| redact_operator_diagnostic_with(&d.render(), &secret_rules))?;

    validate_supported_adapters(&unit.program, cfg)
        .map_err(|m| redact_operator_error_with(&m, &secret_rules))?;
    let upsert_conflict =
        dana_core::frontend::policy::upsert_conflict_outcome(&unit.program, cfg.lock.as_ref());
    let is_protected = !job_outcome(&unit.program)
        .join(&upsert_conflict)
        .within(&Vec::new())
        || !unit.context.approvals.is_empty();
    if is_protected && preview == PreviewMode::Strict {
        let _ = prepare_resources(&unit.program, cfg, true)
            .map_err(|m| redact_operator_error_with(&m, &secret_rules))?;
        return Ok(PROTECTED_DRY_RUN_ACK.to_owned());
    }
    let mut host = prepare_dry_run_host(cfg, &unit.program, &unit.context, preview)
        .map_err(|m| redact_operator_error_with(&m, &secret_rules))?;
    match execute_dry_run_live(&mut host, &unit.program, &unit.context, preview) {
        Ok(rendered) => Ok(rendered),
        Err(msg) => Err(redact_operator_error_with(&msg, &secret_rules)),
    }
}

fn entry_has_secret(entry: &EntryLock) -> bool {
    entry.row.iter().any(|t| t == "secret")
        || entry.order.iter().any(|t| t == "secret")
        || entry
            .columns
            .iter()
            .any(|c| c.tags.iter().any(|t| t == "secret"))
}

fn program_touches_secret(program: &Program, lock: Option<&SchemaLock>) -> bool {
    if job_outcome(program).tags.iter().any(|t| t == "secret")
        || program
            .sources
            .iter()
            .any(|s| s.ty.1.all().tags.iter().any(|t| t == "secret"))
    {
        return true;
    }
    let Some(lock) = lock else {
        return false;
    };
    program.sources.iter().any(|s| match &s.ty.0 {
        Adapter::Db(conn, table) => lock.lookup_db(conn, table).is_some_and(entry_has_secret),
        Adapter::File(path, _) => lock.files.get(path).is_some_and(entry_has_secret),
    }) || program.sinks.iter().any(|s| match &s.ty.0 {
        Destination::DbUpsert(conn, table, _) => {
            lock.lookup_db(conn, table).is_some_and(entry_has_secret)
        }
        Destination::File(path, ..) => lock.files.get(path).is_some_and(entry_has_secret),
        Destination::Stdout => false,
    })
}

fn format_secret_dry_run_vm_err(err: VmError) -> String {
    match err {
        VmError::Code(code) => format!("dry-run failed [stage=exec code={}]", Wire::render(&code)),
        VmError::Host(_) => "dry-run failed [stage=exec code=host]".to_owned(),
        VmError::Located { location, source } => {
            let loc = dana_core::host::sanitize_display(&location);
            match *source {
                VmError::Code(code) => {
                    format!(
                        "dry-run failed [stage=exec {loc} code={}]",
                        Wire::render(&code)
                    )
                }
                _ => format!("dry-run failed [stage=exec {loc} code=host]"),
            }
        }
    }
}

#[derive(Default)]
struct CollectedSink {
    total_rows: usize,
    preview_rows: Vec<Vec<Value>>,
    diff_batches: Vec<ColumnBatch>,
}

struct DryRunHost<'a> {
    program: &'a Program,
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    plan_analysis: PlanAnalysis,
    db_sessions: DbReadSessions,
    preview: PreviewMode,
    sink_diff_allowed: Vec<bool>,
    collected: Rc<RefCell<Vec<CollectedSink>>>,
    budget: VmMemoryBudget,
}

struct DryRunSinkWriter {
    sink_idx: usize,
    collect_diff_batches: bool,
    collect_all_for_sort: bool,
    key_indices: Option<Vec<usize>>,
    seen_keys: ExactKeySet,
    total_rows: usize,
    preview_rows: Vec<Vec<Value>>,
    diff_batches: Vec<ColumnBatch>,
    collected: Rc<RefCell<Vec<CollectedSink>>>,
    mem: MemoryReservation,
}

impl LiveSinkWriter for DryRunSinkWriter {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        if batch.is_empty() {
            return Ok(());
        }
        if let Some(ref key_indices) = self.key_indices {
            for row in 0..batch.len {
                match self
                    .seen_keys
                    .insert_batch_row_tracked(&batch.cols, key_indices, row)
                {
                    None => return Err(VmError::Code(Code::Duplicate)),
                    Some(added) => self.mem.reserve(added)?,
                }
            }
        }
        self.total_rows = self.total_rows.saturating_add(batch.len);
        if self.collect_diff_batches || self.collect_all_for_sort {
            self.mem.reserve(batch_bytes(batch))?;
            self.diff_batches.push(batch.clone());
        } else if self.preview_rows.len() < MAX_PREVIEW_ROWS {
            let need = MAX_PREVIEW_ROWS - self.preview_rows.len();
            let take = need.min(batch.len);
            for r in 0..take {
                let row: Vec<Value> = batch
                    .cols
                    .iter()
                    .map(|c| Value(c.ty, c.get_payload(r)))
                    .collect();
                self.preview_rows.push(row);
            }
        }
        Ok(())
    }

    fn finish(mut self: Box<Self>) -> Result<(), VmError> {
        let mut guard = self.collected.borrow_mut();
        if let Some(slot) = guard.get_mut(self.sink_idx) {
            slot.total_rows = self.total_rows;
            slot.preview_rows = std::mem::take(&mut self.preview_rows);
            slot.diff_batches = std::mem::take(&mut self.diff_batches);
        }
        Ok(())
    }
}

fn has_allow_read_db(ctx: &Context, conn: &str, table: &str) -> bool {
    let target = Target::Db(conn.to_owned(), table.to_owned());
    ctx.grants
        .iter()
        .any(|g| matches!(g, Grant::AllowRead(t, _) if *t == target))
}

fn has_allow_read_db_covering_lock(
    ctx: &Context,
    conn: &str,
    table: &str,
    entry_lock: &EntryLock,
) -> bool {
    let target = Target::Db(conn.to_owned(), table.to_owned());
    ctx.grants.iter().any(|g| {
        if let Grant::AllowRead(t, tags) = g
            && *t == target
        {
            let set: BTreeSet<String> = tags.iter().cloned().collect();
            entry_tags_within_grant(entry_lock, &set)
        } else {
            false
        }
    })
}

fn is_public_upsert_diff_allowed(
    ctx: &Context,
    lock: Option<&SchemaLock>,
    sink: &Sink,
    conn: &str,
    table: &str,
) -> bool {
    let empty = Vec::new();
    let Some(entry_lock) = lock.and_then(|l| l.lookup_db(conn, table)) else {
        return false;
    };
    has_allow_read_db(ctx, conn, table)
        && entry_lock.row.is_empty()
        && entry_lock.row_trust == Trust::Trusted
        && entry_lock.order.is_empty()
        && entry_lock.columns.iter().all(|c| c.tags.is_empty())
        && sink.ty.1.fields.iter().all(|f| f.label.within(&empty))
        && sink.ty.1.membership.within(&empty)
        && sink.ty.1.membership.trust == Trust::Trusted
        && sink.ty.1.order.within(&empty)
        && sink.ty.1.outcome.within(&empty)
}

fn is_human_upsert_diff_allowed(
    ctx: &Context,
    lock: Option<&SchemaLock>,
    sink: &Sink,
    conn: &str,
    table: &str,
) -> bool {
    let Some(entry_lock) = lock.and_then(|l| l.lookup_db(conn, table)) else {
        return false;
    };
    let lock_has_secret = entry_lock.row.iter().any(|t| t == "secret")
        || entry_lock.order.iter().any(|t| t == "secret")
        || entry_lock
            .columns
            .iter()
            .any(|c| c.tags.iter().any(|t| t == "secret"));
    let sink_has_secret = sink.ty.1.all().tags.iter().any(|t| t == "secret");
    !lock_has_secret
        && !sink_has_secret
        && has_allow_read_db_covering_lock(ctx, conn, table, entry_lock)
}

fn is_upsert_diff_allowed(
    ctx: &Context,
    lock: Option<&SchemaLock>,
    sink: &Sink,
    conn: &str,
    table: &str,
    preview: PreviewMode,
) -> bool {
    match preview {
        PreviewMode::Strict => is_public_upsert_diff_allowed(ctx, lock, sink, conn, table),
        PreviewMode::AllowPreview => is_human_upsert_diff_allowed(ctx, lock, sink, conn, table),
    }
}

fn prepare_dry_run_host<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    ctx: &'a Context,
    preview: PreviewMode,
) -> Result<DryRunHost<'a>, String> {
    let PreparedResources {
        fs_host,
        db_resolved,
        secrets,
        file_ids: _,
    } = prepare_resources(program, cfg, true)?;

    let sink_diff_allowed: Vec<bool> = program
        .sinks
        .iter()
        .map(|sink| {
            if let Destination::DbUpsert(conn, table, _) = &sink.ty.0 {
                is_upsert_diff_allowed(ctx, cfg.lock.as_ref(), sink, conn, table, preview)
            } else {
                false
            }
        })
        .collect();

    let plan_analysis = analyze_program(program, cfg.lock.as_ref());
    let collected = Rc::new(RefCell::new(
        (0..program.sinks.len())
            .map(|_| CollectedSink::default())
            .collect(),
    ));
    Ok(DryRunHost {
        program,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        plan_analysis,
        db_sessions: DbReadSessions::default(),
        preview,
        sink_diff_allowed,
        collected,
        budget: VmMemoryBudget::new(cfg.max_memory_bytes.unwrap_or(DEFAULT_MAX_MEMORY_BYTES)),
    })
}

fn execute_dry_run_live(
    host: &mut DryRunHost<'_>,
    program: &Program,
    ctx: &Context,
    preview: PreviewMode,
) -> Result<String, String> {
    let has_secret_data = program_touches_secret(program, host.lock);
    execute_live_program(program, host, DEFAULT_BATCH_SIZE).map_err(|err| {
        if has_secret_data {
            format_secret_dry_run_vm_err(err)
        } else {
            err.into_message()
        }
    })?;

    let empty_clearance = Vec::new();
    let collected_ref = host.collected.borrow();
    let mut out = String::new();
    for (si, sink) in program.sinks.iter().enumerate() {
        let slot = &collected_ref[si];
        let full_rows =
            (!slot.diff_batches.is_empty()).then(|| batches_to_rows(&slot.diff_batches));
        let diff = if let Destination::DbUpsert(conn, table, keys) = &sink.ty.0 {
            let (binding, _) = host
                .db_resolved
                .get(conn)
                .ok_or_else(|| format!("missing DB binding for '{conn}'"))?;
            let entry_lock = host
                .lock
                .and_then(|l| l.lookup_db(conn, table))
                .ok_or_else(|| format!("missing schema.lock entry for '{conn}.{table}'"))?;
            let write_cols: Vec<String> = sink.ty.1.fields.iter().map(|f| f.name.clone()).collect();
            host.db_sessions
                .verify_upsert_target(conn, binding, table, entry_lock, &write_cols)
                .map_err(|e| {
                    if has_secret_data {
                        "dry-run failed [stage=diff code=host]".to_owned()
                    } else {
                        e
                    }
                })?;
            if host.sink_diff_allowed[si]
                && is_upsert_diff_allowed(ctx, host.lock, sink, conn, table, preview)
            {
                let incoming = full_rows.as_deref().unwrap_or(&[]);
                Some(
                    compute_readonly_upsert_diff(
                        host,
                        conn,
                        table,
                        sink,
                        keys,
                        incoming,
                        preview == PreviewMode::AllowPreview,
                    )
                    .map_err(|e| {
                        if has_secret_data {
                            "dry-run failed [stage=diff code=host]".to_owned()
                        } else {
                            e
                        }
                    })?,
                )
            } else {
                None
            }
        } else {
            None
        };

        match preview {
            PreviewMode::Strict => {
                let summary_ref = diff.as_ref().map(|d| &d.summary);
                if let Some(ref rows) = full_rows {
                    out.push_str(&render_sink_preview(
                        sink,
                        rows,
                        &empty_clearance,
                        summary_ref,
                    ));
                } else {
                    out.push_str(&render_sink_preview_bounded(
                        sink,
                        &slot.preview_rows,
                        slot.total_rows,
                        &empty_clearance,
                        summary_ref,
                    ));
                }
            }
            PreviewMode::AllowPreview => {
                let rows_slice = full_rows.as_deref().unwrap_or(&slot.preview_rows);
                out.push_str(&render_human_sink_preview(
                    sink,
                    rows_slice,
                    slot.total_rows,
                    diff.as_ref(),
                ));
            }
        }
    }
    Ok(out)
}

pub fn render_sink_preview(
    sink: &Sink,
    rows: &[Vec<Value>],
    clearance: &TagSet,
    diff: Option<&DryRunUpsertDiff>,
) -> String {
    render_sink_preview_bounded(sink, rows, rows.len(), clearance, diff)
}

fn compute_readonly_upsert_diff(
    host: &DryRunHost<'_>,
    conn: &str,
    table: &str,
    sink: &Sink,
    keys: &[String],
    incoming: &[Vec<Value>],
    collect_samples: bool,
) -> Result<HumanUpsertDiff, String> {
    let (binding, _) = host
        .db_resolved
        .get(conn)
        .ok_or_else(|| format!("missing DB binding for '{conn}'"))?;
    let lock = host
        .lock
        .and_then(|l| l.lookup_db(conn, table))
        .ok_or_else(|| format!("missing schema.lock entry for '{conn}.{table}'"))?;
    let fields = &sink.ty.1.fields;
    let key_indices: Vec<usize> = keys
        .iter()
        .map(|k| {
            fields
                .iter()
                .position(|f| f.name == *k)
                .ok_or_else(|| format!("db_upsert key '{k}' missing from sink"))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut seen_incoming = ExactKeySet::new();
    for r in incoming {
        if !seen_incoming.insert_payloads(key_indices.iter().map(|&ci| &r[ci].1)) {
            return Err("duplicate key in db_upsert input".into());
        }
    }

    let existing_rows = host
        .db_sessions
        .read_table_rows_readonly(conn, binding, table, lock, fields)?;
    let mut existing_by_key: HashMap<Vec<u8>, Vec<Payload>> =
        HashMap::with_capacity(existing_rows.len());
    for er in existing_rows {
        let mut kbuf = Vec::new();
        for &ki in &key_indices {
            encode_payload_key(&er[ki], &mut kbuf);
        }
        if existing_by_key.insert(kbuf, er).is_some() {
            return Err(format!(
                "duplicate key in target database table '{conn}.{table}'"
            ));
        }
    }

    let mut inserts = 0usize;
    let mut updates = 0usize;
    let mut unchanged = 0usize;
    let mut samples = Vec::new();
    let mut kbuf = Vec::new();
    for r in incoming {
        kbuf.clear();
        for &ki in &key_indices {
            encode_payload_key(&r[ki].1, &mut kbuf);
        }
        match existing_by_key.get(&kbuf) {
            None => {
                inserts += 1;
                if collect_samples && samples.len() < MAX_DIFF_SAMPLES {
                    samples.push(UpsertSample::Insert(r.clone()));
                }
            }
            Some(prev) => {
                let same = prev.len() == r.len() && prev.iter().zip(r).all(|(a, b)| a == &b.1);
                if same {
                    unchanged += 1;
                } else {
                    updates += 1;
                    if collect_samples && samples.len() < MAX_DIFF_SAMPLES {
                        samples.push(UpsertSample::Update {
                            before: prev.clone(),
                            after: r.clone(),
                        });
                    }
                }
            }
        }
    }

    let before_trust: Vec<Trust> = fields
        .iter()
        .map(|f| {
            lock.col(&f.name)
                .map_or(Trust::Untrusted, ColLock::effective_trust)
                .max(f.label.trust)
        })
        .collect();

    Ok(HumanUpsertDiff {
        summary: DryRunUpsertDiff {
            inserts,
            updates,
            unchanged,
        },
        samples,
        before_trust,
    })
}

impl LiveHost for DryRunHost<'_> {
    fn read_source(
        &self,
        source_idx: usize,
        source: &Source,
        opt: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        let cb_err: RefCell<Option<VmError>> = RefCell::new(None);
        let mut on_ok = callbacks.on_ok;
        let mut on_bad = callbacks.on_bad;
        let collect_ok = on_ok.is_some();
        let collect_bad = on_bad.is_some();

        let mut forward_ok = |batch: ColumnBatch| -> Result<PushFlow, String> {
            if let Some(ref mut cb) = on_ok {
                return match cb(batch) {
                    Ok(flow) => Ok(flow),
                    Err(e) => {
                        let msg = e.clone().into_message();
                        *cb_err.borrow_mut() = Some(e);
                        Err(msg)
                    }
                };
            }
            Ok(PushFlow::Continue)
        };
        let mut forward_bad = |batch: ColumnBatch| -> Result<(), String> {
            if let Some(ref mut cb) = on_bad
                && let Err(e) = cb(batch)
            {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok,
            collect_bad,
            on_ok: &mut forward_ok,
            on_bad: &mut forward_bad,
        };

        let res = match &source.ty.0 {
            Adapter::File(rel, _) => {
                let host = self
                    .fs_host
                    .as_ref()
                    .ok_or_else(|| VmError::Host("missing --root directory".into()))?;
                read_file_source(host, rel, source, opt, &self.budget, &mut sinks)
            }
            Adapter::Db(conn, table) => {
                let Some((binding, _)) = self.db_resolved.get(conn) else {
                    return Err(VmError::Host(format!("missing DB binding for '{conn}'")));
                };
                let Some(entry_lock) = self.lock.and_then(|l| l.lookup_db(conn, table)) else {
                    return Err(VmError::Host(format!(
                        "missing schema.lock entry for '{conn}.{table}'"
                    )));
                };
                self.db_sessions.read_source(
                    source_idx,
                    DbTableTarget {
                        conn_name: conn,
                        table,
                        binding,
                        lock: entry_lock,
                    },
                    source,
                    sinks.on_ok,
                )
            }
        };

        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }

    fn open_sink(&mut self, sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        let sink = self
            .program
            .sinks
            .get(sink_idx)
            .ok_or_else(|| VmError::Host("invalid sink index".into()))?;
        let key_indices = if let Destination::DbUpsert(_, _, keys) = &sink.ty.0 {
            let idxs = keys
                .iter()
                .map(|k| {
                    sink.ty
                        .1
                        .fields
                        .iter()
                        .position(|f| f.name == *k)
                        .ok_or_else(|| VmError::Host(format!("db_upsert key '{k}' missing")))
                })
                .collect::<Result<Vec<_>, _>>()?;
            Some(idxs)
        } else {
            None
        };
        let empty = Vec::new();
        let order_secret = sink.ty.1.order.tags.iter().any(|t| t == "secret");
        let membership_secret = sink.ty.1.membership.tags.iter().any(|t| t == "secret");
        let collect_all_for_sort = match self.preview {
            PreviewMode::Strict => {
                table_visibility(&sink.ty.1, &empty, StructurePolicy::EnforceUntrusted)
                    == TableVisibility::CanonicalSort
            }
            PreviewMode::AllowPreview => order_secret && !membership_secret,
        };
        let collect_diff_batches = self.sink_diff_allowed[sink_idx];
        Ok(Box::new(DryRunSinkWriter {
            sink_idx,
            collect_diff_batches,
            collect_all_for_sort,
            key_indices,
            seen_keys: ExactKeySet::new(),
            total_rows: 0,
            preview_rows: Vec::new(),
            diff_batches: Vec::new(),
            collected: Rc::clone(&self.collected),
            mem: self.budget.reservation(),
        }))
    }

    fn secret(&self, key_name: &str) -> Option<Rc<SecretBuf>> {
        self.secrets.get(key_name).cloned()
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        Some(&self.plan_analysis)
    }

    fn memory_budget(&self) -> VmMemoryBudget {
        self.budget.clone()
    }

    fn execute_sql_group(
        &self,
        group: &SqlGroup,
        on_batch: &mut dyn FnMut(ColumnBatch) -> Result<PushFlow, VmError>,
    ) -> Result<(), VmError> {
        let Some((binding, _)) = self.db_resolved.get(&group.db_conn) else {
            return Err(VmError::Host(format!(
                "missing DB binding for '{}'",
                group.db_conn
            )));
        };
        let mut locks: Vec<(&str, &EntryLock)> = Vec::with_capacity(group.tables.len());
        for (tbl, _) in &group.tables {
            let entry_lock = self
                .lock
                .and_then(|l| l.lookup_db(&group.db_conn, tbl))
                .ok_or_else(|| {
                    VmError::Host(format!(
                        "missing schema.lock entry for '{}.{tbl}'",
                        group.db_conn
                    ))
                })?;
            locks.push((tbl.as_str(), entry_lock));
        }

        let cb_err: RefCell<Option<VmError>> = RefCell::new(None);
        let mut forward = |batch: ColumnBatch| -> Result<PushFlow, String> {
            match on_batch(batch) {
                Ok(flow) => Ok(flow),
                Err(e) => {
                    let msg = e.clone().into_message();
                    *cb_err.borrow_mut() = Some(e);
                    Err(msg)
                }
            }
        };

        let res = self.db_sessions.execute_sql_group(
            binding,
            &locks,
            &self.program.sources,
            group,
            &mut forward,
        );
        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }
}
