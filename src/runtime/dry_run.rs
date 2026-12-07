#![forbid(unsafe_code)]

use crate::db::DbBinding;
use crate::ffi::SecretBuf;
use crate::formats::fs_safe::{FileIdentity, HostFs};
use crate::formats::{ExactKeySet, StreamSinks, encode_payload_key};
use crate::frontend::check_source;
use crate::host::lock::{EntryLock, SchemaLock};
use crate::host::sanitize_display;
use crate::ir::integrity::job_outcome;
use crate::ir::{
    Adapter, Code, Context, Destination, Grant, Payload, Program, Sink, Source, TagSet, Target,
    Value,
};
use crate::net::https::HttpsRuntimeOptions;
use crate::oracle::observer::render as observer_render;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::runtime::args::{RunConfig, parse_dry_run_args};
use crate::runtime::db_session::DbReadSessions;
use crate::runtime::preflight::{
    check_db_upsert_target_aliases, collect_program_resources, load_runtime_secrets,
    read_file_source, read_https_source, resolve_db_bindings, validate_supported_adapters,
};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::VmError;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::rc::Rc;

const MAX_PREVIEW_ROWS: usize = 50;
pub const PROTECTED_DRY_RUN_ACK: &str = "dry-run: protected transcript withheld\n";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DryRunUpsertDiff {
    pub inserts: usize,
    pub updates: usize,
    pub unchanged: usize,
}

pub fn dry_run_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_dry_run_args(rest)?;
    let out = dry_run_with_config(&cfg)?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn dry_run_with_config(cfg: &RunConfig) -> Result<String, String> {
    dry_run_with_config_with_https(cfg, &HttpsRuntimeOptions::default())
}

pub fn dry_run_with_config_with_https(
    cfg: &RunConfig,
    https_opts: &HttpsRuntimeOptions,
) -> Result<String, String> {
    if cfg.allow_export {
        return Err("--allow-export is not permitted on dry-run".into());
    }
    let bytes = fs::read(&cfg.file).map_err(|e| {
        sanitize_display(&format!("failed to read file {}: {e}", cfg.file.display()))
    })?;
    dry_run_source_with_config_with_https(&bytes, cfg, https_opts)
}

pub fn dry_run_source_with_config_with_https(
    bytes: &[u8],
    cfg: &RunConfig,
    https_opts: &HttpsRuntimeOptions,
) -> Result<String, String> {
    if cfg.allow_export {
        return Err("--allow-export is not permitted on dry-run".into());
    }
    let unit = check_source(bytes, &cfg.policy, cfg.lock.as_ref()).map_err(|d| {
        let txt = std::str::from_utf8(bytes).ok();
        d.render(txt)
    })?;

    validate_supported_adapters(&unit.program, cfg).map_err(|m| sanitize_display(&m))?;
    let is_protected =
        !job_outcome(&unit.program).within(&Vec::new()) || !unit.context.4.is_empty();
    let mut host =
        prepare_dry_run_host(cfg, &unit.program, &unit.context, is_protected, https_opts)
            .map_err(|m| sanitize_display(&m))?;

    let exec_res = execute_dry_run_live(&mut host, &unit.program, &unit.context, is_protected);
    if is_protected {
        return Ok(PROTECTED_DRY_RUN_ACK.to_owned());
    }
    match exec_res {
        Ok(rendered) => Ok(rendered),
        Err(msg) => Err(sanitize_display(&msg)),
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
    context: &'a Context,
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    https_opts: &'a HttpsRuntimeOptions,
    plan_analysis: PlanAnalysis,
    db_sessions: DbReadSessions,
    is_protected: bool,
    sink_diff_allowed: Vec<bool>,
    collected: Rc<RefCell<Vec<CollectedSink>>>,
}

struct DryRunSinkWriter {
    sink_idx: usize,
    is_protected: bool,
    collect_diff_batches: bool,
    collect_all_for_sort: bool,
    key_indices: Option<Vec<usize>>,
    seen_keys: ExactKeySet,
    total_rows: usize,
    preview_rows: Vec<Vec<Value>>,
    diff_batches: Vec<ColumnBatch>,
    collected: Rc<RefCell<Vec<CollectedSink>>>,
}

impl LiveSinkWriter for DryRunSinkWriter {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        if batch.is_empty() || self.is_protected {
            return Ok(());
        }
        if let Some(ref key_indices) = self.key_indices {
            for row in 0..batch.len {
                if !self
                    .seen_keys
                    .insert_batch_row(&batch.cols, key_indices, row)
                {
                    return Err(VmError::Code(Code::Duplicate));
                }
            }
        }
        self.total_rows = self.total_rows.saturating_add(batch.len);
        if self.collect_diff_batches || self.collect_all_for_sort {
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
        if self.is_protected {
            return Ok(());
        }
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
    ctx.3
        .iter()
        .any(|g| matches!(g, Grant::AllowRead(t, _) if *t == target))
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
        && entry_lock.order.is_empty()
        && entry_lock.columns.iter().all(|c| c.tags.is_empty())
        && sink.1.1.0.iter().all(|f| f.2.within(&empty))
        && sink.1.1.1.within(&empty)
        && sink.1.1.2.within(&empty)
        && sink.1.1.4.within(&empty)
}

fn prepare_dry_run_host<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    ctx: &'a Context,
    is_protected: bool,
    https_opts: &'a HttpsRuntimeOptions,
) -> Result<DryRunHost<'a>, String> {
    let resources = collect_program_resources(program, cfg)?;

    let mut read_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    let mut read_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut db_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();

    let secrets = load_runtime_secrets(
        cfg,
        &resources.need_pseudonym_secrets,
        &resources.need_https_secrets,
        &mut read_ids,
        &mut read_paths,
    )?;
    let db_resolved = resolve_db_bindings(
        cfg,
        &resources.db_names,
        &mut read_ids,
        &mut read_paths,
        &mut db_file_ids,
    )?;

    let fs_host = match &cfg.root {
        Some(root_dir) => Some(HostFs::new(root_dir)?),
        None if resources.has_file_source => {
            return Err("file sources require --root DIR or DANA_ROOT environment variable".into());
        }
        None => None,
    };

    let mut source_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for src in &program.1 {
        if let Adapter::File(rel) = &src.1.0 {
            let host = fs_host
                .as_ref()
                .ok_or_else(|| "missing --root directory for file source".to_owned())?;
            let (path, id) = host.resolve_existing_no_symlinks(rel)?;
            if db_file_ids.contains(&id) {
                return Err(format!(
                    "source file '{rel}' overlaps a host SQLite database"
                ));
            }
            read_ids.insert(id);
            read_paths.insert(path);
            source_file_ids.insert(id);
        }
    }

    if let Some(ref host) = fs_host {
        let mut write_paths: BTreeSet<PathBuf> = BTreeSet::new();
        let mut write_ids: BTreeSet<FileIdentity> = BTreeSet::new();
        for sink in &program.3 {
            if let Destination::File(rel, ..) = &sink.1.0
                && let Ok((existing_path, existing_id)) = host.resolve_existing_no_symlinks(rel)
            {
                if read_paths.contains(&existing_path) || read_ids.contains(&existing_id) {
                    return Err(format!(
                        "file sink '{rel}' overlaps a source, SQLite database, or secret file"
                    ));
                }
                if !write_paths.insert(existing_path) || !write_ids.insert(existing_id) {
                    return Err(format!("multiple file sinks alias the same file '{rel}'"));
                }
            }
        }
    }
    check_db_upsert_target_aliases(program, &db_resolved, &source_file_ids)?;

    let sink_diff_allowed: Vec<bool> = program
        .3
        .iter()
        .map(|sink| {
            if is_protected {
                false
            } else if let Destination::DbUpsert(conn, table, _) = &sink.1.0 {
                is_public_upsert_diff_allowed(ctx, cfg.lock.as_ref(), sink, conn, table)
            } else {
                false
            }
        })
        .collect();

    let plan_analysis = analyze_program(program, cfg.lock.as_ref());
    let collected = Rc::new(RefCell::new(
        (0..program.3.len())
            .map(|_| CollectedSink::default())
            .collect(),
    ));
    Ok(DryRunHost {
        program,
        context: ctx,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        https_opts,
        plan_analysis,
        db_sessions: DbReadSessions::default(),
        is_protected,
        sink_diff_allowed,
        collected,
    })
}

fn execute_dry_run_live(
    host: &mut DryRunHost<'_>,
    program: &Program,
    ctx: &Context,
    is_protected: bool,
) -> Result<String, String> {
    execute_live_program(program, host, DEFAULT_BATCH_SIZE).map_err(VmError::into_message)?;
    if is_protected {
        return Ok(PROTECTED_DRY_RUN_ACK.to_owned());
    }

    let empty_clearance = Vec::new();
    let collected_ref = host.collected.borrow();
    let mut out = String::new();
    for (si, sink) in program.3.iter().enumerate() {
        let slot = &collected_ref[si];
        let full_rows =
            (!slot.diff_batches.is_empty()).then(|| batches_to_rows(&slot.diff_batches));
        let diff = if let Destination::DbUpsert(conn, table, keys) = &sink.1.0 {
            let (binding, _) = host
                .db_resolved
                .get(conn)
                .ok_or_else(|| format!("missing DB binding for '{conn}'"))?;
            let entry_lock = host
                .lock
                .and_then(|l| l.lookup_db(conn, table))
                .ok_or_else(|| format!("missing schema.lock entry for '{conn}.{table}'"))?;
            host.db_sessions
                .verify_table(conn, binding, table, entry_lock)?;
            if host.sink_diff_allowed[si]
                && is_public_upsert_diff_allowed(ctx, host.lock, sink, conn, table)
            {
                let incoming = full_rows.as_deref().unwrap_or(&[]);
                Some(compute_readonly_upsert_diff(
                    host, conn, table, sink, keys, incoming,
                )?)
            } else {
                None
            }
        } else {
            None
        };

        if let Some(ref rows) = full_rows {
            out.push_str(&render_sink_preview(
                sink,
                rows,
                &empty_clearance,
                diff.as_ref(),
            ));
        } else {
            out.push_str(&render_sink_preview_bounded(
                sink,
                &slot.preview_rows,
                slot.total_rows,
                &empty_clearance,
                diff.as_ref(),
            ));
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

fn render_sink_preview_bounded(
    sink: &Sink,
    rows: &[Vec<Value>],
    total_rows: usize,
    clearance: &TagSet,
    diff: Option<&DryRunUpsertDiff>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "== {} ==", sanitize_display(&sink.0));
    let owned_rows = rows.to_vec();
    let Some(rendered_rows) = observer_render(&sink.1.1, &owned_rows, clearance, true) else {
        out.push_str("[WITHHELD]\n");
        return out;
    };
    let diff_allowed = sink.1.1.0.iter().all(|f| f.2.within(clearance))
        && sink.1.1.1.within(clearance)
        && sink.1.1.2.within(clearance)
        && sink.1.1.4.within(clearance);
    if diff_allowed && let Some(d) = diff {
        let _ = writeln!(
            out,
            "diff: inserts={} updates={} unchanged={}",
            d.inserts, d.updates, d.unchanged
        );
    } else if matches!(sink.1.0, Destination::DbUpsert(..)) {
        out.push_str("diff: [WITHHELD]\n");
    }
    let display_total = total_rows.max(rendered_rows.len());
    let _ = writeln!(out, "rows: {display_total}");
    for line in rendered_rows.iter().take(MAX_PREVIEW_ROWS) {
        let _ = writeln!(out, "{}", sanitize_display(line));
    }
    if display_total > MAX_PREVIEW_ROWS {
        let _ = writeln!(
            out,
            "... ({} more rows omitted)",
            display_total - MAX_PREVIEW_ROWS
        );
    }
    out
}

fn compute_readonly_upsert_diff(
    host: &DryRunHost<'_>,
    conn: &str,
    table: &str,
    sink: &Sink,
    keys: &[String],
    incoming: &[Vec<Value>],
) -> Result<DryRunUpsertDiff, String> {
    let (binding, _) = host
        .db_resolved
        .get(conn)
        .ok_or_else(|| format!("missing DB binding for '{conn}'"))?;
    let lock = host
        .lock
        .and_then(|l| l.lookup_db(conn, table))
        .ok_or_else(|| format!("missing schema.lock entry for '{conn}.{table}'"))?;
    let fields = &sink.1.1.0;
    let key_indices: Vec<usize> = keys
        .iter()
        .map(|k| {
            fields
                .iter()
                .position(|f| f.0 == *k)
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
    let mut kbuf = Vec::new();
    for r in incoming {
        kbuf.clear();
        for &ki in &key_indices {
            encode_payload_key(&r[ki].1, &mut kbuf);
        }
        match existing_by_key.get(&kbuf) {
            None => inserts += 1,
            Some(prev) => {
                let same = prev.len() == r.len() && prev.iter().zip(r).all(|(a, b)| a == &b.1);
                if same {
                    unchanged += 1;
                } else {
                    updates += 1;
                }
            }
        }
    }

    Ok(DryRunUpsertDiff {
        inserts,
        updates,
        unchanged,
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

        let mut forward_ok = |batch: ColumnBatch| -> Result<(), String> {
            if let Some(ref mut cb) = on_ok
                && let Err(e) = cb(batch)
            {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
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

        let res = match &source.1.0 {
            Adapter::File(rel) => {
                let host = self
                    .fs_host
                    .as_ref()
                    .ok_or_else(|| VmError::Host("missing --root directory".into()))?;
                read_file_source(host, rel, source, opt, &mut sinks)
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
                self.db_sessions
                    .read_source(conn, binding, table, entry_lock, source, sinks.on_ok)
            }
            Adapter::Https(..) => read_https_source(
                source_idx,
                source,
                self.context,
                &self.secrets,
                self.https_opts,
                &mut sinks,
            ),
        };

        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }

    fn open_sink(&mut self, sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        let sink = self
            .program
            .3
            .get(sink_idx)
            .ok_or_else(|| VmError::Host("invalid sink index".into()))?;
        let key_indices =
            if let Destination::DbUpsert(_, _, keys) = &sink.1.0 {
                let idxs =
                    keys.iter()
                        .map(|k| {
                            sink.1.1.0.iter().position(|f| f.0 == *k).ok_or_else(|| {
                                VmError::Host(format!("db_upsert key '{k}' missing"))
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                Some(idxs)
            } else {
                None
            };
        let empty = Vec::new();
        let collect_all_for_sort = !self.is_protected && !sink.1.1.2.within(&empty);
        let collect_diff_batches = !self.is_protected && self.sink_diff_allowed[sink_idx];
        Ok(Box::new(DryRunSinkWriter {
            sink_idx,
            is_protected: self.is_protected,
            collect_diff_batches,
            collect_all_for_sort,
            key_indices,
            seen_keys: ExactKeySet::new(),
            total_rows: 0,
            preview_rows: Vec::new(),
            diff_batches: Vec::new(),
            collected: Rc::clone(&self.collected),
        }))
    }

    fn secret(&self, key_name: &str) -> Option<Rc<SecretBuf>> {
        self.secrets.get(key_name).cloned()
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        Some(&self.plan_analysis)
    }

    fn execute_sql_group(
        &self,
        group: &SqlGroup,
        on_batch: &mut dyn FnMut(ColumnBatch) -> Result<(), VmError>,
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
        let mut forward = |batch: ColumnBatch| -> Result<(), String> {
            if let Err(e) = on_batch(batch) {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
        };

        let res = self.db_sessions.execute_sql_group(
            binding,
            &locks,
            &self.program.1,
            group,
            &mut forward,
        );
        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }
}
