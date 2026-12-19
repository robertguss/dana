#![forbid(unsafe_code)]

use crate::db::DbBinding;
use crate::formats::StreamSinks;
use crate::formats::fs_safe::{FileIdentity, HostFs};
use crate::formats::parquet::ParquetCompression;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::runtime::args::RunConfig;
use crate::runtime::db_session::{DbReadSessions, DbTableTarget};
use crate::runtime::fault;
use crate::runtime::ledger::{
    IdempotencyOutcome, LedgerRecord, LedgerSession, LedgerSinkSpec, PreparedRecord,
    collect_program_releases, generate_run_id, now_utc_rfc3339, sink_target_budget,
};
use crate::runtime::preflight::{PreparedResources, prepare_resources, read_file_source};
use crate::runtime::redact::redact_operator_error_with;
use crate::runtime::sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use crate::runtime::versions::{
    FileInputPin, InputVersion, collect_and_verify_file_pins, parse_input_manifest,
    verify_file_pin_unchanged,
};
use crate::secret::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::budget::{DEFAULT_MAX_MEMORY_BYTES, VmMemoryBudget};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::{PushFlow, VmError};
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use dana_core::firewall::FirewallRules;
use dana_core::host::lock::{EntryLock, SchemaLock};
use dana_core::host::sanitize_display;
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{Adapter, Code, Context, Destination, Op, Program, Source, Wire};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::rc::Rc;

pub(super) enum RunFailure {
    Preflight(String),
    ExecCode {
        location: Option<String>,
        code: Code,
    },
    ExecHost {
        location: Option<String>,
        detail: String,
    },
    Commit {
        sink: Option<String>,
        detail: String,
    },
}

impl RunFailure {
    pub(super) fn render_operator(&self, rules: &FirewallRules<SecretBuf>) -> String {
        match self {
            Self::Preflight(detail) => {
                format!(
                    "execution failed [stage=preflight]: {}",
                    redact_operator_error_with(detail, rules)
                )
            }
            Self::ExecCode { location, code } => {
                let code_str = Wire::render(code);
                match location {
                    Some(loc) => format!(
                        "execution failed [stage=exec {} code={code_str}]",
                        sanitize_display(loc)
                    ),
                    None => format!("execution failed [stage=exec code={code_str}]"),
                }
            }
            Self::ExecHost { location, detail } => {
                let clean = redact_operator_error_with(detail, rules);
                match location {
                    Some(loc) => {
                        format!(
                            "execution failed [stage=exec {}]: {clean}",
                            sanitize_display(loc)
                        )
                    }
                    None => format!("execution failed [stage=exec]: {clean}"),
                }
            }
            Self::Commit { sink, detail } => {
                let clean = redact_operator_error_with(detail, rules);
                match sink {
                    Some(name) => format!(
                        "execution failed [stage=commit sink={}]: {clean}",
                        sanitize_display(name)
                    ),
                    None => format!("execution failed [stage=commit]: {clean}"),
                }
            }
        }
    }

    pub(super) fn render_public(&self, rules: &FirewallRules<SecretBuf>) -> String {
        match self {
            Self::Preflight(detail)
            | Self::ExecHost { detail, .. }
            | Self::Commit { detail, .. } => redact_operator_error_with(detail, rules),
            Self::ExecCode { code, .. } => format!("execution error: {}", Wire::render(code)),
        }
    }
}

pub(super) struct ExecuteCtx<'a> {
    pub(super) program: &'a Program,
    pub(super) context: &'a Context,
    pub(super) program_digest: String,
    pub(super) policy_sha256: String,
    pub(super) lock_sha256: Option<String>,
    pub(super) requires_export: bool,
    pub(super) sink_withhold_stdout: &'a [bool],
    pub(super) enable_pushdown: bool,
    pub(super) run_budget_targets: BTreeSet<dana_core::host::policy::BudgetTarget>,
}

struct PreflightEnv<'a> {
    program: &'a Program,
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    sqlite_read_ids: BTreeSet<FileIdentity>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    parquet_compression: ParquetCompression,
    sink_withhold_stdout: &'a [bool],
    skip_sinks: BTreeSet<usize>,
    file_pins: BTreeMap<String, FileInputPin>,
    plan_analysis: Option<PlanAnalysis>,
    db_sessions: DbReadSessions,
    pending: Rc<RefCell<PendingCommits>>,
    budget: VmMemoryBudget,
}

fn prepare_runtime_env<'a>(
    cfg: &'a RunConfig,
    ctx: &ExecuteCtx<'a>,
    ledger_id: Option<FileIdentity>,
    skip_sinks: BTreeSet<usize>,
    need_input_versions: bool,
) -> Result<PreflightEnv<'a>, String> {
    let PreparedResources {
        fs_host,
        db_resolved,
        secrets,
        file_ids,
    } = prepare_resources(ctx.program, cfg, false)?;
    if let Some(lid) = ledger_id
        && file_ids.contains(&lid)
    {
        return Err("ledger file overlaps a source, sink, SQLite database, or secret file".into());
    }
    let manifest = match &cfg.durability.input_manifest {
        Some(path) => Some(parse_input_manifest(path)?),
        None => None,
    };
    let file_pins = if need_input_versions {
        collect_and_verify_file_pins(ctx.program, fs_host.as_ref(), manifest.as_ref())?
    } else {
        BTreeMap::new()
    };

    let mut sqlite_read_ids = BTreeSet::new();
    for step in sink_steps(ctx.program) {
        if let Op::Read(src_idx, _) = ctx.program.plans[step].1
            && let Adapter::Db(conn, _) = &ctx.program.sources[src_idx].ty.0
            && let Some((DbBinding::SqlitePath(_), Some(id))) = db_resolved.get(conn)
        {
            sqlite_read_ids.insert(*id);
        }
    }
    let plan_analysis = ctx
        .enable_pushdown
        .then(|| analyze_program(ctx.program, cfg.lock.as_ref()));
    let pending = Rc::new(RefCell::new(PendingCommits::new(ctx.program.sinks.len())));
    let budget = VmMemoryBudget::new(cfg.max_memory_bytes.unwrap_or(DEFAULT_MAX_MEMORY_BYTES));
    Ok(PreflightEnv {
        program: ctx.program,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        sqlite_read_ids,
        secrets,
        parquet_compression: cfg.parquet_compression,
        sink_withhold_stdout: ctx.sink_withhold_stdout,
        skip_sinks,
        file_pins,
        plan_analysis,
        db_sessions: DbReadSessions::default(),
        pending,
        budget,
    })
}

pub(super) fn execute_checked(
    cfg: &RunConfig,
    ctx: &ExecuteCtx<'_>,
    stdout_writer: Option<&mut dyn Write>,
) -> Result<String, RunFailure> {
    let mut ledger = match &cfg.durability.ledger {
        Some(path) => Some(LedgerSession::open_locked(path).map_err(RunFailure::Preflight)?),
        None => None,
    };
    let skip_sinks = match ledger.as_ref() {
        Some(sess) => preflight_ledger_session(sess, cfg, ctx)?,
        None => BTreeSet::new(),
    };
    let need_input_versions = ctx.requires_export || cfg.durability.needs_versions();
    let ledger_id = ledger.as_ref().map(LedgerSession::identity);
    let mut env = prepare_runtime_env(cfg, ctx, ledger_id, skip_sinks, need_input_versions)
        .map_err(RunFailure::Preflight)?;
    let pending = Rc::clone(&env.pending);
    if let Err(err) = execute_live_program(ctx.program, &mut env, DEFAULT_BATCH_SIZE) {
        pending.borrow_mut().rollback_and_cleanup();
        return Err(vm_err_to_run_failure(err));
    }
    let input_versions = if need_input_versions {
        collect_run_input_versions(&env, ctx.program)?
    } else {
        Vec::new()
    };
    let pending_owned = Rc::clone(&env.pending);
    drop(env);
    let taken = {
        let mut guard = pending_owned.borrow_mut();
        std::mem::replace(&mut *guard, PendingCommits::new(0))
    };
    let sink_names: Vec<String> = ctx.program.sinks.iter().map(|s| s.name.clone()).collect();
    match ledger.as_mut() {
        None => taken
            .commit_all_with_hook(&sink_names, ctx.requires_export, stdout_writer, |_| Ok(()))
            .map_err(|e| RunFailure::Commit {
                sink: e.sink,
                detail: e.detail,
            }),
        Some(sess) => commit_with_ledger(
            sess,
            cfg,
            ctx,
            taken,
            input_versions,
            &sink_names,
            stdout_writer,
        ),
    }
}

fn vm_err_to_run_failure(err: VmError) -> RunFailure {
    let (location, inner) = err.unwrap_location();
    match inner {
        VmError::Code(code) => RunFailure::ExecCode { location, code },
        VmError::Host(detail) => RunFailure::ExecHost { location, detail },
        VmError::Located { .. } => RunFailure::ExecCode {
            location,
            code: inner.into_code(),
        },
    }
}

fn preflight_ledger_session(
    sess: &LedgerSession,
    cfg: &RunConfig,
    ctx: &ExecuteCtx<'_>,
) -> Result<BTreeSet<usize>, RunFailure> {
    if let Some(ref rid) = cfg.durability.resume_run_id {
        return sess
            .state()
            .check_resume_preflight(rid)
            .map_err(RunFailure::Preflight);
    }
    let is_known_idem = match cfg.durability.idempotency_key.as_deref() {
        Some(k) => sess
            .state()
            .check_idempotency_preflight(
                k,
                &ctx.program_digest,
                &ctx.policy_sha256,
                ctx.lock_sha256.as_deref(),
            )
            .map_err(RunFailure::Preflight)?,
        None => false,
    };
    if !is_known_idem {
        sess.state()
            .check_release_budgets(&cfg.policy, &ctx.run_budget_targets)
            .map_err(RunFailure::Preflight)?;
    }
    Ok(BTreeSet::new())
}

fn collect_run_input_versions(
    env: &PreflightEnv<'_>,
    program: &Program,
) -> Result<Vec<InputVersion>, RunFailure> {
    let mut input_versions: Vec<InputVersion> = env
        .file_pins
        .iter()
        .map(|(rel, pin)| InputVersion::File {
            path: rel.clone(),
            sha256: pin.sha256.clone(),
            bytes: pin.bytes,
        })
        .collect();
    let db_versions = env
        .db_sessions
        .collect_input_versions(program, &env.db_resolved)
        .map_err(RunFailure::Preflight)?;
    input_versions.extend(db_versions);
    input_versions.sort();
    Ok(input_versions)
}

fn commit_with_ledger(
    sess: &mut LedgerSession,
    cfg: &RunConfig,
    ctx: &ExecuteCtx<'_>,
    mut taken: PendingCommits,
    input_versions: Vec<InputVersion>,
    sink_names: &[String],
    stdout_writer: Option<&mut dyn Write>,
) -> Result<String, RunFailure> {
    let staged_digests = taken.staged_file_digests().map_err(RunFailure::Preflight)?;
    let sink_specs: Vec<LedgerSinkSpec> = ctx
        .program
        .sinks
        .iter()
        .enumerate()
        .map(|(index, sink)| LedgerSinkSpec {
            index,
            name: sink.name.clone(),
            target: sink_target_budget(&sink.ty.0).canonical_key(),
            staged_sha256: staged_digests.get(index).cloned().flatten(),
        })
        .collect();
    if let Some(ref key) = cfg.durability.idempotency_key {
        match sess.state().check_idempotency(
            key,
            &ctx.program_digest,
            &ctx.policy_sha256,
            ctx.lock_sha256.as_deref(),
            &input_versions,
        ) {
            Ok(IdempotencyOutcome::AlreadyCommitted) => {
                fault::record_event("idempotency_replay_hit");
                taken.rollback_and_cleanup();
                return Ok("ok\n".to_owned());
            }
            Ok(IdempotencyOutcome::Proceed) => {}
            Err(msg) => {
                taken.rollback_and_cleanup();
                return Err(RunFailure::Preflight(msg));
            }
        }
    }
    let run_id = match prepare_or_resume_ledger_run(sess, cfg, ctx, input_versions, &sink_specs) {
        Ok(rid) => rid,
        Err(msg) => {
            taken.rollback_and_cleanup();
            return Err(RunFailure::Preflight(msg));
        }
    };
    let commit_res =
        taken.commit_all_with_hook(sink_names, ctx.requires_export, stdout_writer, |idx| {
            let spec = sink_specs
                .get(idx)
                .ok_or_else(|| "internal ledger error: missing sink spec".to_owned())?;
            sess.append(LedgerRecord::SinkCommitted {
                run_id: run_id.clone(),
                ts_utc: now_utc_rfc3339(),
                sink_index: idx,
                sink_name: spec.name.clone(),
                target: spec.target.clone(),
            })
        });
    match commit_res {
        Ok(out) => {
            sess.append(LedgerRecord::Committed {
                run_id,
                ts_utc: now_utc_rfc3339(),
            })
            .map_err(|detail| RunFailure::Commit { sink: None, detail })?;
            Ok(out)
        }
        Err(e) => {
            let _ = sess.append(LedgerRecord::Failed {
                run_id: run_id.clone(),
                ts_utc: now_utc_rfc3339(),
                failed_sink: e.sink.clone(),
                stage: "commit".to_owned(),
            });
            Err(RunFailure::Commit {
                sink: e.sink,
                detail: format!("{} (run_id={run_id})", e.detail),
            })
        }
    }
}

fn prepare_or_resume_ledger_run(
    sess: &mut LedgerSession,
    cfg: &RunConfig,
    ctx: &ExecuteCtx<'_>,
    input_versions: Vec<InputVersion>,
    sink_specs: &[LedgerSinkSpec],
) -> Result<String, String> {
    if let Some(ref rid) = cfg.durability.resume_run_id {
        fault::record_event("ledger_resume_used");
        sess.state().verify_resume_match(
            rid,
            &ctx.program_digest,
            &ctx.policy_sha256,
            ctx.lock_sha256.as_deref(),
            &input_versions,
            sink_specs,
        )?;
        return Ok(rid.clone());
    }
    sess.state()
        .check_release_budgets(&cfg.policy, &ctx.run_budget_targets)?;
    let rid = generate_run_id()?;
    let prep = PreparedRecord {
        run_id: rid.clone(),
        ts_utc: now_utc_rfc3339(),
        idempotency_key: cfg.durability.idempotency_key.clone(),
        program_digest: ctx.program_digest.clone(),
        policy_sha256: ctx.policy_sha256.clone(),
        lock_sha256: ctx.lock_sha256.clone(),
        input_versions,
        releases: collect_program_releases(ctx.program, ctx.context),
        budget_targets: ctx
            .run_budget_targets
            .iter()
            .map(|t| t.canonical_key())
            .collect(),
        sinks: sink_specs.to_vec(),
    };
    sess.append(LedgerRecord::Prepared(prep))?;
    Ok(rid)
}

impl LiveHost for PreflightEnv<'_> {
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
            if batch.len > 0 {
                fault::record_event("quarantine_row_emitted");
            }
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
                let r = read_file_source(host, rel, source, opt, &self.budget, &mut sinks);
                if r.is_ok()
                    && let Some(pin) = self.file_pins.get(rel)
                {
                    verify_file_pin_unchanged(host, rel, pin)
                } else {
                    r
                }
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
        let skip_sink = self.skip_sinks.contains(&sink_idx);
        let (db_resolved, defer_sqlite_write): (Option<(&DbBinding, &EntryLock)>, bool) =
            if !skip_sink && let Destination::DbUpsert(conn, table, _) = &sink.ty.0 {
                let (binding, maybe_id) = self
                    .db_resolved
                    .get(conn)
                    .ok_or_else(|| VmError::Host(format!("missing DB binding for '{conn}'")))?;
                let lock = self
                    .lock
                    .and_then(|l| l.lookup_db(conn, table))
                    .ok_or_else(|| {
                        VmError::Host(format!("missing schema.lock entry for '{conn}.{table}'"))
                    })?;
                let defer = matches!(binding, DbBinding::SqlitePath(_))
                    && maybe_id.is_some_and(|id| self.sqlite_read_ids.contains(&id));
                if defer {
                    let write_cols: Vec<String> =
                        sink.ty.1.fields.iter().map(|f| f.name.clone()).collect();
                    self.db_sessions
                        .verify_upsert_target(conn, binding, table, lock, &write_cols)
                        .map_err(VmError::Host)?;
                }
                (Some((binding, lock)), defer)
            } else {
                (None, false)
            };
        let open_ctx = SinkOpenCtx {
            fs_host: self.fs_host.as_ref(),
            parquet_compression: self.parquet_compression,
            withhold_stdout: self
                .sink_withhold_stdout
                .get(sink_idx)
                .copied()
                .unwrap_or(true),
            defer_sqlite_write,
            skip_sink,
            pending: Rc::clone(&self.pending),
            budget: self.budget.clone(),
        };
        let w = RuntimeSinkWriter::open(sink_idx, sink, db_resolved, &open_ctx)?;
        Ok(Box::new(w))
    }

    fn secret(&self, key_name: &str) -> Option<Rc<SecretBuf>> {
        self.secrets.get(key_name).cloned()
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        self.plan_analysis.as_ref()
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

        fault::record_event("sql_pushdown_executed");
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
