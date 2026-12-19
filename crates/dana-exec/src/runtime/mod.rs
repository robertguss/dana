#![forbid(unsafe_code)]

pub(crate) mod args;
mod db_session;
pub mod dry_run;
pub mod explain;
pub mod fault;
pub mod infer_schema;
pub mod ledger;
mod ledger_codec;
pub mod loader;
mod preflight;
mod redact;
pub mod schema_sync;
pub mod sinks;
pub mod versions;

pub use args::{
    DryRunConfig, DurabilityConfig, ExplainArgs, PreviewMode, RunConfig, SourceArgs,
    load_host_policy_and_lock, parse_dry_run_args, parse_explain_args, parse_run_args,
    parse_source_args,
};
pub(crate) use args::{HostConfigKind, read_host_policy_and_lock};
pub use ledger_codec::{ledger_cli, render_ledger_status};
pub use loader::load_entry_workspace;
pub(crate) use redact::{
    build_operator_secret_rules, redact_operator_diagnostic_with, redact_operator_error_with,
};

use crate::db::DbBinding;
use crate::formats::StreamSinks;
use crate::formats::fs_safe::{FileIdentity, HostFs};
use crate::formats::parquet::ParquetCompression;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::secret::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::budget::{DEFAULT_MAX_MEMORY_BYTES, VmMemoryBudget};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::{PushFlow, VmError};
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use dana_core::firewall::FirewallRules;
use dana_core::frontend::check_bundle_with_export;
use dana_core::host::lock::{EntryLock, SchemaLock};
use dana_core::host::sanitize_display;
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use dana_core::ir::{Adapter, Code, Context, Destination, Op, Program, Source, Wire, hex};
use db_session::{DbReadSessions, DbTableTarget};
use ledger::{
    IdempotencyOutcome, LedgerRecord, LedgerSession, LedgerSinkSpec, PreparedRecord,
    collect_program_releases, collect_run_budget_targets, generate_run_id, is_valid_run_id,
    now_utc_rfc3339, sink_target_budget, validate_idempotency_key,
};
use preflight::{
    PreparedResources, prepare_resources, read_file_source, validate_supported_adapters,
};
use sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::rc::Rc;
use versions::{
    FileInputPin, InputVersion, canonical_lock_fallback_sha256, canonical_policy_fallback_sha256,
    collect_and_verify_file_pins, parse_input_manifest, verify_expected_digests,
    verify_file_pin_unchanged,
};

pub fn run_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_run_args(rest)?;
    let stdout = io::stdout();
    let mut handle = stdout.lock();
    run_with_config_to_writer(&cfg, true, &mut handle)
}

pub fn run_with_config(cfg: &RunConfig) -> Result<String, String> {
    run_with_config_opts(cfg, true)
}

pub fn run_with_config_to_writer(
    cfg: &RunConfig,
    enable_pushdown: bool,
    out_writer: &mut dyn Write,
) -> Result<(), String> {
    let trailing = run_with_config_inner(cfg, enable_pushdown, Some(out_writer))?;
    if !trailing.is_empty() {
        out_writer
            .write_all(trailing.as_bytes())
            .and_then(|_| out_writer.flush())
            .map_err(|e| format!("write error: {e}"))?;
    }
    Ok(())
}

pub fn run_with_config_opts(cfg: &RunConfig, enable_pushdown: bool) -> Result<String, String> {
    run_with_config_inner(cfg, enable_pushdown, None)
}

fn run_with_config_inner(
    cfg: &RunConfig,
    enable_pushdown: bool,
    stdout_writer: Option<&mut dyn Write>,
) -> Result<String, String> {
    let secret_rules = build_operator_secret_rules(cfg);
    let bundle = load_entry_workspace(&cfg.file)
        .map_err(|e| redact_operator_error_with(&e, &secret_rules))?;
    let unit = check_bundle_with_export(
        &bundle,
        &cfg.params,
        &cfg.policy,
        cfg.lock.as_ref(),
        cfg.allow_export,
    )
    .map_err(|d| redact_operator_diagnostic_with(&d.render(), &secret_rules))?;

    let upsert_conflict =
        dana_core::frontend::policy::upsert_conflict_outcome(&unit.program, cfg.lock.as_ref());
    let requires_export = !job_outcome(&unit.program)
        .join(&upsert_conflict)
        .within(&Vec::new())
        || !unit.context.approvals.is_empty();
    let sink_withhold_stdout: Vec<bool> = unit
        .program
        .sinks
        .iter()
        .map(|s| {
            !sink_residual_outcome(&unit.program, Some(&unit.context), s.plan)
                .join(&upsert_conflict)
                .within(&Vec::new())
        })
        .collect();
    if requires_export && !cfg.allow_export {
        return Err("export denied: regulated job requires --allow-export".into());
    }
    let run_budget_targets = collect_run_budget_targets(&unit.program);
    let has_governed_budget = run_budget_targets
        .iter()
        .any(|t| !cfg.policy.matching_release_budgets(t).is_empty());
    if requires_export && cfg.durability.ledger.is_none() {
        return Err("regulated run requires --ledger PATH or DANA_LEDGER".into());
    }
    if has_governed_budget && cfg.durability.ledger.is_none() {
        return Err("release_budget requires --ledger PATH or DANA_LEDGER".into());
    }
    if cfg.durability.resume_run_id.is_some() && cfg.durability.idempotency_key.is_some() {
        return Err("--resume and --idempotency-key cannot be combined".into());
    }
    if cfg.durability.resume_run_id.is_some() && cfg.durability.ledger.is_none() {
        return Err("--resume requires --ledger PATH or DANA_LEDGER".into());
    }
    if cfg.durability.idempotency_key.is_some() && cfg.durability.ledger.is_none() {
        return Err("--idempotency-key requires --ledger PATH or DANA_LEDGER".into());
    }
    if let Some(ref rid) = cfg.durability.resume_run_id
        && !is_valid_run_id(rid)
    {
        return Err("invalid --resume RUN_ID: expected 32 lowercase hex digits".into());
    }
    if let Some(ref key) = cfg.durability.idempotency_key {
        validate_idempotency_key(key)?;
    }
    let policy_sha256 = cfg
        .durability
        .policy_sha256
        .clone()
        .unwrap_or_else(|| canonical_policy_fallback_sha256(&cfg.policy));
    let lock_sha256 = cfg
        .durability
        .lock_sha256
        .clone()
        .or_else(|| cfg.lock.as_ref().map(canonical_lock_fallback_sha256));
    let preflight_err = |m: String| {
        let clean = redact_operator_error_with(&m, &secret_rules);
        if requires_export {
            format!("execution failed [stage=preflight]: {clean}")
        } else {
            clean
        }
    };
    verify_expected_digests(
        &policy_sha256,
        lock_sha256.as_deref(),
        cfg.durability.expected_policy_sha256.as_deref(),
        cfg.durability.expected_lock_sha256.as_deref(),
    )
    .map_err(&preflight_err)?;
    validate_supported_adapters(&unit.program, cfg).map_err(&preflight_err)?;
    let ctx = ExecuteCtx {
        program: &unit.program,
        context: &unit.context,
        program_digest: hex(&unit.digest),
        policy_sha256,
        lock_sha256,
        requires_export,
        sink_withhold_stdout: &sink_withhold_stdout,
        enable_pushdown,
        run_budget_targets,
    };
    let res = execute_checked(cfg, &ctx, stdout_writer);
    match res {
        Ok(out) => Ok(out),
        Err(failure) => {
            if requires_export {
                Err(failure.render_operator(&secret_rules))
            } else {
                Err(failure.render_public(&secret_rules))
            }
        }
    }
}

enum RunFailure {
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
    fn render_operator(&self, rules: &FirewallRules<SecretBuf>) -> String {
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

    fn render_public(&self, rules: &FirewallRules<SecretBuf>) -> String {
        match self {
            Self::Preflight(detail)
            | Self::ExecHost { detail, .. }
            | Self::Commit { detail, .. } => redact_operator_error_with(detail, rules),
            Self::ExecCode { code, .. } => format!("execution error: {}", Wire::render(code)),
        }
    }
}

struct ExecuteCtx<'a> {
    program: &'a Program,
    context: &'a Context,
    program_digest: String,
    policy_sha256: String,
    lock_sha256: Option<String>,
    requires_export: bool,
    sink_withhold_stdout: &'a [bool],
    enable_pushdown: bool,
    run_budget_targets: BTreeSet<dana_core::host::policy::BudgetTarget>,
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

fn execute_checked(
    cfg: &RunConfig,
    ctx: &ExecuteCtx<'_>,
    stdout_writer: Option<&mut dyn Write>,
) -> Result<String, RunFailure> {
    let mut ledger = match &cfg.durability.ledger {
        Some(path) => Some(LedgerSession::open_locked(path).map_err(RunFailure::Preflight)?),
        None => None,
    };
    let mut skip_sinks = BTreeSet::new();
    if let Some(ref sess) = ledger {
        if let Some(ref rid) = cfg.durability.resume_run_id {
            skip_sinks = sess
                .state()
                .check_resume_preflight(rid)
                .map_err(RunFailure::Preflight)?;
        } else {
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
        }
    }
    let need_input_versions = ctx.requires_export || cfg.durability.needs_versions();
    let ledger_id = ledger.as_ref().map(LedgerSession::identity);
    let mut env = prepare_runtime_env(cfg, ctx, ledger_id, skip_sinks, need_input_versions)
        .map_err(RunFailure::Preflight)?;
    let pending = Rc::clone(&env.pending);
    let exec_res = execute_live_program(ctx.program, &mut env, DEFAULT_BATCH_SIZE);
    if let Err(err) = exec_res {
        pending.borrow_mut().rollback_and_cleanup();
        let (location, inner) = err.unwrap_location();
        return Err(match inner {
            VmError::Code(code) => RunFailure::ExecCode { location, code },
            VmError::Host(detail) => RunFailure::ExecHost { location, detail },
            VmError::Located { .. } => RunFailure::ExecCode {
                location,
                code: inner.into_code(),
            },
        });
    }
    let mut input_versions: Vec<InputVersion> = Vec::new();
    if need_input_versions {
        for (rel, pin) in &env.file_pins {
            input_versions.push(InputVersion::File {
                path: rel.clone(),
                sha256: pin.sha256.clone(),
                bytes: pin.bytes,
            });
        }
        let db_versions = env
            .db_sessions
            .collect_input_versions(ctx.program, &env.db_resolved)
            .map_err(RunFailure::Preflight)?;
        input_versions.extend(db_versions);
        input_versions.sort();
    }
    let pending_owned = Rc::clone(&env.pending);
    drop(env);
    let mut taken = {
        let mut guard = pending_owned.borrow_mut();
        let placeholder = PendingCommits::new(0);
        std::mem::replace(&mut *guard, placeholder)
    };
    let sink_names: Vec<String> = ctx.program.sinks.iter().map(|s| s.name.clone()).collect();
    let Some(ref mut sess) = ledger else {
        return taken
            .commit_all_with_hook(&sink_names, ctx.requires_export, stdout_writer, |_| Ok(()))
            .map_err(|e| RunFailure::Commit {
                sink: e.sink,
                detail: e.detail,
            });
    };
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
    let run_id = if let Some(ref rid) = cfg.durability.resume_run_id {
        fault::record_event("ledger_resume_used");
        if let Err(msg) = sess.state().verify_resume_match(
            rid,
            &ctx.program_digest,
            &ctx.policy_sha256,
            ctx.lock_sha256.as_deref(),
            &input_versions,
            &sink_specs,
        ) {
            taken.rollback_and_cleanup();
            return Err(RunFailure::Preflight(msg));
        }
        rid.clone()
    } else {
        if let Err(msg) = sess
            .state()
            .check_release_budgets(&cfg.policy, &ctx.run_budget_targets)
        {
            taken.rollback_and_cleanup();
            return Err(RunFailure::Preflight(msg));
        }
        let rid = match generate_run_id() {
            Ok(r) => r,
            Err(msg) => {
                taken.rollback_and_cleanup();
                return Err(RunFailure::Preflight(msg));
            }
        };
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
            sinks: sink_specs.clone(),
        };
        if let Err(msg) = sess.append(LedgerRecord::Prepared(prep)) {
            taken.rollback_and_cleanup();
            return Err(RunFailure::Preflight(msg));
        }
        rid
    };
    let commit_res =
        taken.commit_all_with_hook(&sink_names, ctx.requires_export, stdout_writer, |idx| {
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
