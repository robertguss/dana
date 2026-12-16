#![forbid(unsafe_code)]

pub(crate) mod args;
mod db_session;
pub mod dry_run;
pub mod explain;
pub mod infer_schema;
pub mod loader;
mod preflight;
pub mod schema_sync;
pub mod sinks;

pub use args::{
    DryRunConfig, ExplainArgs, PreviewMode, RunConfig, SourceArgs, load_host_policy_and_lock,
    parse_dry_run_args, parse_explain_args, parse_run_args, parse_source_args,
};
pub(crate) use args::{HostConfigKind, read_host_policy_and_lock};
pub use loader::load_entry_workspace;

use crate::db::{DbBinding, parse_postgres_uri};
use crate::formats::StreamSinks;
use crate::formats::fs_safe::{FileIdentity, HostFs, read_private_secret_file};
use crate::formats::parquet::ParquetCompression;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::secret::{SecretBuf, cleanse};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::{PushFlow, VmError};
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use dana_core::firewall::{
    FirewallRules, extract_pg_uri_file_paths, extract_raw_uri_password, is_postgres_uri,
    redact_uri_credentials, strip_trailing_slashes,
};
use dana_core::frontend::check_bundle_with_export;
use dana_core::host::lock::{EntryLock, SchemaLock};
use dana_core::host::sanitize_display;
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use dana_core::ir::{Adapter, Code, Destination, Op, Program, Source, Wire};
use db_session::{DbReadSessions, DbTableTarget};
use preflight::{
    PreparedResources, prepare_resources, read_file_source, validate_supported_adapters,
};
use sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::rc::Rc;

pub fn run_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_run_args(rest)?;
    let out = run_with_config(&cfg)?;
    if !out.is_empty() {
        io::stdout()
            .write_all(out.as_bytes())
            .map_err(|e| format!("write error: {e}"))?;
    }
    Ok(())
}

pub fn run_with_config(cfg: &RunConfig) -> Result<String, String> {
    run_with_config_opts(cfg, true)
}

pub fn run_with_config_opts(cfg: &RunConfig, enable_pushdown: bool) -> Result<String, String> {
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
    validate_supported_adapters(&unit.program, cfg).map_err(|m| {
        let clean = redact_operator_error_with(&m, &secret_rules);
        if requires_export {
            format!("execution failed [stage=preflight]: {clean}")
        } else {
            clean
        }
    })?;
    let res = execute_checked(
        cfg,
        &unit.program,
        requires_export,
        &sink_withhold_stdout,
        enable_pushdown,
    );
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

fn add_host_path_to_rules(rules: &mut FirewallRules<SecretBuf>, path: &std::path::Path) {
    rules.add_raw_path(path);
    if let Ok(canon) = std::fs::canonicalize(path) {
        let cs = strip_trailing_slashes(&canon.to_string_lossy());
        if cs.len() > 1 {
            rules.add_path_str(cs);
        }
    }
}

fn add_secret_file_to_rules(rules: &mut FirewallRules<SecretBuf>, path: &std::path::Path) {
    add_host_path_to_rules(rules, path);
    if let Ok((mut bytes, _)) = read_private_secret_file(path) {
        rules.add_secret_value_with(&bytes, SecretBuf::new);
        cleanse(&mut bytes);
    }
}

fn add_db_secret_to_rules(rules: &mut FirewallRules<SecretBuf>, spec: &str) {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return;
    }
    if !is_postgres_uri(trimmed) {
        add_host_path_to_rules(rules, std::path::Path::new(trimmed));
        return;
    }
    if let Some(raw_pw) = extract_raw_uri_password(trimmed) {
        rules.add_secret_value_with(raw_pw.as_bytes(), SecretBuf::new);
    }
    let (pw_files, cert_files) = extract_pg_uri_file_paths(trimmed);
    for path in pw_files {
        add_secret_file_to_rules(rules, &path);
    }
    for path in cert_files {
        add_host_path_to_rules(rules, &path);
    }
    if let Ok(uri) = parse_postgres_uri(trimmed)
        && let Some(pw) = &uri.password
    {
        rules.add_secret_value_with(pw.as_bytes(), SecretBuf::new);
    }
}

fn add_env_secrets_to_rules(rules: &mut FirewallRules<SecretBuf>) {
    for (k, v) in std::env::vars_os() {
        let key = k.to_string_lossy();
        if key.starts_with("DANA_SECRET_") {
            let mut bytes = v.to_string_lossy().into_owned().into_bytes();
            rules.add_secret_value_with(&bytes, SecretBuf::new);
            cleanse(&mut bytes);
        } else if key.starts_with("DANA_DB_") {
            let spec = v.to_string_lossy();
            add_db_secret_to_rules(rules, &spec);
        } else if key == "DANA_ROOT" && !v.is_empty() {
            add_host_path_to_rules(rules, std::path::Path::new(&v));
        } else if key == "DANA_POLICY" && !v.is_empty() {
            for p in std::env::split_paths(&v) {
                if !p.as_os_str().is_empty() {
                    add_host_path_to_rules(rules, &p);
                }
            }
        } else if key == "DANA_LOCK" && !v.is_empty() {
            add_host_path_to_rules(rules, std::path::Path::new(&v));
        }
    }
}

pub(crate) fn build_operator_secret_rules(cfg: &RunConfig) -> FirewallRules<SecretBuf> {
    let mut rules = FirewallRules::default();
    if let Some(root) = &cfg.root {
        add_host_path_to_rules(&mut rules, root);
    }
    for path in cfg.secret_files.values() {
        add_secret_file_to_rules(&mut rules, path);
    }
    for spec in cfg.db_bindings.values() {
        add_db_secret_to_rules(&mut rules, spec);
    }
    add_env_secrets_to_rules(&mut rules);
    rules
}

pub(crate) fn redact_operator_error_with(msg: &str, rules: &FirewallRules<SecretBuf>) -> String {
    let text = rules.scrub_error(msg);
    sanitize_display(&redact_uri_credentials(&text))
}

pub(crate) fn redact_operator_diagnostic_with(
    msg: &str,
    rules: &FirewallRules<SecretBuf>,
) -> String {
    rules.scrub_text(msg, true)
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

struct PreflightEnv<'a> {
    program: &'a Program,
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    sqlite_read_ids: BTreeSet<FileIdentity>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    parquet_compression: ParquetCompression,
    sink_withhold_stdout: &'a [bool],
    plan_analysis: Option<PlanAnalysis>,
    db_sessions: DbReadSessions,
    pending: Rc<RefCell<PendingCommits>>,
}

fn prepare_runtime_env<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    sink_withhold_stdout: &'a [bool],
    enable_pushdown: bool,
) -> Result<PreflightEnv<'a>, String> {
    let PreparedResources {
        fs_host,
        db_resolved,
        secrets,
    } = prepare_resources(program, cfg, false)?;

    let mut sqlite_read_ids = BTreeSet::new();
    for step in sink_steps(program) {
        if let Op::Read(src_idx, _) = program.plans[step].1
            && let Adapter::Db(conn, _) = &program.sources[src_idx].ty.0
            && let Some((DbBinding::SqlitePath(_), Some(id))) = db_resolved.get(conn)
        {
            sqlite_read_ids.insert(*id);
        }
    }
    let plan_analysis = enable_pushdown.then(|| analyze_program(program, cfg.lock.as_ref()));
    let pending = Rc::new(RefCell::new(PendingCommits::new(program.sinks.len())));
    Ok(PreflightEnv {
        program,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        sqlite_read_ids,
        secrets,
        parquet_compression: cfg.parquet_compression,
        sink_withhold_stdout,
        plan_analysis,
        db_sessions: DbReadSessions::default(),
        pending,
    })
}

fn execute_checked(
    cfg: &RunConfig,
    program: &Program,
    requires_export: bool,
    sink_withhold_stdout: &[bool],
    enable_pushdown: bool,
) -> Result<String, RunFailure> {
    let mut env = prepare_runtime_env(cfg, program, sink_withhold_stdout, enable_pushdown)
        .map_err(RunFailure::Preflight)?;
    let pending = Rc::clone(&env.pending);
    let exec_res = execute_live_program(program, &mut env, DEFAULT_BATCH_SIZE);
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
    let pending_owned = Rc::clone(&env.pending);
    drop(env);
    let taken = {
        let mut guard = pending_owned.borrow_mut();
        let placeholder = PendingCommits::new(0);
        std::mem::replace(&mut *guard, placeholder)
    };
    let sink_names: Vec<String> = program.sinks.iter().map(|s| s.name.clone()).collect();
    taken
        .commit_all(&sink_names, requires_export)
        .map_err(|e| RunFailure::Commit {
            sink: e.sink,
            detail: e.detail,
        })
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
        let (db_resolved, defer_sqlite_write): (Option<(&DbBinding, &EntryLock)>, bool) =
            if let Destination::DbUpsert(conn, table, _) = &sink.ty.0 {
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
            pending: Rc::clone(&self.pending),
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
