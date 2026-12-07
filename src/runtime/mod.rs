#![forbid(unsafe_code)]

mod args;
mod db_session;
pub mod dry_run;
pub mod explain;
pub mod infer_schema;
mod preflight;
pub mod schema_sync;
pub mod sinks;

pub(crate) use args::{HostConfigKind, read_host_policy_and_lock};
pub use args::{RunConfig, load_host_policy_and_lock, parse_dry_run_args, parse_run_args};

use crate::db::DbBinding;
use crate::ffi::SecretBuf;
use crate::formats::StreamSinks;
use crate::formats::fs_safe::{FileIdentity, HostFs};
use crate::formats::parquet::ParquetCompression;
use crate::frontend::check_source;
use crate::host::lock::{EntryLock, SchemaLock};
use crate::host::sanitize_display;
use crate::ir::check::check as ir_check;
use crate::ir::integrity::job_outcome;
use crate::ir::{Adapter, Context, Destination, Program, Source, Wire};
use crate::net::https::HttpsRuntimeOptions;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::VmError;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use db_session::DbReadSessions;
use preflight::{
    check_db_upsert_target_aliases, collect_program_resources, load_runtime_secrets,
    read_file_source, read_https_source, resolve_db_bindings, validate_supported_adapters,
};
use sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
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
    run_with_config_full(cfg, true, &HttpsRuntimeOptions::default())
}

pub fn run_with_config_opts(cfg: &RunConfig, enable_pushdown: bool) -> Result<String, String> {
    run_with_config_full(cfg, enable_pushdown, &HttpsRuntimeOptions::default())
}

pub fn run_with_config_full(
    cfg: &RunConfig,
    enable_pushdown: bool,
    https_opts: &HttpsRuntimeOptions,
) -> Result<String, String> {
    let bytes = fs::read(&cfg.file)
        .map_err(|e| format!("failed to read file {}: {e}", cfg.file.display()))?;
    let unit = check_source(&bytes, &cfg.policy, cfg.lock.as_ref()).map_err(|d| {
        let txt = std::str::from_utf8(&bytes).ok();
        d.render(txt)
    })?;

    let mut live_ctx = unit.context.clone();
    live_ctx.2 = cfg.allow_export;
    if let Err(code) = ir_check(&unit.program, Some(&live_ctx)) {
        if code == crate::ir::Code::Denied {
            return Err(
                "export denied: regulated output requires --allow-export and matching export grant"
                    .into(),
            );
        }
        return Err(format!("IR verification failed: {}", Wire::render(&code)));
    }

    let is_protected =
        !job_outcome(&unit.program).within(&Vec::new()) || !unit.context.4.is_empty();
    if is_protected && !cfg.allow_export {
        return Err("export denied: regulated job requires --allow-export".into());
    }
    validate_supported_adapters(&unit.program, cfg)?;
    let res = execute_checked(
        cfg,
        &unit.program,
        &live_ctx,
        is_protected,
        enable_pushdown,
        https_opts,
    );
    match res {
        Ok(out) => Ok(out),
        Err(msg) => {
            if is_protected {
                Err("execution failed (protected transcript withheld)".into())
            } else {
                Err(sanitize_display(&msg))
            }
        }
    }
}

struct PreflightEnv<'a> {
    program: &'a Program,
    context: &'a Context,
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    https_opts: &'a HttpsRuntimeOptions,
    parquet_compression: ParquetCompression,
    is_protected: bool,
    plan_analysis: Option<PlanAnalysis>,
    db_sessions: DbReadSessions,
    pending: Rc<RefCell<PendingCommits>>,
}

fn prepare_runtime_env<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    context: &'a Context,
    is_protected: bool,
    enable_pushdown: bool,
    https_opts: &'a HttpsRuntimeOptions,
) -> Result<PreflightEnv<'a>, String> {
    let resources = collect_program_resources(program, cfg)?;
    let has_file_io = resources.has_file_source || resources.has_file_sink;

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
        None if has_file_io => {
            return Err(
                "file sources and sinks require --root DIR or DANA_ROOT environment variable"
                    .into(),
            );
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

    let mut write_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut write_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for sink in &program.3 {
        if let Destination::File(rel, private, _) = &sink.1.0 {
            let host = fs_host
                .as_ref()
                .ok_or_else(|| "missing --root directory for file sink".to_owned())?;
            let (dest_path, maybe_id) = host.resolve_write_target(rel, *private)?;
            if read_paths.contains(&dest_path) || maybe_id.is_some_and(|id| read_ids.contains(&id))
            {
                return Err(format!(
                    "file sink '{rel}' overlaps a source, SQLite database, or secret file"
                ));
            }
            if !write_paths.insert(dest_path) {
                return Err(format!("multiple file sinks target the same path '{rel}'"));
            }
            if let Some(id) = maybe_id
                && !write_ids.insert(id)
            {
                return Err(format!("multiple file sinks alias the same file '{rel}'"));
            }
        }
    }
    check_db_upsert_target_aliases(program, &db_resolved, &source_file_ids)?;

    let plan_analysis = enable_pushdown.then(|| analyze_program(program, cfg.lock.as_ref()));
    let pending = Rc::new(RefCell::new(PendingCommits::new(program.3.len())));
    Ok(PreflightEnv {
        program,
        context,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        https_opts,
        parquet_compression: cfg.parquet_compression,
        is_protected,
        plan_analysis,
        db_sessions: DbReadSessions::default(),
        pending,
    })
}

fn execute_checked(
    cfg: &RunConfig,
    program: &Program,
    context: &Context,
    is_protected: bool,
    enable_pushdown: bool,
    https_opts: &HttpsRuntimeOptions,
) -> Result<String, String> {
    let mut env = prepare_runtime_env(
        cfg,
        program,
        context,
        is_protected,
        enable_pushdown,
        https_opts,
    )?;
    let pending = Rc::clone(&env.pending);
    let exec_res = execute_live_program(program, &mut env, DEFAULT_BATCH_SIZE);
    if let Err(err) = exec_res {
        pending.borrow_mut().rollback_and_cleanup();
        return Err(err.into_message());
    }
    let pending_owned = Rc::clone(&env.pending);
    drop(env);
    let taken = {
        let mut guard = pending_owned.borrow_mut();
        let placeholder = PendingCommits::new(0);
        std::mem::replace(&mut *guard, placeholder)
    };
    taken.commit_all(is_protected)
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
        let db_resolved: Option<(&DbBinding, &EntryLock)> =
            if let Destination::DbUpsert(conn, table, _) = &sink.1.0 {
                let (binding, _) = self
                    .db_resolved
                    .get(conn)
                    .ok_or_else(|| VmError::Host(format!("missing DB binding for '{conn}'")))?;
                let lock = self
                    .lock
                    .and_then(|l| l.lookup_db(conn, table))
                    .ok_or_else(|| {
                        VmError::Host(format!("missing schema.lock entry for '{conn}.{table}'"))
                    })?;
                Some((binding, lock))
            } else {
                None
            };
        let open_ctx = SinkOpenCtx {
            fs_host: self.fs_host.as_ref(),
            parquet_compression: self.parquet_compression,
            is_protected: self.is_protected,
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
            &group.db_conn,
            binding,
            &locks,
            group,
            &mut forward,
        );
        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }
}
