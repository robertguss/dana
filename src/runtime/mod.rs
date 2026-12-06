#![forbid(unsafe_code)]

mod args;
pub mod sinks;

pub use args::{RunConfig, parse_run_args};
use args::{collect_env_bindings, collect_env_secrets, lookup_env_binding, lookup_env_secret};

use crate::db::postgres::{stream_postgres_source, stream_postgres_sql_group};
use crate::db::sqlite::stream_sqlite_source;
use crate::db::sqlite_ext::stream_sqlite_sql_group;
use crate::db::{DbBinding, is_postgres_uri, parse_postgres_uri};
use crate::ffi::SecretBuf;
use crate::formats::compress::StreamDecoder;
use crate::formats::csv::stream_csv_source;
use crate::formats::fs_safe::{
    FileIdentity, HostFs, read_private_secret_file, resolve_host_sqlite_path,
};
use crate::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use crate::formats::parquet::ParquetCompression;
use crate::formats::parquet::reader::stream_parquet_source;
use crate::formats::{FileFormat, StreamSinks, detect_file_format};
use crate::frontend::check_source;
use crate::host::lock::{DbEngine, EntryLock, SchemaLock};
use crate::host::sanitize_display;
use crate::ir::check::check as ir_check;
use crate::ir::integrity::job_outcome;
use crate::ir::{Adapter, Destination, Op, Program, Source, Wire};
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::VmError;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufReader, Write};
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
    run_with_config_opts(cfg, true)
}

pub fn run_with_config_opts(cfg: &RunConfig, enable_pushdown: bool) -> Result<String, String> {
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

    let is_protected = !job_outcome(&unit.program).within(&Vec::new());
    if is_protected && !cfg.allow_export {
        return Err("export denied: regulated job requires --allow-export".into());
    }
    validate_supported_adapters(&unit.program, cfg)?;
    let res = execute_checked(cfg, &unit.program, is_protected, enable_pushdown);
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
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    parquet_compression: ParquetCompression,
    is_protected: bool,
    plan_analysis: Option<PlanAnalysis>,
    pending: Rc<RefCell<PendingCommits>>,
}

fn validate_supported_adapters(program: &Program, cfg: &RunConfig) -> Result<(), String> {
    let lock = cfg.lock.as_ref();
    let env_dbs = collect_env_bindings("DANA_DB_");
    let check_db = |conn: &str, label: &str| -> Result<(), String> {
        let lock = lock.ok_or_else(|| format!("{label} requires schema.lock"))?;
        let sec = lock
            .databases
            .get(conn)
            .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
        let has_cli = cfg.db_bindings.contains_key(conn);
        let has_env = lookup_env_binding(&env_dbs, conn)?.is_some();
        if !has_cli && !has_env {
            let kind = match sec.engine {
                DbEngine::Sqlite => "SQLite path",
                DbEngine::Postgres => "PostgreSQL URI",
            };
            return Err(format!(
                "missing host {kind} for database '{conn}' (pass --db {conn}=... or set DANA_DB_{conn})"
            ));
        }
        Ok(())
    };
    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, ..) => {
                return Err(format!(
                    "live HTTPS source '{host}{path}' is unsupported in Phase 4 (deferred to Phase 5)"
                ));
            }
            Adapter::Db(conn, table) => {
                check_db(conn, &format!("database source '{conn}.{table}'"))?;
            }
            Adapter::File(_) => {}
        }
    }
    for sink in &program.3 {
        if let Destination::DbUpsert(conn, table, _) = &sink.1.0 {
            check_db(conn, &format!("db_upsert target '{conn}.{table}'"))?;
        }
    }
    Ok(())
}

fn prepare_runtime_env<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    is_protected: bool,
    enable_pushdown: bool,
) -> Result<PreflightEnv<'a>, String> {
    let env_dbs = collect_env_bindings("DANA_DB_");
    let env_secrets = collect_env_secrets();

    let mut db_names: BTreeSet<String> = BTreeSet::new();
    let mut need_secrets: BTreeSet<String> = BTreeSet::new();
    let mut has_file_io = false;

    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, ..) => {
                return Err(format!(
                    "live HTTPS source '{host}{path}' is unsupported in Phase 4 (deferred to Phase 5)"
                ));
            }
            Adapter::Db(conn, table) => {
                let lock = cfg.lock.as_ref().ok_or_else(|| {
                    format!("database source '{conn}.{table}' requires schema.lock")
                })?;
                let sec = lock
                    .databases
                    .get(conn)
                    .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
                if !sec.tables.contains_key(table) {
                    return Err(format!("table '{conn}.{table}' missing from schema.lock"));
                }
                db_names.insert(conn.clone());
            }
            Adapter::File(rel) => {
                has_file_io = true;
                let _ = detect_file_format(rel)?;
            }
        }
    }

    for sink in &program.3 {
        match &sink.1.0 {
            Destination::Stdout => {}
            Destination::File(rel, ..) => {
                has_file_io = true;
                let _ = detect_file_format(rel)?;
            }
            Destination::DbUpsert(conn, table, _) => {
                let lock = cfg.lock.as_ref().ok_or_else(|| {
                    format!("db_upsert target '{conn}.{table}' requires schema.lock")
                })?;
                let sec = lock
                    .databases
                    .get(conn)
                    .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
                if !sec.tables.contains_key(table) {
                    return Err(format!("table '{conn}.{table}' missing from schema.lock"));
                }
                db_names.insert(conn.clone());
            }
        }
    }

    for plan in &program.2 {
        if let Op::Pseudonymize(_, _, key, _) = &plan.1 {
            need_secrets.insert(key.clone());
        }
    }

    let mut read_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    let mut read_paths: BTreeSet<PathBuf> = BTreeSet::new();

    let mut secrets: BTreeMap<String, Rc<SecretBuf>> = BTreeMap::new();
    for (k, path) in &cfg.secret_files {
        if lookup_env_secret(&env_secrets, k)?.is_some() {
            return Err(format!(
                "conflicting --secret-file and DANA_SECRET_* binding for '{k}'"
            ));
        }
        let (raw, id) = read_private_secret_file(path)?;
        read_ids.insert(id);
        if let Ok(canon) = fs::canonicalize(path) {
            read_paths.insert(canon);
        }
        secrets.insert(k.clone(), Rc::new(SecretBuf::new(raw)));
    }
    for key in &need_secrets {
        if !secrets.contains_key(key)
            && let Some(val) = lookup_env_secret(&env_secrets, key)?
        {
            secrets.insert(key.clone(), Rc::new(SecretBuf::new(val.to_vec())));
        }
        let sec = secrets
            .get(key)
            .ok_or_else(|| format!("missing runtime secret '{key}'"))?;
        if sec.len() < 32 {
            return Err(format!(
                "runtime secret '{key}' must be at least 32 bytes for pseudonymize"
            ));
        }
    }

    let mut db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)> = BTreeMap::new();
    let mut db_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for conn in &db_names {
        let engine = cfg
            .lock
            .as_ref()
            .and_then(|l| l.databases.get(conn))
            .map(|d| d.engine)
            .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
        let cli_spec = cfg.db_bindings.get(conn);
        let env_spec = lookup_env_binding(&env_dbs, conn)?;
        match engine {
            DbEngine::Sqlite => {
                if cli_spec.is_some_and(|c| is_postgres_uri(c))
                    || env_spec.as_deref().is_some_and(is_postgres_uri)
                {
                    return Err(format!(
                        "database '{conn}' is locked as sqlite but bound to a PostgreSQL URI"
                    ));
                }
                let raw_path = match (cli_spec, env_spec) {
                    (Some(c), Some(e)) => {
                        let c_res = resolve_host_sqlite_path(&PathBuf::from(c))?.0;
                        let e_res = resolve_host_sqlite_path(&PathBuf::from(&e))?.0;
                        if c_res != e_res {
                            return Err(format!(
                                "conflicting --db and DANA_DB_* binding for '{conn}'"
                            ));
                        }
                        PathBuf::from(c)
                    }
                    (Some(c), None) => PathBuf::from(c),
                    (None, Some(e)) => PathBuf::from(e),
                    (None, None) => {
                        return Err(format!(
                            "missing host SQLite path for database '{conn}' (pass --db {conn}=PATH or set DANA_DB_{conn})"
                        ));
                    }
                };
                let (resolved_str, id) = resolve_host_sqlite_path(&raw_path)?;
                if read_ids.contains(&id) {
                    return Err(format!("SQLite database '{conn}' overlaps a secret file"));
                }
                let pb = PathBuf::from(resolved_str);
                read_ids.insert(id);
                read_paths.insert(pb.clone());
                db_file_ids.insert(id);
                db_resolved.insert(conn.clone(), (DbBinding::SqlitePath(pb), Some(id)));
            }
            DbEngine::Postgres => {
                let uri = match (cli_spec, env_spec) {
                    (Some(c), Some(e)) => {
                        let cu = parse_postgres_uri(c)?;
                        let eu = parse_postgres_uri(&e)?;
                        if cu != eu {
                            return Err(format!(
                                "conflicting --db and DANA_DB_* binding for '{conn}'"
                            ));
                        }
                        cu
                    }
                    (Some(c), None) => parse_postgres_uri(c)?,
                    (None, Some(e)) => parse_postgres_uri(&e)?,
                    (None, None) => {
                        return Err(format!(
                            "missing host PostgreSQL URI for database '{conn}' (pass --db {conn}=postgres://... or set DANA_DB_{conn})"
                        ));
                    }
                };
                if let Some((ref pw_path, pw_id)) = uri.password_file_identity {
                    read_ids.insert(pw_id);
                    read_paths.insert(pw_path.clone());
                }
                db_resolved.insert(conn.clone(), (DbBinding::PostgresUri(uri), None));
            }
        }
    }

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
    let mut write_sqlite_targets: BTreeSet<(FileIdentity, String)> = BTreeSet::new();
    let mut write_pg_targets: BTreeSet<(String, u16, String, Option<String>, String)> =
        BTreeSet::new();
    for sink in &program.3 {
        match &sink.1.0 {
            Destination::File(rel, private, _) => {
                let host = fs_host
                    .as_ref()
                    .ok_or_else(|| "missing --root directory for file sink".to_owned())?;
                let (dest_path, maybe_id) = host.resolve_write_target(rel, *private)?;
                if read_paths.contains(&dest_path)
                    || maybe_id.is_some_and(|id| read_ids.contains(&id))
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
            Destination::DbUpsert(conn, table, _) => {
                if let Some((binding, maybe_id)) = db_resolved.get(conn) {
                    match (binding, maybe_id) {
                        (DbBinding::SqlitePath(_), Some(id)) => {
                            if source_file_ids.contains(id) {
                                return Err(format!(
                                    "db_upsert target '{conn}' overlaps a file source"
                                ));
                            }
                            if !write_sqlite_targets.insert((*id, table.clone())) {
                                return Err(format!(
                                    "multiple db_upsert sinks target the same SQLite table '{table}'"
                                ));
                            }
                        }
                        (DbBinding::PostgresUri(uri), _) => {
                            let (norm_schema, norm_name) =
                                match crate::db::split_pg_table_ref(table) {
                                    (Some(s), t) => (Some(s.to_owned()), t.to_owned()),
                                    (None, t) => (
                                        uri.search_path
                                            .clone()
                                            .or_else(|| Some("public".to_owned())),
                                        t.to_owned(),
                                    ),
                                };
                            let target = (
                                uri.host.to_ascii_lowercase(),
                                uri.port,
                                uri.database.clone(),
                                norm_schema,
                                norm_name,
                            );
                            if !write_pg_targets.insert(target) {
                                return Err(format!(
                                    "multiple db_upsert sinks target the same PostgreSQL table '{table}'"
                                ));
                            }
                        }
                        _ => {}
                    }
                }
            }
            Destination::Stdout => {}
        }
    }

    let plan_analysis = enable_pushdown.then(|| analyze_program(program, cfg.lock.as_ref()));
    let pending = Rc::new(RefCell::new(PendingCommits::new(program.3.len())));
    Ok(PreflightEnv {
        program,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        parquet_compression: cfg.parquet_compression,
        is_protected,
        plan_analysis,
        pending,
    })
}

fn execute_checked(
    cfg: &RunConfig,
    program: &Program,
    is_protected: bool,
    enable_pushdown: bool,
) -> Result<String, String> {
    let mut env = prepare_runtime_env(cfg, program, is_protected, enable_pushdown)?;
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
        _source_idx: usize,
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
                match binding {
                    DbBinding::SqlitePath(db_path) => stream_sqlite_source(
                        db_path,
                        DbEngine::Sqlite,
                        table,
                        entry_lock,
                        source,
                        sinks.on_ok,
                    ),
                    DbBinding::PostgresUri(uri) => {
                        stream_postgres_source(uri, table, entry_lock, source, sinks.on_ok)
                    }
                }
            }
            Adapter::Https(host, path, ..) => Err(format!(
                "live HTTPS source '{host}{path}' is unsupported in Phase 4"
            )),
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

        let res = match binding {
            DbBinding::SqlitePath(db_path) => {
                stream_sqlite_sql_group(db_path, &locks, group, &mut forward)
            }
            DbBinding::PostgresUri(uri) => {
                stream_postgres_sql_group(uri, &locks, group, &mut forward)
            }
        };
        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }
}

fn read_file_source<FOk, FBad>(
    fs_host: &HostFs,
    rel: &str,
    source: &Source,
    opt: &ParquetScanOpt,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let (fmt, comp) = detect_file_format(rel)?;
    let (file, _, _) = fs_host.open_read(rel)?;
    match fmt {
        FileFormat::Csv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open CSV stream '{rel}': {e}"))?;
            stream_csv_source(dec, source, b',', DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Tsv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open TSV stream '{rel}': {e}"))?;
            stream_csv_source(dec, source, b'\t', DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Json => {
            if comp != crate::formats::compress::CompressionKind::Plain {
                return Err(format!("compressed JSON input unsupported: '{rel}'"));
            }
            stream_json_array_source(file, source, DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Jsonl => {
            if comp != crate::formats::compress::CompressionKind::Plain {
                return Err(format!("compressed JSONL input unsupported: '{rel}'"));
            }
            stream_jsonl_source(file, source, DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Parquet => {
            let mut br = BufReader::with_capacity(256 * 1024, file);
            stream_parquet_source(
                &mut br,
                source,
                opt.projected_source_cols.as_deref(),
                opt.predicate.as_ref(),
                sinks,
            )
        }
    }
}
