#![forbid(unsafe_code)]

pub mod sinks;

use crate::db::sqlite::stream_sqlite_source;
use crate::ffi::cleanse;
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
use crate::host::lock::{DbEngine, EntryLock, SchemaLock, parse_lock};
use crate::host::policy::{Policy, intersect_policies, parse_policy};
use crate::host::sanitize_display;
use crate::ir::check::check as ir_check;
use crate::ir::integrity::job_outcome;
use crate::ir::{Adapter, Destination, Op, Program, Source, Wire};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::VmError;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use sinks::{PendingCommits, RuntimeSinkWriter, SinkOpenCtx};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, BufReader, Write};
use std::path::PathBuf;
use std::rc::Rc;

struct SecretBytes(Vec<u8>);

impl Drop for SecretBytes {
    fn drop(&mut self) {
        cleanse(&mut self.0);
    }
}

#[derive(Clone, Debug)]
pub struct RunConfig {
    pub file: PathBuf,
    pub policy: Policy,
    pub lock: Option<SchemaLock>,
    pub root: PathBuf,
    pub db_bindings: BTreeMap<String, PathBuf>,
    pub secret_files: BTreeMap<String, PathBuf>,
    pub allow_export: bool,
    pub parquet_compression: ParquetCompression,
}

fn parse_kv_pair(arg: &str, flag: &str) -> Result<(String, PathBuf), String> {
    let Some((k, v)) = arg.split_once('=') else {
        return Err(format!("expected NAME=PATH after {flag}"));
    };
    if k.is_empty() || v.is_empty() {
        return Err(format!("empty name or path after {flag}"));
    }
    Ok((k.to_owned(), PathBuf::from(v)))
}

fn collect_env_bindings(prefix: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in env::vars() {
        if let Some(rest) = k.strip_prefix(prefix)
            && !rest.is_empty()
        {
            out.insert(rest.to_owned(), v);
        }
    }
    out
}

fn lookup_env_binding(
    env_map: &BTreeMap<String, String>,
    name: &str,
) -> Result<Option<String>, String> {
    if let Some(exact) = env_map.get(name) {
        let upper = name.to_ascii_uppercase();
        if let Some(up_val) = env_map.get(&upper)
            && up_val != exact
        {
            return Err(format!("conflicting environment bindings for '{name}'"));
        }
        return Ok(Some(exact.clone()));
    }
    let mut matched: Option<String> = None;
    for (k, v) in env_map {
        if k.eq_ignore_ascii_case(name) {
            if let Some(prev) = &matched
                && prev != v
            {
                return Err(format!("conflicting case-variants in env for '{name}'"));
            }
            matched = Some(v.clone());
        }
    }
    Ok(matched)
}

pub fn parse_run_args(rest: &[String]) -> Result<RunConfig, String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut root: Option<PathBuf> = None;
    let mut db_bindings: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut secret_files: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut allow_export = false;
    let mut parquet_compression = ParquetCompression::Zstd;
    let mut file: Option<PathBuf> = None;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --lock".to_owned())?;
                if lock_path.is_some() {
                    return Err("duplicate --lock flag".into());
                }
                lock_path = Some(PathBuf::from(val));
            }
            "--root" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --root".to_owned())?;
                if root.is_some() {
                    return Err("duplicate --root flag".into());
                }
                root = Some(PathBuf::from(val));
            }
            "--db" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing NAME=PATH after --db".to_owned())?;
                let (name, path) = parse_kv_pair(val, "--db")?;
                if db_bindings.insert(name.clone(), path).is_some() {
                    return Err(format!("duplicate --db binding for '{name}'"));
                }
            }
            "--secret-file" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY=PATH after --secret-file".to_owned())?;
                let (key, path) = parse_kv_pair(val, "--secret-file")?;
                if secret_files.insert(key.clone(), path).is_some() {
                    return Err(format!("duplicate --secret-file binding for '{key}'"));
                }
            }
            "--allow-export" => {
                allow_export = true;
            }
            "--parquet-compression" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing codec after --parquet-compression".to_owned())?;
                parquet_compression = ParquetCompression::parse_cli(val)?;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{arg}' for dana run"));
            }
            arg => {
                if file.is_some() {
                    return Err(format!("unexpected extra argument '{arg}'"));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let file = file.ok_or_else(|| {
        "usage: dana run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH]... [--secret-file KEY=PATH]... [--allow-export] [--parquet-compression zstd|gzip|uncompressed] FILE".to_owned()
    })?;

    let mut all_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        all_policy_paths.extend(env::split_paths(&env_pol));
    }
    all_policy_paths.extend(policy_paths);

    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => lock_path = Some(env_lp),
            _ => {}
        }
    }

    let mut parsed_policies = Vec::with_capacity(all_policy_paths.len());
    for p in all_policy_paths {
        let bytes =
            fs::read(&p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
        let pol =
            parse_policy(&bytes).map_err(|e| format!("policy error in {}: {e}", p.display()))?;
        parsed_policies.push(pol);
    }
    let policy = intersect_policies(&parsed_policies);

    let lock = if let Some(lp) = lock_path {
        let bytes =
            fs::read(&lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
        Some(parse_lock(&bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?)
    } else {
        None
    };

    Ok(RunConfig {
        file,
        policy,
        lock,
        root: root.unwrap_or_else(|| PathBuf::from(".")),
        db_bindings,
        secret_files,
        allow_export,
        parquet_compression,
    })
}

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
    validate_supported_adapters(&unit.program, cfg.lock.as_ref())?;
    let res = execute_checked(cfg, &unit.program, is_protected);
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
    fs_host: HostFs,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, (PathBuf, DbEngine, FileIdentity)>,
    secrets: BTreeMap<String, SecretBytes>,
    parquet_compression: ParquetCompression,
    is_protected: bool,
    pending: Rc<RefCell<PendingCommits>>,
}

fn validate_supported_adapters(program: &Program, lock: Option<&SchemaLock>) -> Result<(), String> {
    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, ..) => {
                return Err(format!(
                    "live HTTPS source '{host}{path}' is unsupported in Phase 3 (deferred to Phase 5)"
                ));
            }
            Adapter::Db(conn, table) => {
                let lock = lock.ok_or_else(|| {
                    format!("database source '{conn}.{table}' requires schema.lock")
                })?;
                let sec = lock
                    .databases
                    .get(conn)
                    .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
                if sec.engine != DbEngine::Sqlite {
                    return Err(format!(
                        "database source '{conn}.{table}' uses {:?} which is unsupported in Phase 3 (only sqlite is supported)",
                        sec.engine
                    ));
                }
            }
            Adapter::File(_) => {}
        }
    }
    for sink in &program.3 {
        if let Destination::DbUpsert(conn, table, _) = &sink.1.0 {
            let lock = lock
                .ok_or_else(|| format!("db_upsert target '{conn}.{table}' requires schema.lock"))?;
            let sec = lock
                .databases
                .get(conn)
                .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
            if sec.engine != DbEngine::Sqlite {
                return Err(format!(
                    "db_upsert target '{conn}.{table}' uses {:?} which is unsupported in Phase 3 (only sqlite is supported)",
                    sec.engine
                ));
            }
        }
    }
    Ok(())
}

fn prepare_runtime_env<'a>(
    cfg: &'a RunConfig,
    program: &'a Program,
    is_protected: bool,
) -> Result<PreflightEnv<'a>, String> {
    let env_dbs = collect_env_bindings("DANA_DB_");
    let env_secrets = collect_env_bindings("DANA_SECRET_");

    let mut db_names: BTreeSet<String> = BTreeSet::new();
    let mut need_secrets: BTreeSet<String> = BTreeSet::new();

    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, ..) => {
                return Err(format!(
                    "live HTTPS source '{host}{path}' is unsupported in Phase 3 (deferred to Phase 5)"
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
                if sec.engine != DbEngine::Sqlite {
                    return Err(format!(
                        "database source '{conn}.{table}' uses {:?} which is unsupported in Phase 3 (only sqlite is supported)",
                        sec.engine
                    ));
                }
                if !sec.tables.contains_key(table) {
                    return Err(format!("table '{conn}.{table}' missing from schema.lock"));
                }
                db_names.insert(conn.clone());
            }
            Adapter::File(rel) => {
                let _ = detect_file_format(rel)?;
            }
        }
    }

    for sink in &program.3 {
        match &sink.1.0 {
            Destination::Stdout => {}
            Destination::File(rel, ..) => {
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
                if sec.engine != DbEngine::Sqlite {
                    return Err(format!(
                        "db_upsert target '{conn}.{table}' uses {:?} which is unsupported in Phase 3 (only sqlite is supported)",
                        sec.engine
                    ));
                }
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

    let mut secrets: BTreeMap<String, SecretBytes> = BTreeMap::new();
    for (k, path) in &cfg.secret_files {
        if lookup_env_binding(&env_secrets, k)?.is_some() {
            return Err(format!(
                "conflicting --secret-file and DANA_SECRET_* binding for '{k}'"
            ));
        }
        let (raw, id) = read_private_secret_file(path)?;
        read_ids.insert(id);
        if let Ok(canon) = fs::canonicalize(path) {
            read_paths.insert(canon);
        }
        secrets.insert(k.clone(), SecretBytes(raw));
    }
    for (k, val) in &env_secrets {
        if !secrets.contains_key(k) {
            secrets.insert(k.clone(), SecretBytes(val.as_bytes().to_vec()));
        }
    }
    for key in &need_secrets {
        let maybe_sec = if let Some(s) = secrets.get(key) {
            Some(s)
        } else if let Some(val) = lookup_env_binding(&env_secrets, key)? {
            secrets.insert(key.clone(), SecretBytes(val.into_bytes()));
            secrets.get(key)
        } else {
            None
        };
        let sec = maybe_sec.ok_or_else(|| format!("missing runtime secret '{key}'"))?;
        if sec.0.len() < 32 {
            return Err(format!(
                "runtime secret '{key}' must be at least 32 bytes for pseudonymize"
            ));
        }
    }

    let mut db_resolved: BTreeMap<String, (PathBuf, DbEngine, FileIdentity)> = BTreeMap::new();
    let mut db_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for conn in &db_names {
        let cli_p = cfg.db_bindings.get(conn);
        let env_p = lookup_env_binding(&env_dbs, conn)?.map(PathBuf::from);
        let raw_path = match (cli_p, env_p) {
            (Some(c), Some(e)) => {
                let c_res = resolve_host_sqlite_path(c)?.0;
                let e_res = resolve_host_sqlite_path(&e)?.0;
                if c_res != e_res {
                    return Err(format!(
                        "conflicting --db and DANA_DB_* binding for '{conn}'"
                    ));
                }
                c.clone()
            }
            (Some(c), None) => c.clone(),
            (None, Some(e)) => e,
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
        db_resolved.insert(conn.clone(), (pb, DbEngine::Sqlite, id));
    }

    let fs_host = HostFs::new(&cfg.root)?;
    let mut source_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for src in &program.1 {
        if let Adapter::File(rel) = &src.1.0 {
            let (path, id) = fs_host.resolve_existing_no_symlinks(rel)?;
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
        match &sink.1.0 {
            Destination::File(rel, private, _) => {
                let (dest_path, maybe_id) = fs_host.resolve_write_target(rel, *private)?;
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
            Destination::DbUpsert(conn, ..) => {
                if let Some((_, _, id)) = db_resolved.get(conn)
                    && source_file_ids.contains(id)
                {
                    return Err(format!("db_upsert target '{conn}' overlaps a file source"));
                }
            }
            Destination::Stdout => {}
        }
    }

    let pending = Rc::new(RefCell::new(PendingCommits::new(program.3.len())));
    Ok(PreflightEnv {
        program,
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        parquet_compression: cfg.parquet_compression,
        is_protected,
        pending,
    })
}

fn execute_checked(
    cfg: &RunConfig,
    program: &Program,
    is_protected: bool,
) -> Result<String, String> {
    let mut env = prepare_runtime_env(cfg, program, is_protected)?;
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
            Adapter::File(rel) => read_file_source(&self.fs_host, rel, source, opt, &mut sinks),
            Adapter::Db(conn, table) => {
                let Some((db_path, engine, _)) = self.db_resolved.get(conn) else {
                    return Err(VmError::Host(format!("missing DB binding for '{conn}'")));
                };
                let Some(entry_lock) = self.lock.and_then(|l| l.lookup_db(conn, table)) else {
                    return Err(VmError::Host(format!(
                        "missing schema.lock entry for '{conn}.{table}'"
                    )));
                };
                stream_sqlite_source(db_path, *engine, table, entry_lock, source, sinks.on_ok)
            }
            Adapter::Https(host, path, ..) => Err(format!(
                "live HTTPS source '{host}{path}' is unsupported in Phase 3"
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
        let db_resolved: Option<(&std::path::Path, DbEngine, &EntryLock)> =
            if let Destination::DbUpsert(conn, table, _) = &sink.1.0 {
                let (db_path, engine, _) = self
                    .db_resolved
                    .get(conn)
                    .ok_or_else(|| VmError::Host(format!("missing DB binding for '{conn}'")))?;
                let lock = self
                    .lock
                    .and_then(|l| l.lookup_db(conn, table))
                    .ok_or_else(|| {
                        VmError::Host(format!("missing schema.lock entry for '{conn}.{table}'"))
                    })?;
                Some((db_path.as_path(), *engine, lock))
            } else {
                None
            };
        let open_ctx = SinkOpenCtx {
            fs_host: &self.fs_host,
            parquet_compression: self.parquet_compression,
            is_protected: self.is_protected,
            pending: Rc::clone(&self.pending),
        };
        let w = RuntimeSinkWriter::open(sink_idx, sink, db_resolved, &open_ctx)?;
        Ok(Box::new(w))
    }

    fn secret(&self, key_name: &str) -> Option<&[u8]> {
        self.secrets.get(key_name).map(|s| s.0.as_slice())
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
