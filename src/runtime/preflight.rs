#![forbid(unsafe_code)]

use crate::db::{DbBinding, is_postgres_uri, parse_postgres_uri, split_pg_table_ref};
use crate::ffi::SecretBuf;
use crate::formats::compress::{CompressionKind, StreamDecoder};
use crate::formats::csv::stream_csv_source;
use crate::formats::fs_safe::{
    FileIdentity, HostFs, read_private_secret_file, resolve_host_sqlite_path,
};
use crate::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use crate::formats::parquet::reader::stream_parquet_source;
use crate::formats::{FileFormat, StreamSinks, detect_file_format};
use crate::host::lock::DbEngine;
use crate::ir::check::https_keys;
use crate::ir::{Adapter, Context, Destination, Op, Program, Source};
use crate::net::https::ssrf::{validate_bearer_token, validate_target_host_path};
use crate::net::https::{HttpsFetchContext, HttpsRuntimeOptions, stream_https_source};
use crate::runtime::args::{
    RunConfig, collect_env_bindings, collect_env_secrets, lookup_env_binding, lookup_env_secret,
};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::BufReader;
use std::path::PathBuf;
use std::rc::Rc;

pub(super) struct ProgramResources {
    pub(super) db_names: BTreeSet<String>,
    pub(super) need_pseudonym_secrets: BTreeSet<String>,
    pub(super) need_https_secrets: BTreeSet<String>,
    pub(super) has_file_source: bool,
    pub(super) has_file_sink: bool,
}

pub(super) fn validate_supported_adapters(
    program: &Program,
    cfg: &RunConfig,
) -> Result<(), String> {
    let lock = cfg.lock.as_ref();
    let env_dbs = collect_env_bindings("DANA_DB_");
    let env_secrets = collect_env_secrets();
    let check_db = |conn: &str, table: &str, label: &str| -> Result<(), String> {
        let lock = lock.ok_or_else(|| format!("{label} requires schema.lock"))?;
        let sec = lock
            .databases
            .get(conn)
            .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
        if !sec.tables.contains_key(table) {
            return Err(format!("table '{conn}.{table}' missing from schema.lock"));
        }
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
            Adapter::Https(host, path, cred, ..) => {
                let lock = lock
                    .ok_or_else(|| format!("HTTPS source '{host}{path}' requires schema.lock"))?;
                if lock.lookup_https(host, path).is_none() {
                    return Err(format!(
                        "HTTPS source '{host}{path}' missing from schema.lock"
                    ));
                }
                validate_target_host_path(host, path)?;
                if let Some(key) = cred {
                    let has_cli = cfg.secret_files.contains_key(key);
                    let has_env = lookup_env_secret(&env_secrets, key)?.is_some();
                    if !has_cli && !has_env {
                        return Err(format!(
                            "missing host https bearer secret '{key}' (pass --secret-file {key}=PATH or set DANA_SECRET_{key})"
                        ));
                    }
                }
            }
            Adapter::Db(conn, table) => {
                check_db(conn, table, &format!("database source '{conn}.{table}'"))?;
            }
            Adapter::File(rel) => {
                let _ = detect_file_format(rel)?;
            }
        }
    }
    for sink in &program.3 {
        match &sink.1.0 {
            Destination::DbUpsert(conn, table, _) => {
                check_db(conn, table, &format!("db_upsert target '{conn}.{table}'"))?;
            }
            Destination::File(rel, ..) => {
                let _ = detect_file_format(rel)?;
            }
            Destination::Stdout => {}
        }
    }
    Ok(())
}

pub(super) fn collect_program_resources(
    program: &Program,
    cfg: &RunConfig,
) -> Result<ProgramResources, String> {
    let mut db_names: BTreeSet<String> = BTreeSet::new();
    let mut need_pseudonym_secrets: BTreeSet<String> = BTreeSet::new();
    let mut need_https_secrets: BTreeSet<String> = BTreeSet::new();
    let mut has_file_source = false;
    let mut has_file_sink = false;

    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, cred, ..) => {
                let lock = cfg
                    .lock
                    .as_ref()
                    .ok_or_else(|| format!("HTTPS source '{host}{path}' requires schema.lock"))?;
                if lock.lookup_https(host, path).is_none() {
                    return Err(format!(
                        "HTTPS source '{host}{path}' missing from schema.lock"
                    ));
                }
                validate_target_host_path(host, path)?;
                if let Some(key) = cred {
                    need_https_secrets.insert(key.clone());
                }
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
                has_file_source = true;
                let _ = detect_file_format(rel)?;
            }
        }
    }

    for sink in &program.3 {
        match &sink.1.0 {
            Destination::Stdout => {}
            Destination::File(rel, ..) => {
                has_file_sink = true;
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
            need_pseudonym_secrets.insert(key.clone());
        }
    }

    Ok(ProgramResources {
        db_names,
        need_pseudonym_secrets,
        need_https_secrets,
        has_file_source,
        has_file_sink,
    })
}

pub(super) fn load_runtime_secrets(
    cfg: &RunConfig,
    need_pseudonym_secrets: &BTreeSet<String>,
    need_https_secrets: &BTreeSet<String>,
    read_ids: &mut BTreeSet<FileIdentity>,
    read_paths: &mut BTreeSet<PathBuf>,
) -> Result<BTreeMap<String, Rc<SecretBuf>>, String> {
    let env_secrets = collect_env_secrets();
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
    for key in need_pseudonym_secrets.union(need_https_secrets) {
        if !secrets.contains_key(key)
            && let Some(val) = lookup_env_secret(&env_secrets, key)?
        {
            secrets.insert(key.clone(), Rc::new(SecretBuf::new(val.to_vec())));
        }
        let sec = secrets
            .get(key)
            .ok_or_else(|| format!("missing runtime secret '{key}'"))?;
        if need_pseudonym_secrets.contains(key) && sec.len() < 32 {
            return Err(format!(
                "runtime secret '{key}' must be at least 32 bytes for pseudonymize"
            ));
        }
        if need_https_secrets.contains(key) {
            let _ = validate_bearer_token(sec.as_bytes())?;
        }
    }
    Ok(secrets)
}

pub(super) fn resolve_db_bindings(
    cfg: &RunConfig,
    db_names: &BTreeSet<String>,
    read_ids: &mut BTreeSet<FileIdentity>,
    read_paths: &mut BTreeSet<PathBuf>,
    db_file_ids: &mut BTreeSet<FileIdentity>,
) -> Result<BTreeMap<String, (DbBinding, Option<FileIdentity>)>, String> {
    let env_dbs = collect_env_bindings("DANA_DB_");
    let mut db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)> = BTreeMap::new();
    let mut sqlite_paths = BTreeMap::new();
    for conn in db_names {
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
                if read_ids.contains(&id) && !db_file_ids.contains(&id) {
                    return Err(format!("SQLite database '{conn}' overlaps a secret file"));
                }
                let pb = PathBuf::from(resolved_str);
                let first_path = sqlite_paths.entry(id).or_insert_with(|| pb.clone());
                if *first_path != pb {
                    return Err(format!(
                        "SQLite database '{conn}' aliases a database through a different path"
                    ));
                }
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
    Ok(db_resolved)
}

pub(super) fn check_db_upsert_target_aliases(
    program: &Program,
    db_resolved: &BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    source_file_ids: &BTreeSet<FileIdentity>,
) -> Result<(), String> {
    let mut write_sqlite_targets = BTreeSet::new();
    let mut write_pg_targets: BTreeSet<(String, u16, String, Option<String>, String)> =
        BTreeSet::new();
    for sink in &program.3 {
        if let Destination::DbUpsert(conn, table, _) = &sink.1.0
            && let Some((binding, maybe_id)) = db_resolved.get(conn)
        {
            match (binding, maybe_id) {
                (DbBinding::SqlitePath(_), Some(id)) => {
                    if source_file_ids.contains(id) {
                        return Err(format!("db_upsert target '{conn}' overlaps a file source"));
                    }
                    if !write_sqlite_targets.insert(*id) {
                        return Err(format!(
                            "multiple db_upsert sinks target the same SQLite database at '{conn}.{table}'"
                        ));
                    }
                }
                (DbBinding::PostgresUri(uri), _) => {
                    let (norm_schema, norm_name) = match split_pg_table_ref(table) {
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
    Ok(())
}

pub(super) fn read_file_source<FOk, FBad>(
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
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSON input unsupported: '{rel}'"));
            }
            stream_json_array_source(file, source, DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Jsonl => {
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSONL input unsupported: '{rel}'"));
            }
            stream_jsonl_source(file, source, DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Parquet => {
            let mut br = BufReader::with_capacity(256 * 1024, file);
            stream_parquet_source(&mut br, source, opt.projected_source_cols.as_deref(), sinks)
        }
    }
}

pub(super) fn read_https_source<FOk, FBad>(
    source_idx: usize,
    source: &Source,
    context: &Context,
    secrets: &BTreeMap<String, Rc<SecretBuf>>,
    https_opts: &HttpsRuntimeOptions,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let Adapter::Https(host, _, cred, _, _) = &source.1.0 else {
        return Err("expected HTTPS source".into());
    };
    let query_keys = https_keys(context, &source.1.0, &source.1.1.4)
        .map_err(|_| "HTTPS source denied by policy".to_owned())?;
    let bearer_secret = match cred {
        Some(key) => Some(
            secrets
                .get(key)
                .map(Rc::as_ref)
                .ok_or_else(|| format!("missing runtime secret '{key}'"))?,
        ),
        None => None,
    };
    let endpoint_override = https_opts.overrides.get(host);
    let fetch_ctx = HttpsFetchContext {
        source_idx,
        query_keys,
        bearer_secret,
        limits: &https_opts.limits,
        endpoint_override,
        batch_size: DEFAULT_BATCH_SIZE,
    };
    let _ = stream_https_source(source, &fetch_ctx, sinks)?;
    Ok(())
}
