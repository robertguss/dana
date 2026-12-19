#![forbid(unsafe_code)]

use crate::db::{DbBinding, is_postgres_uri, parse_postgres_uri, split_pg_table_ref};
use crate::formats::compress::{CompressionKind, StreamDecoder};
use crate::formats::csv::stream_csv_source_budgeted;
use crate::formats::fs_safe::{
    FileIdentity, HostFs, read_private_secret_file, resolve_host_sqlite_path,
};
use crate::formats::json_io::{stream_json_array_source_budgeted, stream_jsonl_source_budgeted};
use crate::formats::parquet::reader::stream_parquet_source_budgeted;
use crate::formats::{FileFormat, StreamSinks, detect_file_format};
use crate::runtime::args::{
    RunConfig, collect_env_bindings, collect_env_secrets, lookup_env_binding, lookup_env_secret,
};
use crate::secret::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::budget::VmMemoryBudget;
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::IntoPushFlow;
use dana_core::host::lock::DbEngine;
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{Adapter, Destination, Op, Program, Source};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::rc::Rc;

pub(super) struct PreparedResources {
    pub(super) fs_host: Option<HostFs>,
    pub(super) db_resolved: BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    pub(super) secrets: BTreeMap<String, Rc<SecretBuf>>,
    pub(super) file_ids: BTreeSet<FileIdentity>,
}

fn live_sources(program: &Program, active: &BTreeSet<usize>) -> BTreeSet<usize> {
    active
        .iter()
        .filter_map(|&step| match program.plans[step].1 {
            Op::Read(source, _) => Some(source),
            _ => None,
        })
        .collect()
}

pub(super) fn validate_supported_adapters(
    program: &Program,
    cfg: &RunConfig,
) -> Result<(), String> {
    let lock = cfg.lock.as_ref();
    let env_dbs = collect_env_bindings("DANA_DB_");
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
    for i in live_sources(program, &sink_steps(program)) {
        let src = &program.sources[i];
        match &src.ty.0 {
            Adapter::Db(conn, table) => {
                check_db(conn, table, &format!("database source '{conn}.{table}'"))?;
            }
            Adapter::File(rel, _) => {
                let _ = detect_file_format(rel)?;
            }
        }
    }
    for sink in &program.sinks {
        match &sink.ty.0 {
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

struct ResourceUsage {
    sources: BTreeSet<usize>,
    db_names: BTreeSet<String>,
    need_pseudonym_secrets: BTreeSet<String>,
    has_file_source: bool,
    has_file_sink: bool,
}

fn collect_resource_usage(program: &Program) -> ResourceUsage {
    let active = sink_steps(program);
    let sources = live_sources(program, &active);
    let mut db_names = BTreeSet::new();
    let mut has_file_source = false;
    let mut has_file_sink = false;
    for &index in &sources {
        match &program.sources[index].ty.0 {
            Adapter::Db(conn, _) => {
                db_names.insert(conn.clone());
            }
            Adapter::File(_, _) => has_file_source = true,
        }
    }
    for sink in &program.sinks {
        match &sink.ty.0 {
            Destination::DbUpsert(conn, ..) => {
                db_names.insert(conn.clone());
            }
            Destination::File(..) => has_file_sink = true,
            Destination::Stdout => {}
        }
    }
    let need_pseudonym_secrets = active
        .iter()
        .filter_map(|&step| match &program.plans[step].1 {
            Op::Pseudonymize(_, _, key, _) => Some(key.clone()),
            _ => None,
        })
        .collect();
    ResourceUsage {
        sources,
        db_names,
        need_pseudonym_secrets,
        has_file_source,
        has_file_sink,
    }
}

pub(super) fn prepare_resources(
    program: &Program,
    cfg: &RunConfig,
    preview: bool,
) -> Result<PreparedResources, String> {
    let usage = collect_resource_usage(program);
    let mut read_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    let mut read_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut db_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();

    let secrets = load_runtime_secrets(
        cfg,
        &usage.need_pseudonym_secrets,
        &mut read_ids,
        &mut read_paths,
    )?;
    let db_resolved = resolve_db_bindings(
        cfg,
        &usage.db_names,
        &mut read_ids,
        &mut read_paths,
        &mut db_file_ids,
    )?;

    let fs_host = match &cfg.root {
        Some(root_dir) => Some(HostFs::new(root_dir)?),
        None if usage.has_file_source || (!preview && usage.has_file_sink) => {
            let required = if preview {
                "file sources"
            } else {
                "file sources and sinks"
            };
            return Err(format!(
                "{required} require --root DIR or DANA_ROOT environment variable"
            ));
        }
        None => None,
    };

    let source_file_ids = register_source_file_ids(
        program,
        &usage.sources,
        fs_host.as_ref(),
        &db_resolved,
        &db_file_ids,
        &mut read_ids,
        &mut read_paths,
    )?;

    let mut file_ids: BTreeSet<FileIdentity> = read_ids.clone();
    if preview {
        if let Some(ref host) = fs_host {
            check_preview_sink_aliases(program, host, &read_paths, &read_ids, &mut file_ids)?;
        }
    } else {
        check_write_sink_aliases(
            program,
            fs_host.as_ref(),
            &read_paths,
            &read_ids,
            &mut file_ids,
        )?;
    }
    check_db_upsert_target_aliases(program, &db_resolved, &source_file_ids)?;
    Ok(PreparedResources {
        fs_host,
        db_resolved,
        secrets,
        file_ids,
    })
}

fn register_source_file_ids(
    program: &Program,
    sources: &BTreeSet<usize>,
    fs_host: Option<&HostFs>,
    db_resolved: &BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    db_file_ids: &BTreeSet<FileIdentity>,
    read_ids: &mut BTreeSet<FileIdentity>,
    read_paths: &mut BTreeSet<PathBuf>,
) -> Result<BTreeSet<FileIdentity>, String> {
    let mut source_file_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    let mut source_sqlite_targets: BTreeSet<(FileIdentity, String)> = BTreeSet::new();
    for &index in sources {
        let src = &program.sources[index];
        match &src.ty.0 {
            Adapter::File(rel, _) => {
                let host =
                    fs_host.ok_or_else(|| "missing --root directory for file source".to_owned())?;
                let (path, id) = host.resolve_existing_no_symlinks(rel)?;
                if db_file_ids.contains(&id) {
                    return Err(format!(
                        "source file '{rel}' overlaps a host SQLite database"
                    ));
                }
                if !source_file_ids.insert(id) {
                    return Err(format!("multiple file sources alias the same file '{rel}'"));
                }
                read_ids.insert(id);
                read_paths.insert(path);
            }
            Adapter::Db(conn, table) => {
                if let Some((DbBinding::SqlitePath(_), Some(id))) = db_resolved.get(conn)
                    && !source_sqlite_targets.insert((*id, table.to_ascii_lowercase()))
                {
                    return Err(format!(
                        "multiple database sources alias the same SQLite table '{conn}.{table}'"
                    ));
                }
            }
        }
    }
    Ok(source_file_ids)
}

fn check_preview_sink_aliases(
    program: &Program,
    host: &HostFs,
    read_paths: &BTreeSet<PathBuf>,
    read_ids: &BTreeSet<FileIdentity>,
    file_ids: &mut BTreeSet<FileIdentity>,
) -> Result<(), String> {
    let mut write_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut write_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for sink in &program.sinks {
        if let Destination::File(rel, ..) = &sink.ty.0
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
            file_ids.insert(existing_id);
        }
    }
    Ok(())
}

fn check_write_sink_aliases(
    program: &Program,
    fs_host: Option<&HostFs>,
    read_paths: &BTreeSet<PathBuf>,
    read_ids: &BTreeSet<FileIdentity>,
    file_ids: &mut BTreeSet<FileIdentity>,
) -> Result<(), String> {
    let mut write_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut write_ids: BTreeSet<FileIdentity> = BTreeSet::new();
    for sink in &program.sinks {
        if let Destination::File(rel, private, _) = &sink.ty.0 {
            let host =
                fs_host.ok_or_else(|| "missing --root directory for file sink".to_owned())?;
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
            if let Some(id) = maybe_id {
                if !write_ids.insert(id) {
                    return Err(format!("multiple file sinks alias the same file '{rel}'"));
                }
                file_ids.insert(id);
            }
        }
    }
    Ok(())
}

fn load_runtime_secrets(
    cfg: &RunConfig,
    need_pseudonym_secrets: &BTreeSet<String>,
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
    for key in need_pseudonym_secrets {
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
    Ok(secrets)
}

fn resolve_db_bindings(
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
                db_resolved.insert(conn.clone(), (DbBinding::PostgresUri(Box::new(uri)), None));
            }
        }
    }
    Ok(db_resolved)
}

fn check_db_upsert_target_aliases(
    program: &Program,
    db_resolved: &BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    source_file_ids: &BTreeSet<FileIdentity>,
) -> Result<(), String> {
    let mut write_sqlite_targets = BTreeSet::new();
    let mut write_pg_targets: BTreeSet<(String, u16, String, Option<String>, String)> =
        BTreeSet::new();
    for sink in &program.sinks {
        if let Destination::DbUpsert(conn, table, _) = &sink.ty.0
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

pub(super) fn read_file_source<FOk, FBad, ROk>(
    fs_host: &HostFs,
    rel: &str,
    source: &Source,
    opt: &ParquetScanOpt,
    budget: &VmMemoryBudget,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let (fmt, comp) = detect_file_format(rel)?;
    let (file, _, _) = fs_host.open_read(rel)?;
    match fmt {
        FileFormat::Csv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open CSV stream '{rel}': {e}"))?;
            stream_csv_source_budgeted(dec, source, b',', DEFAULT_BATCH_SIZE, Some(budget), sinks)
        }
        FileFormat::Tsv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open TSV stream '{rel}': {e}"))?;
            stream_csv_source_budgeted(dec, source, b'\t', DEFAULT_BATCH_SIZE, Some(budget), sinks)
        }
        FileFormat::Json => {
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSON input unsupported: '{rel}'"));
            }
            stream_json_array_source_budgeted(file, source, DEFAULT_BATCH_SIZE, Some(budget), sinks)
        }
        FileFormat::Jsonl => {
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSONL input unsupported: '{rel}'"));
            }
            stream_jsonl_source_budgeted(file, source, DEFAULT_BATCH_SIZE, Some(budget), sinks)
        }
        FileFormat::Parquet => stream_parquet_source_budgeted(
            file,
            source,
            opt.projected_source_cols.as_deref(),
            Some(budget),
            sinks,
        ),
    }
}
