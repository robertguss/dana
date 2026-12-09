#![forbid(unsafe_code)]

use crate::db::postgres::PostgresClient;
use crate::db::postgres::codec::oid;
use crate::db::sqlite_ext::introspect_sqlite_tables;
use crate::db::{is_postgres_uri, parse_postgres_uri, redact_uri_credentials, split_pg_table_ref};
use crate::runtime::args::load_host_policy_and_lock;
use dana_core::host::lock::{
    ColLock, DbEngine, DbSection, EntryLock, NativeType, SchemaLock, parse_lock,
};
use dana_core::host::lock_fmt::{format_lock, merge_entry_preserving_floors};
use dana_core::host::policy::Policy;
use dana_core::host::{has_no_controls, is_ident, sanitize_display};
use dana_core::ir::Target;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct SchemaSyncConfig {
    pub db_bindings: BTreeMap<String, String>,
    pub existing_lock: Option<SchemaLock>,
    pub policy: Option<Policy>,
    pub pg_schemas: Vec<String>,
}

impl fmt::Debug for SchemaSyncConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let redacted: BTreeMap<&String, String> = self
            .db_bindings
            .iter()
            .map(|(k, v)| (k, redact_uri_credentials(v)))
            .collect();
        f.debug_struct("SchemaSyncConfig")
            .field("db_bindings", &redacted)
            .field("existing_lock", &self.existing_lock)
            .field("policy", &self.policy)
            .field("pg_schemas", &self.pg_schemas)
            .finish()
    }
}

pub fn schema_sync_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_schema_sync_args(rest)?;
    let out = run_schema_sync(&cfg)?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn parse_schema_sync_args(rest: &[String]) -> Result<SchemaSyncConfig, String> {
    let mut db_bindings: BTreeMap<String, String> = BTreeMap::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut pg_schemas: Vec<String> = Vec::new();

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--db" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing NAME=PATH_OR_URI after --db".to_owned())?;
                let Some((name, spec)) = val.split_once('=') else {
                    return Err("expected NAME=PATH_OR_URI after --db".into());
                };
                if !is_ident(name) || spec.is_empty() {
                    return Err("invalid database name or binding after --db".into());
                }
                if db_bindings
                    .insert(name.to_owned(), spec.to_owned())
                    .is_some()
                {
                    return Err(format!("duplicate --db binding for '{name}'"));
                }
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
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--schema" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing schema name after --schema".to_owned())?;
                if !has_no_controls(val) || val.contains('.') {
                    return Err("invalid PostgreSQL schema name after --schema".into());
                }
                if !pg_schemas.contains(val) {
                    pg_schemas.push(val.clone());
                }
            }
            arg => {
                let clean = sanitize_display(&redact_uri_credentials(arg));
                return Err(format!(
                    "unexpected argument '{clean}' for dana schema-sync\nusage: dana schema-sync --db NAME=PATH_OR_URI... [--lock PATH] [--policy PATH]... [--schema NAME]..."
                ));
            }
        }
        i += 1;
    }

    if db_bindings.is_empty() {
        return Err(
            "usage: dana schema-sync --db NAME=PATH_OR_URI... [--lock PATH] [--policy PATH]... [--schema NAME]..."
                .into(),
        );
    }

    let (policy, existing_lock) = load_host_policy_and_lock(&policy_paths, lock_path)?;

    Ok(SchemaSyncConfig {
        db_bindings,
        existing_lock,
        policy,
        pg_schemas,
    })
}

pub fn run_schema_sync(cfg: &SchemaSyncConfig) -> Result<String, String> {
    let (formatted, notices) = run_schema_sync_with_notices(cfg)?;
    let mut stderr = io::stderr();
    for notice in notices {
        let _ = writeln!(stderr, "{notice}");
    }
    Ok(formatted)
}

pub fn run_schema_sync_with_notices(
    cfg: &SchemaSyncConfig,
) -> Result<(String, Vec<String>), String> {
    let mut result = cfg.existing_lock.clone().unwrap_or_default();
    let mut notices = Vec::new();

    for (db_name, spec) in &cfg.db_bindings {
        if !is_ident(db_name) {
            return Err(format!(
                "invalid database identifier '{}'",
                sanitize_display(db_name)
            ));
        }
        let prev_sec = cfg
            .existing_lock
            .as_ref()
            .and_then(|l| l.databases.get(db_name));

        let new_sec = if is_postgres_uri(spec) {
            sync_postgres_db(
                db_name,
                spec,
                prev_sec,
                cfg.policy.as_ref(),
                &cfg.pg_schemas,
                &mut notices,
            )?
        } else {
            sync_sqlite_db(
                db_name,
                Path::new(spec),
                prev_sec,
                cfg.policy.as_ref(),
                &mut notices,
            )?
        };
        if new_sec.tables.is_empty() {
            return Err(format!(
                "schema-sync found no eligible tables in database '{db_name}'"
            ));
        }
        result.databases.insert(db_name.clone(), new_sec);
    }

    let formatted = format_lock(&result);
    parse_lock(formatted.as_bytes())
        .map_err(|e| format!("internal error: generated non-canonical lock: {e}"))?;
    Ok((formatted, notices))
}

fn table_permitted_by_policy(policy: Option<&Policy>, db_name: &str, table: &str) -> bool {
    let Some(pol) = policy else {
        return true;
    };
    let target = Target::Db(db_name.to_owned(), table.to_owned());
    pol.read.contains_key(&target) || pol.write.contains_key(&target)
}

fn validate_catalog_name(kind: &str, name: &str) -> Result<(), String> {
    if !has_no_controls(name) {
        return Err(format!(
            "unsupported control or forbidden character in {kind} name '{}'",
            sanitize_display(name)
        ));
    }
    Ok(())
}

fn select_synced_columns(
    engine_label: &str,
    table_name: &str,
    prev_entry: Option<&EntryLock>,
    mut live_supported: BTreeMap<String, ColLock>,
    live_order: Vec<String>,
    notices: &mut Vec<String>,
) -> Result<Vec<ColLock>, String> {
    if let Some(prev) = prev_entry {
        let mut projected = Vec::with_capacity(prev.columns.len());
        for prev_col in &prev.columns {
            if let Some(live_col) = live_supported.remove(&prev_col.name) {
                projected.push(live_col);
            } else {
                notices.push(format!(
                    "notice: dropped unavailable projected {engine_label} column '{}.{}'",
                    sanitize_display(table_name),
                    sanitize_display(&prev_col.name)
                ));
            }
        }
        if projected.is_empty() {
            return Err(format!(
                "{engine_label} table '{}' existing lock projection matches zero supported live columns",
                sanitize_display(table_name)
            ));
        }
        return Ok(projected);
    }
    let mut cols = Vec::with_capacity(live_order.len());
    for name in live_order {
        if let Some(col) = live_supported.remove(&name) {
            cols.push(col);
        }
    }
    if cols.is_empty() {
        return Err(format!(
            "{engine_label} table '{}' has zero supported columns",
            sanitize_display(table_name)
        ));
    }
    Ok(cols)
}

fn sync_sqlite_db(
    db_name: &str,
    db_path: &Path,
    prev_sec: Option<&DbSection>,
    policy: Option<&Policy>,
    notices: &mut Vec<String>,
) -> Result<DbSection, String> {
    if let Some(prev) = prev_sec
        && prev.engine != DbEngine::Sqlite
    {
        return Err(format!(
            "database '{db_name}' in existing lock is {:?}, cannot sync as sqlite",
            prev.engine
        ));
    }
    let raw_tables = introspect_sqlite_tables(db_path)?;
    let mut tables = BTreeMap::new();
    for tbl in raw_tables {
        if !table_permitted_by_policy(policy, db_name, &tbl.name) {
            continue;
        }
        validate_catalog_name("SQLite table", &tbl.name)?;
        let prev_entry = prev_sec.and_then(|s| s.tables.get(&tbl.name));
        let mut live_supported = BTreeMap::new();
        let mut live_order = Vec::with_capacity(tbl.columns.len());
        for col in tbl.columns {
            if col.hidden != 0 {
                notices.push(format!(
                    "notice: skipped hidden/generated SQLite column '{}.{}'",
                    sanitize_display(&tbl.name),
                    sanitize_display(&col.name)
                ));
                continue;
            }
            let Some(detected_nt) = col.native_type else {
                notices.push(format!(
                    "notice: skipped unsupported SQLite column '{}.{}' (declared type '{}')",
                    sanitize_display(&tbl.name),
                    sanitize_display(&col.name),
                    sanitize_display(&col.declared_type)
                ));
                continue;
            };
            validate_catalog_name("SQLite column", &col.name)?;
            let nt =
                preserve_sqlite_native_type(prev_entry.and_then(|e| e.col(&col.name)), detected_nt);
            live_order.push(col.name.clone());
            live_supported.insert(
                col.name.clone(),
                ColLock {
                    name: col.name,
                    native_type: nt,
                    base: nt.base(),
                    nullable: col.nullable,
                    tags: Vec::new(),
                    trust_override: None,
                    person_id: false,
                    non_additive: false,
                },
            );
        }
        let cols = select_synced_columns(
            "SQLite",
            &tbl.name,
            prev_entry,
            live_supported,
            live_order,
            notices,
        )?;
        let proposed = EntryLock {
            row: Vec::new(),
            order: Vec::new(),
            columns: cols,
            keys: tbl.unique_keys,
        };
        tables.insert(
            tbl.name,
            merge_entry_preserving_floors(prev_entry, proposed),
        );
    }
    Ok(DbSection {
        engine: DbEngine::Sqlite,
        tables,
    })
}

fn preserve_sqlite_native_type(prev: Option<&ColLock>, detected: NativeType) -> NativeType {
    let Some(old) = prev else {
        return detected;
    };
    match (detected, old.native_type) {
        (NativeType::Text, NativeType::Numeric | NativeType::Date | NativeType::Timestamptz) => {
            old.native_type
        }
        (
            NativeType::Integer | NativeType::Bigint,
            NativeType::Bigint | NativeType::Integer | NativeType::Boolean | NativeType::DurationUs,
        ) => old.native_type,
        (NativeType::Double | NativeType::Real, NativeType::Double | NativeType::Real) => {
            old.native_type
        }
        _ => detected,
    }
}

fn sync_postgres_db(
    db_name: &str,
    uri_str: &str,
    prev_sec: Option<&DbSection>,
    policy: Option<&Policy>,
    pg_schemas: &[String],
    notices: &mut Vec<String>,
) -> Result<DbSection, String> {
    if let Some(prev) = prev_sec
        && prev.engine != DbEngine::Postgres
    {
        return Err(format!(
            "database '{db_name}' in existing lock is {:?}, cannot sync as postgres",
            prev.engine
        ));
    }
    let uri = parse_postgres_uri(uri_str)?;
    let effective_schemas: Vec<String> = if !pg_schemas.is_empty() {
        for s in pg_schemas {
            if !has_no_controls(s) || s.contains('.') {
                return Err(format!(
                    "invalid PostgreSQL schema name '{}'",
                    sanitize_display(s)
                ));
            }
        }
        pg_schemas.to_vec()
    } else if let Some(ref sp) = uri.search_path {
        let parsed: Vec<String> = sp
            .split(',')
            .map(|seg| seg.trim().to_owned())
            .filter(|seg| !seg.is_empty())
            .collect();
        if parsed.is_empty() {
            vec!["public".to_owned()]
        } else {
            parsed
        }
    } else {
        vec!["public".to_owned()]
    };
    let synced_schema_set: BTreeSet<&str> = effective_schemas.iter().map(String::as_str).collect();

    let mut client = PostgresClient::connect(&uri)?;
    client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY", &[])?;
    let raw_res = client.introspect_tables(&effective_schemas);
    let _ = client.execute("ROLLBACK", &[]);
    let raw_tables = raw_res?;

    let mut tables = BTreeMap::new();
    if let Some(prev) = prev_sec {
        for (prev_name, prev_entry) in &prev.tables {
            let prev_schema = split_pg_table_ref(prev_name).0.unwrap_or("public");
            if !synced_schema_set.contains(prev_schema)
                && table_permitted_by_policy(policy, db_name, prev_name)
            {
                tables.insert(prev_name.clone(), prev_entry.clone());
            }
        }
    }

    for tbl in raw_tables {
        if !table_permitted_by_policy(policy, db_name, &tbl.qualified_name) {
            continue;
        }
        validate_catalog_name("PostgreSQL table", &tbl.qualified_name)?;
        match split_pg_table_ref(&tbl.qualified_name) {
            (Some(s), _) if synced_schema_set.contains(s) && s != "public" => {}
            (None, n) if !n.contains('.') && synced_schema_set.contains("public") => {}
            _ => {
                return Err(format!(
                    "PostgreSQL table '{}' contains ambiguous '.' separator",
                    sanitize_display(&tbl.qualified_name)
                ));
            }
        }
        let prev_entry = prev_sec.and_then(|s| s.tables.get(&tbl.qualified_name));
        let mut live_supported = BTreeMap::new();
        let mut live_order = Vec::with_capacity(tbl.columns.len());
        for col in tbl.columns {
            if col.generated {
                notices.push(format!(
                    "notice: skipped generated PostgreSQL column '{}.{}'",
                    sanitize_display(&tbl.qualified_name),
                    sanitize_display(&col.name)
                ));
                continue;
            }
            let Some(detected_nt) = col.native_type else {
                notices.push(format!(
                    "notice: skipped unsupported PostgreSQL column '{}.{}' (type '{}', OID {})",
                    sanitize_display(&tbl.qualified_name),
                    sanitize_display(&col.name),
                    sanitize_display(&col.type_name),
                    col.type_oid
                ));
                continue;
            };
            validate_catalog_name("PostgreSQL column", &col.name)?;
            let nt = if col.type_oid == oid::INT8
                && prev_entry
                    .and_then(|e| e.col(&col.name))
                    .is_some_and(|c| c.native_type == NativeType::DurationUs)
            {
                NativeType::DurationUs
            } else {
                detected_nt
            };
            live_order.push(col.name.clone());
            live_supported.insert(
                col.name.clone(),
                ColLock {
                    name: col.name,
                    native_type: nt,
                    base: nt.base(),
                    nullable: col.nullable,
                    tags: Vec::new(),
                    trust_override: None,
                    person_id: false,
                    non_additive: false,
                },
            );
        }
        let cols = select_synced_columns(
            "PostgreSQL",
            &tbl.qualified_name,
            prev_entry,
            live_supported,
            live_order,
            notices,
        )?;
        let proposed = EntryLock {
            row: Vec::new(),
            order: Vec::new(),
            columns: cols,
            keys: tbl.unique_keys,
        };
        tables.insert(
            tbl.qualified_name,
            merge_entry_preserving_floors(prev_entry, proposed),
        );
    }
    Ok(DbSection {
        engine: DbEngine::Postgres,
        tables,
    })
}
