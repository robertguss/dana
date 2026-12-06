#![forbid(unsafe_code)]

use crate::db::postgres::PostgresClient;
use crate::db::postgres::codec::oid;
use crate::db::sqlite_ext::introspect_sqlite_tables;
use crate::db::{is_postgres_uri, parse_postgres_uri};
use crate::host::is_ident;
use crate::host::lock::{
    ColLock, DbEngine, DbSection, EntryLock, NativeType, SchemaLock, parse_lock,
};
use crate::host::lock_fmt::{format_lock, merge_entry_preserving_floors};
use crate::host::policy::{Policy, intersect_policies, parse_policy};
use crate::ir::Target;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct SchemaSyncConfig {
    pub db_bindings: BTreeMap<String, String>,
    pub existing_lock: Option<SchemaLock>,
    pub policy: Option<Policy>,
    pub pg_schemas: Vec<String>,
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
                if val.is_empty() || val.chars().any(char::is_control) {
                    return Err("invalid PostgreSQL schema name after --schema".into());
                }
                pg_schemas.push(val.clone());
            }
            arg => {
                return Err(format!(
                    "unexpected argument '{arg}' for dana schema-sync\nusage: dana schema-sync --db NAME=PATH_OR_URI... [--lock PATH] [--policy PATH]... [--schema NAME]..."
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

    let existing_lock = if let Some(lp) = lock_path {
        let bytes =
            fs::read(&lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
        Some(parse_lock(&bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?)
    } else {
        None
    };

    let policy = if !policy_paths.is_empty() {
        let mut parsed = Vec::with_capacity(policy_paths.len());
        for p in policy_paths {
            let bytes =
                fs::read(&p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
            parsed.push(
                parse_policy(&bytes)
                    .map_err(|e| format!("policy error in {}: {e}", p.display()))?,
            );
        }
        Some(intersect_policies(&parsed))
    } else {
        None
    };

    Ok(SchemaSyncConfig {
        db_bindings,
        existing_lock,
        policy,
        pg_schemas,
    })
}

pub fn run_schema_sync(cfg: &SchemaSyncConfig) -> Result<String, String> {
    let mut result = cfg.existing_lock.clone().unwrap_or_default();

    for (db_name, spec) in &cfg.db_bindings {
        if !is_ident(db_name) {
            return Err(format!("invalid database identifier '{db_name}'"));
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
            )?
        } else {
            sync_sqlite_db(db_name, Path::new(spec), prev_sec, cfg.policy.as_ref())?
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
    Ok(formatted)
}

fn table_permitted_by_policy(policy: Option<&Policy>, db_name: &str, table: &str) -> bool {
    let Some(pol) = policy else {
        return true;
    };
    let target = Target::Db(db_name.to_owned(), table.to_owned());
    pol.read.contains_key(&target) || pol.write.contains_key(&target)
}

fn sync_sqlite_db(
    db_name: &str,
    db_path: &Path,
    prev_sec: Option<&DbSection>,
    policy: Option<&Policy>,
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
        let prev_entry = prev_sec.and_then(|s| s.tables.get(&tbl.name));
        let mut cols = Vec::with_capacity(tbl.columns.len());
        for col in tbl.columns {
            if col.hidden != 0 {
                return Err(format!(
                    "SQLite hidden/generated column '{}.{}' is unsupported",
                    tbl.name, col.name
                ));
            }
            let Some(detected_nt) = col.native_type else {
                return Err(format!(
                    "ambiguous or unsupported SQLite column type '{}' on '{}.{}'",
                    col.declared_type, tbl.name, col.name
                ));
            };
            let nt =
                preserve_sqlite_native_type(prev_entry.and_then(|e| e.col(&col.name)), detected_nt);
            cols.push(ColLock {
                name: col.name,
                native_type: nt,
                base: nt.base(),
                nullable: col.nullable,
                tags: Vec::new(),
                trust_override: None,
                person_id: false,
                non_additive: false,
            });
        }
        if cols.is_empty() {
            return Err(format!("SQLite table '{}' has zero columns", tbl.name));
        }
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
        _ => detected,
    }
}

fn sync_postgres_db(
    db_name: &str,
    uri_str: &str,
    prev_sec: Option<&DbSection>,
    policy: Option<&Policy>,
    pg_schemas: &[String],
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
    let mut client = PostgresClient::connect(&uri)?;
    client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY", &[])?;
    let raw_res = client.introspect_tables(pg_schemas);
    let _ = client.execute("ROLLBACK", &[]);
    let raw_tables = raw_res?;

    let mut tables = BTreeMap::new();
    for tbl in raw_tables {
        if !table_permitted_by_policy(policy, db_name, &tbl.qualified_name) {
            continue;
        }
        let prev_entry = prev_sec.and_then(|s| s.tables.get(&tbl.qualified_name));
        let mut cols = Vec::with_capacity(tbl.columns.len());
        for col in tbl.columns {
            if col.generated {
                return Err(format!(
                    "PostgreSQL generated column '{}.{}' is unsupported",
                    tbl.qualified_name, col.name
                ));
            }
            let Some(detected_nt) = col.native_type else {
                return Err(format!(
                    "ambiguous or unsupported PostgreSQL column type '{}' (OID {}) on '{}.{}'",
                    col.type_name, col.type_oid, tbl.qualified_name, col.name
                ));
            };
            let nt = if col.type_oid == oid::INT8
                && prev_entry
                    .and_then(|e| e.col(&col.name))
                    .is_some_and(|c| c.native_type == NativeType::DurationUs)
            {
                NativeType::DurationUs
            } else {
                detected_nt
            };
            cols.push(ColLock {
                name: col.name,
                native_type: nt,
                base: nt.base(),
                nullable: col.nullable,
                tags: Vec::new(),
                trust_override: None,
                person_id: false,
                non_additive: false,
            });
        }
        if cols.is_empty() {
            return Err(format!(
                "PostgreSQL table '{}' has zero columns",
                tbl.qualified_name
            ));
        }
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
