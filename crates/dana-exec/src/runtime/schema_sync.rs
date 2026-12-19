#![forbid(unsafe_code)]

use crate::db::postgres::codec::oid;
use crate::db::postgres::{PgIntrospectedTable, PostgresClient};
use crate::db::sqlite_ext::introspect_sqlite_tables;
use crate::db::{is_postgres_uri, parse_postgres_uri, redact_uri_credentials, split_pg_table_ref};
use crate::runtime::args::load_host_policy_and_lock;
use dana_core::host::lock::{
    ColLock, DbEngine, DbSection, EntryLock, NativeType, SchemaLock, parse_lock,
};
use dana_core::host::lock_fmt::{format_lock, merge_entry_preserving_floors};
use dana_core::host::policy::Policy;
use dana_core::host::{has_no_controls, is_ident, sanitize_display};
use dana_core::ir::{Target, Trust};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[derive(Clone, Default)]
pub struct SchemaSyncConfig {
    pub db_bindings: BTreeMap<String, String>,
    pub existing_lock: Option<SchemaLock>,
    pub policy: Option<Policy>,
    pub pg_schemas: Vec<String>,
    pub root: Option<PathBuf>,
    pub files: Vec<String>,
    pub dirs: Vec<String>,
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
            .field("root", &self.root)
            .field("files", &self.files)
            .field("dirs", &self.dirs)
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

#[derive(Default)]
struct ParsedSyncFlags {
    db_bindings: BTreeMap<String, String>,
    lock_path: Option<PathBuf>,
    policy_paths: Vec<PathBuf>,
    pg_schemas: Vec<String>,
    root: Option<PathBuf>,
    files: Vec<String>,
    dirs: Vec<String>,
}

const SCHEMA_SYNC_USAGE: &str = "usage: dana schema-sync [--db NAME=PATH_OR_URI...] [--root DIR (--file REL | --dir REL)...] [--lock PATH] [--policy PATH]... [--schema NAME]...";

fn next_flag_val<'a>(rest: &'a [String], i: &mut usize, desc: &str) -> Result<&'a str, String> {
    *i += 1;
    rest.get(*i)
        .map(String::as_str)
        .ok_or_else(|| format!("missing {desc}"))
}

fn parse_one_sync_flag(
    rest: &[String],
    i: &mut usize,
    flags: &mut ParsedSyncFlags,
) -> Result<(), String> {
    match rest[*i].as_str() {
        "--db" => {
            let val = next_flag_val(rest, i, "NAME=PATH_OR_URI after --db")?;
            let Some((name, spec)) = val.split_once('=') else {
                return Err("expected NAME=PATH_OR_URI after --db".into());
            };
            if !is_ident(name) || spec.is_empty() {
                return Err("invalid database name or binding after --db".into());
            }
            if flags
                .db_bindings
                .insert(name.to_owned(), spec.to_owned())
                .is_some()
            {
                return Err(format!("duplicate --db binding for '{name}'"));
            }
        }
        "--lock" => {
            let val = next_flag_val(rest, i, "path after --lock")?;
            if flags.lock_path.is_some() {
                return Err("duplicate --lock flag".into());
            }
            flags.lock_path = Some(PathBuf::from(val));
        }
        "--policy" => {
            let val = next_flag_val(rest, i, "path after --policy")?;
            flags.policy_paths.push(PathBuf::from(val));
        }
        "--schema" => {
            let val = next_flag_val(rest, i, "schema name after --schema")?;
            if !has_no_controls(val) || val.contains('.') {
                return Err("invalid PostgreSQL schema name after --schema".into());
            }
            if !flags.pg_schemas.iter().any(|s| s == val) {
                flags.pg_schemas.push(val.to_owned());
            }
        }
        "--root" => {
            let val = next_flag_val(rest, i, "directory path after --root")?;
            if flags.root.is_some() {
                return Err("duplicate --root flag".into());
            }
            flags.root = Some(PathBuf::from(val));
        }
        "--file" => {
            let val = next_flag_val(rest, i, "relative path after --file")?;
            if !flags.files.iter().any(|f| f == val) {
                flags.files.push(val.to_owned());
            }
        }
        "--dir" => {
            let val = next_flag_val(rest, i, "relative directory after --dir")?;
            if !flags.dirs.iter().any(|d| d == val) {
                flags.dirs.push(val.to_owned());
            }
        }
        arg => {
            let clean = dana_core::firewall::FirewallRules::<Vec<u8>>::default().scrub_error(arg);
            return Err(format!(
                "unexpected argument '{clean}' for dana schema-sync\n{SCHEMA_SYNC_USAGE}"
            ));
        }
    }
    Ok(())
}

pub fn parse_schema_sync_args(rest: &[String]) -> Result<SchemaSyncConfig, String> {
    let mut flags = ParsedSyncFlags::default();
    let mut i = 0;
    while i < rest.len() {
        parse_one_sync_flag(rest, &mut i, &mut flags)?;
        i += 1;
    }

    if flags.db_bindings.is_empty() && flags.files.is_empty() && flags.dirs.is_empty() {
        return Err(SCHEMA_SYNC_USAGE.into());
    }
    if (!flags.files.is_empty() || !flags.dirs.is_empty()) && flags.root.is_none() {
        return Err("dana schema-sync --file/--dir requires --root DIR".into());
    }
    if flags.root.is_some() && flags.files.is_empty() && flags.dirs.is_empty() {
        return Err("dana schema-sync --root requires at least one --file or --dir".into());
    }

    let (policy, existing_lock) = load_host_policy_and_lock(&flags.policy_paths, flags.lock_path)?;

    Ok(SchemaSyncConfig {
        db_bindings: flags.db_bindings,
        existing_lock,
        policy,
        pg_schemas: flags.pg_schemas,
        root: flags.root,
        files: flags.files,
        dirs: flags.dirs,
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

    if let Some(root) = &cfg.root {
        crate::runtime::schema_sync_files::sync_file_entries(
            root,
            &cfg.files,
            &cfg.dirs,
            cfg.existing_lock.as_ref(),
            cfg.policy.as_ref(),
            &mut result,
            &mut notices,
        )?;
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

pub(crate) fn validate_catalog_name(kind: &str, name: &str) -> Result<(), String> {
    if !has_no_controls(name) {
        return Err(format!(
            "unsupported control or forbidden character in {kind} name '{}'",
            sanitize_display(name)
        ));
    }
    Ok(())
}

pub(crate) fn validate_person_id_not_weakened(
    engine_label: &str,
    table_name: &str,
    prev_entry: Option<&EntryLock>,
    proposed: &EntryLock,
) -> Result<(), String> {
    let Some(prev) = prev_entry else {
        return Ok(());
    };
    for col in &proposed.columns {
        if let Some(old_col) = prev.col(&col.name)
            && old_col.person_id
            && col.nullable
        {
            return Err(format!(
                "{engine_label} column '{}.{}' is marked person_id in existing schema.lock but is now nullable in live database; refusing to silently drop person_id",
                sanitize_display(table_name),
                sanitize_display(&col.name)
            ));
        }
    }
    Ok(())
}

pub(crate) fn select_synced_columns(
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
            row_trust: Trust::Trusted,
            order: Vec::new(),
            order_trust: Trust::Trusted,
            columns: cols,
            keys: tbl.unique_keys,
        };
        validate_person_id_not_weakened("SQLite", &tbl.name, prev_entry, &proposed)?;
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
    merge_postgres_tables(
        db_name,
        raw_tables,
        prev_sec,
        policy,
        &synced_schema_set,
        notices,
    )
}

fn resolve_pg_prev_and_target<'a>(
    db_name: &str,
    qualified_name: &str,
    prev_sec: Option<&'a DbSection>,
    policy: Option<&Policy>,
) -> Result<Option<(String, Option<&'a EntryLock>)>, String> {
    if qualified_name.contains('.') {
        if !table_permitted_by_policy(policy, db_name, qualified_name) {
            return Ok(None);
        }
        let prev_entry = prev_sec.and_then(|s| s.tables.get(qualified_name));
        return Ok(Some((qualified_name.to_owned(), prev_entry)));
    }
    let public_alias = format!("public.{qualified_name}");
    let bare_allowed = table_permitted_by_policy(policy, db_name, qualified_name);
    let alias_allowed = table_permitted_by_policy(policy, db_name, &public_alias);
    if !bare_allowed && !alias_allowed {
        return Ok(None);
    }
    let bare = prev_sec.and_then(|s| s.tables.get_key_value(qualified_name));
    let prefixed = prev_sec.and_then(|s| s.tables.get_key_value(&public_alias));
    let (prev_key, prev_entry) = match (bare, prefixed) {
        (Some(_), Some(_)) => {
            return Err(format!(
                "existing schema.lock for '{db_name}' contains both '{}' and '{}'",
                sanitize_display(qualified_name),
                sanitize_display(&public_alias)
            ));
        }
        (Some((k, e)), None) | (None, Some((k, e))) => (Some(k.as_str()), Some(e)),
        (None, None) => (None, None),
    };
    let out_name = if let Some(pk) = prev_key
        && table_permitted_by_policy(policy, db_name, pk)
    {
        pk.to_owned()
    } else if bare_allowed {
        qualified_name.to_owned()
    } else {
        public_alias
    };
    Ok(Some((out_name, prev_entry)))
}

fn collect_postgres_live_columns(
    out_name: &str,
    columns: Vec<crate::db::postgres::PgIntrospectedColumn>,
    prev_entry: Option<&EntryLock>,
    notices: &mut Vec<String>,
) -> Result<(BTreeMap<String, ColLock>, Vec<String>), String> {
    let mut live_supported = BTreeMap::new();
    let mut live_order = Vec::with_capacity(columns.len());
    for col in columns {
        if col.generated {
            notices.push(format!(
                "notice: skipped generated PostgreSQL column '{}.{}'",
                sanitize_display(out_name),
                sanitize_display(&col.name)
            ));
            continue;
        }
        let Some(detected_nt) = col.native_type else {
            notices.push(format!(
                "notice: skipped unsupported PostgreSQL column '{}.{}' (type '{}', OID {})",
                sanitize_display(out_name),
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
    Ok((live_supported, live_order))
}

fn merge_postgres_tables(
    db_name: &str,
    raw_tables: Vec<PgIntrospectedTable>,
    prev_sec: Option<&DbSection>,
    policy: Option<&Policy>,
    synced_schema_set: &BTreeSet<&str>,
    notices: &mut Vec<String>,
) -> Result<DbSection, String> {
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
        let Some((out_name, prev_entry)) =
            resolve_pg_prev_and_target(db_name, &tbl.qualified_name, prev_sec, policy)?
        else {
            continue;
        };
        let (live_supported, live_order) =
            collect_postgres_live_columns(&out_name, tbl.columns, prev_entry, notices)?;
        let cols = select_synced_columns(
            "PostgreSQL",
            &out_name,
            prev_entry,
            live_supported,
            live_order,
            notices,
        )?;
        let proposed = EntryLock {
            row: Vec::new(),
            row_trust: Trust::Trusted,
            order: Vec::new(),
            order_trust: Trust::Trusted,
            columns: cols,
            keys: tbl.unique_keys,
        };
        validate_person_id_not_weakened("PostgreSQL", &out_name, prev_entry, &proposed)?;
        tables.insert(
            out_name,
            merge_entry_preserving_floors(prev_entry, proposed),
        );
    }
    Ok(DbSection {
        engine: DbEngine::Postgres,
        tables,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::postgres::PgIntrospectedColumn;

    fn sample_pg_users(id_nt: NativeType, id_oid: u32, id_nullable: bool) -> PgIntrospectedTable {
        PgIntrospectedTable {
            qualified_name: "users".to_owned(),
            columns: vec![
                PgIntrospectedColumn {
                    name: "user_id".to_owned(),
                    type_name: "uuid".to_owned(),
                    type_oid: id_oid,
                    native_type: Some(id_nt),
                    nullable: id_nullable,
                    generated: false,
                },
                PgIntrospectedColumn {
                    name: "email".to_owned(),
                    type_name: "text".to_owned(),
                    type_oid: oid::TEXT,
                    native_type: Some(NativeType::Text),
                    nullable: false,
                    generated: false,
                },
                PgIntrospectedColumn {
                    name: "extra_unprojected".to_owned(),
                    type_name: "text".to_owned(),
                    type_oid: oid::TEXT,
                    native_type: Some(NativeType::Text),
                    nullable: true,
                    generated: false,
                },
            ],
            unique_keys: if id_nullable {
                vec![]
            } else {
                vec![vec!["user_id".to_owned()]]
            },
        }
    }

    #[test]
    fn pg_schema_sync_preserves_public_alias_floors_partial_subset_and_person_id_migration()
    -> Result<(), Box<dyn std::error::Error>> {
        let prev_lock = parse_lock(
            br#"database App postgres
table "public.users" {
  row [pii]
  order [pii]
  user_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  key(.user_id)
}
"#,
        )?;
        let prev_sec = prev_lock.databases.get("App");
        let synced = BTreeSet::from(["public"]);
        let mut notices = Vec::new();
        let merged = merge_postgres_tables(
            "App",
            vec![sample_pg_users(NativeType::Uuid, oid::UUID, false)],
            prev_sec,
            None,
            &synced,
            &mut notices,
        )?;
        let entry = merged
            .tables
            .get("public.users")
            .ok_or("expected public.users entry preserved")?;
        assert_eq!(entry.row, vec!["pii"]);
        assert_eq!(entry.order, vec!["pii"]);
        assert_eq!(
            entry.columns.len(),
            2,
            "partial column subset must be preserved"
        );
        let uid = entry.col("user_id").ok_or("missing user_id")?;
        assert_eq!(uid.native_type, NativeType::Uuid);
        assert!(
            uid.person_id,
            "person_id must survive bigint -> uuid migration"
        );
        assert_eq!(uid.tags, vec!["pii"]);

        let nullable_err = merge_postgres_tables(
            "App",
            vec![sample_pg_users(NativeType::Uuid, oid::UUID, true)],
            prev_sec,
            None,
            &synced,
            &mut notices,
        )
        .err()
        .ok_or("nullable person_id must fail schema-sync explicitly")?;
        assert!(nullable_err.contains("person_id"), "{nullable_err}");

        let dup_lock = parse_lock(
            br#"database App postgres
table "public.users" {
  row [pii]
  order []
  user_id: bigint [person_id]
}
table "users" {
  row []
  order []
  user_id: bigint []
}
"#,
        )?;
        let dup_err = merge_postgres_tables(
            "App",
            vec![sample_pg_users(NativeType::Bigint, oid::INT8, false)],
            dup_lock.databases.get("App"),
            None,
            &synced,
            &mut notices,
        )
        .err()
        .ok_or("simultaneous users and public.users in lock must fail")?;
        assert!(dup_err.contains("public.users"), "{dup_err}");
        Ok(())
    }
}
