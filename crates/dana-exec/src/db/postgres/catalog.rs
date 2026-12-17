#![forbid(unsafe_code)]

use crate::db::postgres::PostgresClient;
use crate::db::postgres::codec::{native_type_from_pg_oid, oid, oid_matches_native_type};
use crate::db::{SqlParam, split_pg_table_ref};
use dana_core::host::lock::{EntryLock, NativeType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PgClusterId {
    SystemIdentifier(String),
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PgTableIdentity {
    pub cluster: PgClusterId,
    pub db_oid: i64,
    pub rel_oid: i64,
    pub covered_oids: BTreeSet<i64>,
    pub has_inherited_children: bool,
    pub interval_cols: BTreeSet<String>,
    pub validated_checks: BTreeSet<String>,
}

#[derive(Debug)]
struct PgLiveCol {
    attnum: i16,
    name: String,
    type_oid: u32,
    type_modifier: i32,
    notnull: bool,
    generated: String,
    has_default: bool,
    identity: String,
}

enum PgLockMode<'a> {
    Read,
    Upsert { write_cols: &'a [String] },
}

#[derive(Clone, Debug)]
pub struct PgIntrospectedColumn {
    pub name: String,
    pub type_oid: u32,
    pub type_name: String,
    pub native_type: Option<NativeType>,
    pub nullable: bool,
    pub generated: bool,
}

#[derive(Clone, Debug)]
pub struct PgIntrospectedTable {
    pub qualified_name: String,
    pub columns: Vec<PgIntrospectedColumn>,
    pub unique_keys: Vec<Vec<String>>,
}

impl PostgresClient {
    pub fn verify_table_lock(&mut self, table: &str, lock: &EntryLock) -> Result<(), String> {
        self.verify_table_lock_inner(table, lock, PgLockMode::Read)
            .map(|_| ())
    }

    pub fn verify_table_lock_with_identity(
        &mut self,
        table: &str,
        lock: &EntryLock,
    ) -> Result<PgTableIdentity, String> {
        self.verify_table_lock_inner(table, lock, PgLockMode::Read)
    }

    pub fn verify_table_lock_for_upsert(
        &mut self,
        table: &str,
        lock: &EntryLock,
        write_cols: &[String],
    ) -> Result<(), String> {
        self.verify_table_lock_inner(table, lock, PgLockMode::Upsert { write_cols })
            .map(|_| ())
    }

    fn verify_table_lock_inner(
        &mut self,
        table: &str,
        lock: &EntryLock,
        mode: PgLockMode<'_>,
    ) -> Result<PgTableIdentity, String> {
        let (mut identity, relkind) = self.resolve_table_identity_and_kind(table)?;
        let table_oid = identity.rel_oid;
        if matches!(mode, PgLockMode::Upsert { .. }) && !matches!(relkind.as_str(), "r" | "p") {
            return Err(format!(
                "PostgreSQL db_upsert target '{table}' is a view or materialized view (read-only)"
            ));
        }
        let mut live_cols: Vec<PgLiveCol> = Vec::new();
        let attr_sql = "SELECT a.attnum, a.attname, a.atttypid::bigint, a.attnotnull, a.attgenerated::text, a.atttypmod, a.atthasdef, a.attidentity::text \
                        FROM pg_catalog.pg_attribute a \
                        WHERE a.attrelid = $1::oid AND a.attnum > 0 AND NOT a.attisdropped \
                        ORDER BY a.attnum";
        self.query_rows_text(attr_sql, &[SqlParam::Int(table_oid)], |_, cells| {
            if cells.len() != 8 {
                return Err("PostgreSQL pg_attribute returned unexpected columns".into());
            }
            let attnum = decode_utf8(cells[0])?
                .parse::<i16>()
                .map_err(|_| "invalid attnum".to_owned())?;
            let name = decode_utf8(cells[1])?;
            let type_oid = decode_utf8(cells[2])?
                .parse::<u32>()
                .map_err(|_| "invalid atttypid".to_owned())?;
            let notnull = matches!(decode_utf8(cells[3])?.as_str(), "t" | "true");
            let generated = decode_utf8(cells[4])?;
            let type_modifier = decode_type_modifier(cells[5])?;
            let has_default = matches!(decode_utf8(cells[6])?.as_str(), "t" | "true");
            let identity = decode_utf8(cells[7])?;
            live_cols.push(PgLiveCol {
                attnum,
                name,
                type_oid,
                type_modifier,
                notnull,
                generated,
                has_default,
                identity,
            });
            Ok(())
        })?;

        let mut attnum_to_name: BTreeMap<i16, String> = BTreeMap::new();
        let mut live_by_name: BTreeMap<&str, &PgLiveCol> = BTreeMap::new();
        for c in &live_cols {
            attnum_to_name.insert(c.attnum, c.name.clone());
            live_by_name.insert(c.name.as_str(), c);
        }

        for lk in &lock.columns {
            let Some(live) = live_by_name.get(lk.name.as_str()).copied() else {
                return Err(format!(
                    "PostgreSQL schema drift on '{table}': locked column '{}' is missing",
                    lk.name
                ));
            };
            if live.type_oid == oid::INTERVAL {
                identity.interval_cols.insert(lk.name.clone());
            }
            if !live.generated.is_empty() {
                return Err(format!(
                    "PostgreSQL schema drift: generated column '{}' in '{table}' is unsupported",
                    lk.name
                ));
            }
            if !oid_matches_native_type(live.type_oid, lk.native_type) {
                return Err(format!(
                    "PostgreSQL schema drift on '{table}.{}': OID {} is not lossless for locked {:?}",
                    lk.name, live.type_oid, lk.native_type
                ));
            }
            if matches!(
                live.type_oid,
                oid::NUMERIC
                    | oid::TIMESTAMPTZ
                    | oid::TIMESTAMP
                    | oid::VARCHAR
                    | oid::BPCHAR
                    | oid::TEXT
            ) && native_catalog_type(live.type_oid, live.type_modifier)? != Some(lk.native_type)
            {
                return Err(format!(
                    "PostgreSQL schema drift on '{table}.{}': type precision differs from schema.lock",
                    lk.name
                ));
            }
            let expected_notnull = !lk.nullable;
            if live.notnull != expected_notnull {
                return Err(format!(
                    "PostgreSQL schema drift on '{table}.{}': expected NOT NULL={expected_notnull}, found {}",
                    lk.name, live.notnull
                ));
            }
        }

        if let PgLockMode::Upsert { write_cols } = mode {
            let written: BTreeSet<&str> = write_cols.iter().map(String::as_str).collect();
            for live in &live_cols {
                if live.generated.is_empty()
                    && !written.contains(live.name.as_str())
                    && live.notnull
                    && !live.has_default
                    && live.identity.is_empty()
                {
                    return Err(format!(
                        "PostgreSQL db_upsert target '{table}' has unprojected non-nullable column '{}' without default",
                        live.name
                    ));
                }
            }
        }

        let is_upsert = matches!(mode, PgLockMode::Upsert { .. });
        if !lock.keys.is_empty() || is_upsert {
            let locked_sets: Vec<BTreeSet<String>> = lock
                .keys
                .iter()
                .map(|k| k.iter().cloned().collect())
                .collect();
            let mut rel_attnames: BTreeMap<(i64, i16), String> = attnum_to_name
                .iter()
                .map(|(&num, name)| ((table_oid, num), name.clone()))
                .collect();
            if is_upsert {
                let desc_att_sql = "WITH RECURSIVE tree(oid) AS ( \
                                        SELECT $1::oid \
                                        UNION \
                                        SELECT i.inhrelid \
                                        FROM pg_catalog.pg_inherits i \
                                        JOIN tree t ON i.inhparent = t.oid \
                                    ) \
                                    SELECT a.attrelid::bigint, a.attnum, a.attname \
                                    FROM pg_catalog.pg_attribute a \
                                    JOIN tree t ON t.oid = a.attrelid \
                                    WHERE a.attnum > 0 AND NOT a.attisdropped";
                self.query_rows_text(desc_att_sql, &[SqlParam::Int(table_oid)], |_, cells| {
                    if cells.len() >= 3 {
                        let rel = decode_utf8(cells[0])?
                            .parse::<i64>()
                            .map_err(|_| "invalid partition rel oid".to_owned())?;
                        let num = decode_utf8(cells[1])?
                            .parse::<i16>()
                            .map_err(|_| "invalid partition attnum".to_owned())?;
                        let name = decode_utf8(cells[2])?;
                        rel_attnames.insert((rel, num), name);
                    }
                    Ok(())
                })?;
            }
            let mut unique_sets: Vec<BTreeSet<String>> = Vec::new();
            let idx_sql = if is_upsert {
                "WITH RECURSIVE tree(oid) AS ( \
                     SELECT $1::oid \
                     UNION \
                     SELECT i.inhrelid \
                     FROM pg_catalog.pg_inherits i \
                     JOIN tree t ON i.inhparent = t.oid \
                 ) \
                 SELECT i.indrelid::bigint, i.indkey::text, i.indnkeyatts, \
                        i.indisvalid, i.indimmediate, \
                        (i.indpred IS NOT NULL), (i.indexprs IS NOT NULL) \
                 FROM pg_catalog.pg_index i \
                 JOIN tree t ON t.oid = i.indrelid \
                 WHERE i.indisunique AND i.indisready"
            } else {
                "SELECT i.indrelid::bigint, i.indkey::text, i.indnkeyatts, \
                        i.indisvalid, i.indimmediate, \
                        (i.indpred IS NOT NULL), (i.indexprs IS NOT NULL) \
                 FROM pg_catalog.pg_index i \
                 WHERE i.indrelid = $1::oid \
                   AND i.indisunique AND i.indisvalid AND i.indisready"
            };
            self.query_rows_text(idx_sql, &[SqlParam::Int(table_oid)], |_, cells| {
                if cells.len() >= 7
                    && let Some(raw) = cells[1]
                    && let Some(raw_nkey) = cells[2]
                {
                    let indrelid = decode_utf8(cells[0])?
                        .parse::<i64>()
                        .map_err(|_| "invalid pg_index.indrelid".to_owned())?;
                    let s = std::str::from_utf8(raw)
                        .map_err(|_| "invalid UTF-8 in pg_index.indkey".to_owned())?;
                    let nkey = std::str::from_utf8(raw_nkey)
                        .map_err(|_| "invalid UTF-8 in pg_index.indnkeyatts".to_owned())?
                        .parse::<usize>()
                        .map_err(|_| "invalid pg_index.indnkeyatts".to_owned())?;
                    let is_valid = matches!(decode_utf8(cells[3])?.as_str(), "t" | "true");
                    let immediate = matches!(decode_utf8(cells[4])?.as_str(), "t" | "true");
                    let has_pred = matches!(decode_utf8(cells[5])?.as_str(), "t" | "true");
                    let has_expr = matches!(decode_utf8(cells[6])?.as_str(), "t" | "true");
                    let mut cols = BTreeSet::new();
                    let mut valid_cols = nkey > 0;
                    let mut seen_toks = 0usize;
                    for tok in s.split_whitespace().take(nkey) {
                        seen_toks += 1;
                        let Ok(num) = tok.parse::<i16>() else {
                            valid_cols = false;
                            break;
                        };
                        if num <= 0 {
                            valid_cols = false;
                            break;
                        }
                        if let Some(cname) = rel_attnames.get(&(indrelid, num)) {
                            cols.insert(cname.clone());
                        } else {
                            valid_cols = false;
                            break;
                        }
                    }
                    let modelable = is_valid
                        && immediate
                        && !has_pred
                        && !has_expr
                        && valid_cols
                        && seen_toks == nkey
                        && cols.len() == nkey;
                    if modelable {
                        if is_upsert && !locked_sets.contains(&cols) {
                            let names = cols.iter().cloned().collect::<Vec<_>>().join(", ");
                            return Err(format!(
                                "PostgreSQL db_upsert target '{table}' has unique constraint ({names}) absent from schema.lock"
                            ));
                        }
                        if indrelid == table_oid {
                            unique_sets.push(cols);
                        }
                    } else if is_upsert {
                        return Err(format!(
                            "PostgreSQL db_upsert target '{table}' has an unmodelled or invalid unique index absent from schema.lock"
                        ));
                    }
                }
                Ok(())
            })?;

            for locked_key in &lock.keys {
                let wanted: BTreeSet<String> = locked_key.iter().cloned().collect();
                if !unique_sets.contains(&wanted) {
                    return Err(format!(
                        "PostgreSQL schema drift on '{table}': locked unique key ({}) is not enforced by PRIMARY KEY or non-partial non-deferrable UNIQUE index",
                        locked_key.join(", ")
                    ));
                }
            }
        }
        if matches!(mode, PgLockMode::Read) && matches!(relkind.as_str(), "r" | "p") {
            let chk_sql = "SELECT pg_catalog.pg_get_constraintdef(c.oid) \
                           FROM pg_catalog.pg_constraint c \
                           WHERE c.conrelid = $1::oid AND c.contype = 'c' AND c.convalidated AND NOT c.connoinherit";
            self.query_rows_text(chk_sql, &[SqlParam::Int(table_oid)], |_, cells| {
                if let Some(Some(raw)) = cells.first()
                    && let Ok(def) = std::str::from_utf8(raw)
                {
                    identity.validated_checks.insert(def.to_owned());
                }
                Ok(())
            })?;
        }
        Ok(identity)
    }

    pub fn introspect_tables(
        &mut self,
        schemas: &[String],
    ) -> Result<Vec<PgIntrospectedTable>, String> {
        let target_schemas: Vec<String> = if schemas.is_empty() {
            vec!["public".to_owned()]
        } else {
            schemas.to_vec()
        };
        let placeholders: Vec<String> = (1..=target_schemas.len())
            .map(|i| format!("${i}"))
            .collect();
        let params: Vec<SqlParam> = target_schemas.into_iter().map(SqlParam::Text).collect();
        let tbl_sql = format!(
            "SELECT c.oid::bigint, n.nspname, c.relname \
             FROM pg_catalog.pg_class c \
             JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace \
             WHERE c.relkind IN ('r', 'p', 'v', 'm') AND n.nspname IN ({}) \
             ORDER BY n.nspname, c.relname",
            placeholders.join(", ")
        );
        let mut found: Vec<(i64, String, String)> = Vec::new();
        self.query_rows_text(&tbl_sql, &params, |_, cells| {
            if cells.len() < 3 {
                return Err("unexpected pg_class catalog result".into());
            }
            let oid = decode_utf8(cells[0])?
                .parse::<i64>()
                .map_err(|_| "invalid table oid".to_owned())?;
            let schema = decode_utf8(cells[1])?;
            let name = decode_utf8(cells[2])?;
            found.push((oid, schema, name));
            Ok(())
        })?;

        let mut tables = Vec::with_capacity(found.len());
        for (oid, schema, name) in found {
            let qualified_name = if schema == "public" {
                name
            } else {
                format!("{schema}.{name}")
            };
            let mut columns = Vec::new();
            let mut attnum_map: BTreeMap<i16, (String, bool)> = BTreeMap::new();
            let col_sql = "SELECT a.attnum, a.attname, a.atttypid::bigint, t.typname, a.attnotnull, a.attgenerated::text, a.atttypmod \
                           FROM pg_catalog.pg_attribute a \
                           JOIN pg_catalog.pg_type t ON t.oid = a.atttypid \
                           WHERE a.attrelid = $1::oid AND a.attnum > 0 AND NOT a.attisdropped \
                           ORDER BY a.attnum";
            self.query_rows_text(col_sql, &[SqlParam::Int(oid)], |_, cells| {
                if cells.len() != 7 {
                    return Err("unexpected pg_attribute result".into());
                }
                let attnum = decode_utf8(cells[0])?
                    .parse::<i16>()
                    .map_err(|_| "invalid attnum".to_owned())?;
                let col_name = decode_utf8(cells[1])?;
                let type_oid = decode_utf8(cells[2])?
                    .parse::<u32>()
                    .map_err(|_| "invalid atttypid".to_owned())?;
                let type_name = decode_utf8(cells[3])?;
                let notnull = matches!(decode_utf8(cells[4])?.as_str(), "t" | "true");
                let generated = !decode_utf8(cells[5])?.is_empty();
                let type_modifier = decode_type_modifier(cells[6])?;
                attnum_map.insert(attnum, (col_name.clone(), !notnull));
                columns.push(PgIntrospectedColumn {
                    name: col_name,
                    type_oid,
                    type_name,
                    native_type: native_catalog_type(type_oid, type_modifier)?,
                    nullable: !notnull,
                    generated,
                });
                Ok(())
            })?;

            let mut unique_keys: Vec<Vec<String>> = Vec::new();
            let idx_sql = "SELECT i.indkey::text, i.indnkeyatts \
                           FROM pg_catalog.pg_index i \
                           WHERE i.indrelid = $1::oid \
                             AND i.indisunique \
                             AND i.indisvalid \
                             AND i.indisready \
                             AND i.indimmediate \
                             AND i.indpred IS NULL \
                             AND i.indexprs IS NULL";
            self.query_rows_text(idx_sql, &[SqlParam::Int(oid)], |_, cells| {
                if cells.len() >= 2
                    && let Some(raw) = cells[0]
                    && let Some(raw_nkey) = cells[1]
                {
                    let s = std::str::from_utf8(raw)
                        .map_err(|_| "invalid UTF-8 in indkey".to_owned())?;
                    let nkey = std::str::from_utf8(raw_nkey)
                        .map_err(|_| "invalid UTF-8 in indnkeyatts".to_owned())?
                        .parse::<usize>()
                        .map_err(|_| "invalid indnkeyatts".to_owned())?;
                    let mut key = Vec::new();
                    let mut valid = nkey > 0;
                    let mut seen_toks = 0usize;
                    for tok in s.split_whitespace().take(nkey) {
                        seen_toks += 1;
                        let Ok(num) = tok.parse::<i16>() else {
                            valid = false;
                            break;
                        };
                        if let Some((cname, nullable)) = attnum_map.get(&num) {
                            if *nullable {
                                valid = false;
                                break;
                            }
                            key.push(cname.clone());
                        } else {
                            valid = false;
                            break;
                        }
                    }
                    if valid && seen_toks == nkey && !key.is_empty() {
                        key.sort_by_key(|a| dana_core::ir::quote(a));
                        key.dedup();
                        if key.len() == nkey && !unique_keys.contains(&key) {
                            unique_keys.push(key);
                        }
                    }
                }
                Ok(())
            })?;
            tables.push(PgIntrospectedTable {
                qualified_name,
                columns,
                unique_keys,
            });
        }
        Ok(tables)
    }

    fn resolve_table_identity_and_kind(
        &mut self,
        table: &str,
    ) -> Result<(PgTableIdentity, String), String> {
        let cluster = self.cluster_id().clone();
        let mut found: Vec<(i64, i64, String)> = Vec::new();
        match split_pg_table_ref(table) {
            (Some(schema), name) => {
                let sql = "SELECT d.oid::bigint, c.oid::bigint, c.relkind::text \
                           FROM pg_catalog.pg_class c \
                           JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace \
                           JOIN pg_catalog.pg_database d ON d.datname = pg_catalog.current_database() \
                           WHERE n.nspname = $1 AND c.relname = $2 AND c.relkind IN ('r', 'p', 'v', 'm')";
                self.query_rows_text(
                    sql,
                    &[
                        SqlParam::Text(schema.to_owned()),
                        SqlParam::Text(name.to_owned()),
                    ],
                    |_, cells| {
                        if cells.len() >= 3 {
                            let db_oid = decode_utf8(cells[0])?
                                .parse::<i64>()
                                .map_err(|_| "invalid database oid integer".to_owned())?;
                            let rel_oid = decode_utf8(cells[1])?
                                .parse::<i64>()
                                .map_err(|_| "invalid oid integer".to_owned())?;
                            let relkind = decode_utf8(cells[2])?;
                            found.push((db_oid, rel_oid, relkind));
                        }
                        Ok(())
                    },
                )?;
            }
            (None, name) => {
                let sql = "SELECT d.oid::bigint, c.oid::bigint, c.relkind::text \
                           FROM pg_catalog.pg_class c \
                           JOIN pg_catalog.pg_database d ON d.datname = pg_catalog.current_database() \
                           WHERE pg_catalog.pg_table_is_visible(c.oid) \
                             AND c.relname = $1 AND c.relkind IN ('r', 'p', 'v', 'm')";
                self.query_rows_text(sql, &[SqlParam::Text(name.to_owned())], |_, cells| {
                    if cells.len() >= 3 {
                        let db_oid = decode_utf8(cells[0])?
                            .parse::<i64>()
                            .map_err(|_| "invalid database oid integer".to_owned())?;
                        let rel_oid = decode_utf8(cells[1])?
                            .parse::<i64>()
                            .map_err(|_| "invalid oid integer".to_owned())?;
                        let relkind = decode_utf8(cells[2])?;
                        found.push((db_oid, rel_oid, relkind));
                    }
                    Ok(())
                })?;
            }
        }
        let (db_oid, rel_oid, relkind) = match found.len() {
            0 => {
                return Err(format!(
                    "PostgreSQL schema drift: table '{table}' does not exist"
                ));
            }
            1 => found.remove(0),
            _ => {
                return Err(format!(
                    "PostgreSQL schema drift: ambiguous table '{table}' in search_path"
                ));
            }
        };
        let mut covered_oids = BTreeSet::new();
        covered_oids.insert(rel_oid);
        let cov_sql = "WITH RECURSIVE edges(src, dst) AS ( \
                           SELECT i.inhparent, i.inhrelid \
                           FROM pg_catalog.pg_inherits i \
                           UNION ALL \
                           SELECT r.ev_class, d.refobjid \
                           FROM pg_catalog.pg_rewrite r \
                           JOIN pg_catalog.pg_depend d \
                             ON d.classid = 'pg_catalog.pg_rewrite'::regclass \
                            AND d.objid = r.oid \
                            AND d.refclassid = 'pg_catalog.pg_class'::regclass \
                            AND d.deptype = 'n' \
                            AND d.refobjid <> r.ev_class \
                           JOIN pg_catalog.pg_class rc \
                             ON rc.oid = d.refobjid \
                            AND rc.relkind IN ('r', 'p', 'v', 'm', 'f') \
                           WHERE r.ev_type = '1' \
                       ), \
                       tree(oid) AS ( \
                           SELECT $1::oid \
                           UNION \
                           SELECT e.dst \
                           FROM edges e \
                           JOIN tree t ON e.src = t.oid \
                       ) \
                       SELECT oid::bigint FROM tree";
        self.query_rows_text(cov_sql, &[SqlParam::Int(rel_oid)], |_, cells| {
            if let Some(cell) = cells.first() {
                let oid = decode_utf8(*cell)?
                    .parse::<i64>()
                    .map_err(|_| "invalid covered relation oid".to_owned())?;
                covered_oids.insert(oid);
            }
            Ok(())
        })?;
        let has_inherited_children = relkind == "r" && covered_oids.len() > 1;
        Ok((
            PgTableIdentity {
                cluster,
                db_oid,
                rel_oid,
                covered_oids,
                has_inherited_children,
                interval_cols: BTreeSet::new(),
                validated_checks: BTreeSet::new(),
            },
            relkind,
        ))
    }
}

fn decode_utf8(cell: Option<&[u8]>) -> Result<String, String> {
    let bytes = cell.ok_or_else(|| "unexpected NULL in PostgreSQL catalog query".to_owned())?;
    String::from_utf8(bytes.to_vec())
        .map_err(|_| "invalid UTF-8 in PostgreSQL catalog query".to_owned())
}

fn decode_type_modifier(raw: Option<&[u8]>) -> Result<i32, String> {
    decode_utf8(raw)?
        .parse()
        .map_err(|_| "invalid PostgreSQL type modifier".to_owned())
}

fn native_catalog_type(oid: u32, modifier: i32) -> Result<Option<NativeType>, String> {
    match (oid, modifier) {
        (oid::NUMERIC, m) if m >= 4 => {
            let packed = m - 4;
            if (packed & 0xf800) != 0 {
                return Err("invalid PostgreSQL numeric modifier".into());
            }
            let precision = (packed >> 16) as u16;
            let scale = ((packed & 0x7ff) as i16 ^ 0x400) - 0x400;
            if !(1..=1000).contains(&precision) || !(-1000..=1000).contains(&scale) {
                return Err("unsupported PostgreSQL numeric modifier".into());
            }
            Ok(Some(NativeType::NumericSized { precision, scale }))
        }
        (oid::TIMESTAMPTZ, 0..=6) => Ok(Some(NativeType::TimestamptzSized(modifier as u8))),
        (oid::TIMESTAMP, 0..=6) => Ok(Some(NativeType::TimestampSized(modifier as u8))),
        (oid::VARCHAR, m) if m >= 5 => {
            let max_len = u32::try_from(m - 4)
                .map_err(|_| "invalid PostgreSQL varchar modifier".to_owned())?;
            if max_len > 10_485_760 {
                return Err("unsupported PostgreSQL varchar modifier".into());
            }
            Ok(Some(NativeType::TextSized(max_len)))
        }
        (oid::BPCHAR, m) if m >= 5 => {
            let max_len = u32::try_from(m - 4)
                .map_err(|_| "invalid PostgreSQL bpchar modifier".to_owned())?;
            if max_len > 10_485_760 {
                return Err("unsupported PostgreSQL bpchar modifier".into());
            }
            Ok(Some(NativeType::BpcharSized(max_len)))
        }
        (
            oid::NUMERIC
            | oid::TIMESTAMPTZ
            | oid::TIMESTAMP
            | oid::VARCHAR
            | oid::BPCHAR
            | oid::TEXT,
            m,
        ) if m != -1 => Err("invalid PostgreSQL type modifier".into()),
        _ => Ok(native_type_from_pg_oid(oid)),
    }
}
