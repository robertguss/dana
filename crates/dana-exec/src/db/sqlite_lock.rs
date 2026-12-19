#![forbid(unsafe_code)]

use super::quote_sql_ident;
use super::sqlite::{SqliteConn, SqliteValueType, map_sqlite_err};
use dana_core::host::lock::{EntryLock, NativeType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
struct LiveColInfo {
    name: String,
    declared_type: String,
    notnull: bool,
    has_default: bool,
    pk: i64,
    hidden: i64,
}

enum SqliteLockMode<'a> {
    Read,
    Upsert { write_cols: &'a [String] },
}

fn check_declared_type_lossless(
    declared: &str,
    nt: NativeType,
    col_name: &str,
) -> Result<(), String> {
    let up = declared.trim().to_ascii_uppercase();
    let ok = match nt {
        NativeType::Bigint | NativeType::Integer => up.contains("INT"),
        NativeType::Numeric => up.contains("TEXT") || up.contains("CHAR") || up.contains("CLOB"),
        NativeType::Double | NativeType::Real => {
            up.contains("REAL") || up.contains("FLOA") || up.contains("DOUB")
        }
        NativeType::Boolean => up.contains("BOOL") || up.contains("INT"),
        NativeType::Text => up.contains("TEXT") || up.contains("CHAR") || up.contains("CLOB"),
        NativeType::Blob | NativeType::Bytea => up.contains("BLOB"),
        NativeType::Date => {
            up.contains("DATE") || up.contains("TEXT") || up.contains("CHAR") || up.contains("CLOB")
        }
        NativeType::Timestamptz => {
            up.contains("TIMESTAMP")
                || up.contains("DATETIME")
                || up.contains("TEXT")
                || up.contains("CHAR")
                || up.contains("CLOB")
        }
        NativeType::DurationUs => up.contains("DURATION") || up.contains("INT"),
        NativeType::Smallint
        | NativeType::TextSized(_)
        | NativeType::Bpchar
        | NativeType::BpcharSized(_)
        | NativeType::Uuid
        | NativeType::NumericSized { .. }
        | NativeType::TimestamptzSized(_)
        | NativeType::Timestamp
        | NativeType::TimestampSized(_) => false,
    };
    if !ok {
        return Err(format!(
            "SQLite schema drift on column '{col_name}': declared type '{declared}' is not lossless for locked {nt:?}"
        ));
    }
    Ok(())
}

pub fn verify_sqlite_table_lock(
    conn: &SqliteConn,
    table: &str,
    lock: &EntryLock,
) -> Result<(), String> {
    verify_sqlite_table_lock_inner(conn, table, lock, SqliteLockMode::Read).map(|_| ())
}

pub fn verify_sqlite_table_lock_with_covered(
    conn: &SqliteConn,
    table: &str,
    lock: &EntryLock,
) -> Result<BTreeSet<String>, String> {
    let rel_type = verify_sqlite_table_lock_inner(conn, table, lock, SqliteLockMode::Read)?;
    resolve_sqlite_covered_tables(conn, table, &rel_type)
}

pub fn verify_sqlite_table_lock_for_upsert(
    conn: &SqliteConn,
    table: &str,
    lock: &EntryLock,
    write_cols: &[String],
) -> Result<(), String> {
    verify_sqlite_table_lock_inner(conn, table, lock, SqliteLockMode::Upsert { write_cols })
        .map(|_| ())
}

fn resolve_sqlite_covered_tables(
    conn: &SqliteConn,
    table: &str,
    rel_type: &str,
) -> Result<BTreeSet<String>, String> {
    let mut covered = BTreeSet::new();
    covered.insert(table.to_ascii_lowercase());
    if rel_type != "view" {
        return Ok(covered);
    }
    let mut rootpage_to_tbl: BTreeMap<i64, String> = BTreeMap::new();
    {
        let mut stmt = conn
            .prepare(
                "SELECT rootpage, tbl_name FROM main.sqlite_master \
                 WHERE type IN ('table', 'index') AND rootpage > 0",
            )
            .map_err(map_sqlite_err)?;
        let mut rows = stmt.query();
        while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
            let rootpage = row.column_int64(0);
            let tbl = row.column_text(1).map_err(map_sqlite_err)?;
            rootpage_to_tbl.insert(rootpage, tbl);
        }
    }
    let quoted_table = quote_sql_ident(table)?;
    let explain = format!("EXPLAIN SELECT * FROM main.{quoted_table}");
    let mut stmt = conn.prepare(&explain).map_err(map_sqlite_err)?;
    let mut rows = stmt.query();
    while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
        let opcode = row.column_text(1).map_err(map_sqlite_err)?;
        let p2 = row.column_int64(3);
        let p3 = row.column_int64(4);
        if opcode == "OpenRead" && p3 == 0 && p2 > 0 {
            if p2 == 1 {
                covered.insert("sqlite_master".to_owned());
            } else if let Some(tbl) = rootpage_to_tbl.get(&p2) {
                covered.insert(tbl.to_ascii_lowercase());
            } else {
                return Err(format!(
                    "SQLite view '{table}' references an unmapped internal relation"
                ));
            }
        } else if opcode == "VOpen" {
            return Err(format!(
                "SQLite view '{table}' references an unsupported virtual table"
            ));
        }
    }
    Ok(covered)
}

fn load_sqlite_live_columns(
    conn: &SqliteConn,
    quoted_table: &str,
) -> Result<Vec<LiveColInfo>, String> {
    let mut live_cols = Vec::new();
    let pragma = format!("PRAGMA main.table_xinfo({quoted_table})");
    let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
    let mut rows = stmt.query();
    while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
        let name = row.column_text(1).map_err(map_sqlite_err)?;
        let declared_type = row.column_text(2).map_err(map_sqlite_err)?;
        let notnull = row.column_int64(3) != 0;
        let has_default = row.column_type(4) != SqliteValueType::Null;
        let pk = row.column_int64(5);
        let hidden = row.column_int64(6);
        live_cols.push(LiveColInfo {
            name,
            declared_type,
            notnull,
            has_default,
            pk,
            hidden,
        });
    }
    Ok(live_cols)
}

fn verify_sqlite_columns(
    table: &str,
    lock: &EntryLock,
    live_cols: &[LiveColInfo],
    mode: &SqliteLockMode<'_>,
) -> Result<(), String> {
    let live_by_name: BTreeMap<&str, &LiveColInfo> = live_cols
        .iter()
        .map(|col| (col.name.as_str(), col))
        .collect();
    for lk in &lock.columns {
        let Some(live) = live_by_name.get(lk.name.as_str()).copied() else {
            return Err(format!(
                "SQLite schema drift on '{table}': locked column '{}' is missing",
                lk.name
            ));
        };
        if live.hidden != 0 {
            return Err(format!(
                "SQLite schema drift: hidden/generated column '{}' in '{table}' is unsupported",
                lk.name
            ));
        }
        check_declared_type_lossless(&live.declared_type, lk.native_type, &lk.name)?;
        let expected_notnull = !lk.nullable;
        if live.notnull != expected_notnull {
            return Err(format!(
                "SQLite schema drift on '{table}.{}': expected NOT NULL={expected_notnull}, found {}",
                lk.name, live.notnull
            ));
        }
    }
    if let SqliteLockMode::Upsert { write_cols } = mode {
        let written: BTreeSet<&str> = write_cols.iter().map(String::as_str).collect();
        for live in live_cols {
            if live.hidden == 0
                && !written.contains(live.name.as_str())
                && live.notnull
                && !live.has_default
            {
                return Err(format!(
                    "SQLite db_upsert target '{table}' has unprojected non-nullable column '{}' without default",
                    live.name
                ));
            }
        }
    }
    Ok(())
}

fn verify_sqlite_unique_keys(
    conn: &SqliteConn,
    table: &str,
    quoted_table: &str,
    lock: &EntryLock,
    live_cols: &[LiveColInfo],
    is_upsert: bool,
) -> Result<(), String> {
    let locked_sets: Vec<BTreeSet<String>> = lock
        .keys
        .iter()
        .map(|k| k.iter().cloned().collect())
        .collect();
    let mut unique_sets: Vec<BTreeSet<String>> = Vec::new();
    let pk_cols: BTreeSet<String> = live_cols
        .iter()
        .filter(|c| c.pk > 0)
        .map(|c| c.name.clone())
        .collect();
    if !pk_cols.is_empty() {
        if is_upsert && !locked_sets.contains(&pk_cols) {
            let names = pk_cols.iter().cloned().collect::<Vec<_>>().join(", ");
            return Err(format!(
                "SQLite db_upsert target '{table}' has PRIMARY KEY ({names}) absent from schema.lock"
            ));
        }
        unique_sets.push(pk_cols);
    }

    let mut idx_names = Vec::new();
    {
        let pragma = format!("PRAGMA main.index_list({quoted_table})");
        let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
        let mut rows = stmt.query();
        while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
            let idx_name = row.column_text(1).map_err(map_sqlite_err)?;
            let unique = row.column_int64(2) != 0;
            let partial = row.column_int64(4) != 0;
            if unique {
                if partial {
                    if is_upsert {
                        return Err(format!(
                            "SQLite db_upsert target '{table}' has partial unique index '{idx_name}' absent from schema.lock"
                        ));
                    }
                } else {
                    idx_names.push(idx_name);
                }
            }
        }
    }
    for idx_name in idx_names {
        let quoted_idx = quote_sql_ident(&idx_name)?;
        let pragma = format!("PRAGMA main.index_info({quoted_idx})");
        let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
        let mut cols = BTreeSet::new();
        let mut valid = true;
        let mut rows = stmt.query();
        while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
            if row.column_int64(1) < 0 {
                valid = false;
                break;
            }
            cols.insert(row.column_text(2).map_err(map_sqlite_err)?);
        }
        if valid && !cols.is_empty() {
            if is_upsert && !locked_sets.contains(&cols) {
                let names = cols.iter().cloned().collect::<Vec<_>>().join(", ");
                return Err(format!(
                    "SQLite db_upsert target '{table}' has unique constraint ({names}) absent from schema.lock"
                ));
            }
            unique_sets.push(cols);
        } else if is_upsert {
            return Err(format!(
                "SQLite db_upsert target '{table}' has an unmodelled unique index '{idx_name}' absent from schema.lock"
            ));
        }
    }

    for locked_key in &lock.keys {
        let wanted: BTreeSet<String> = locked_key.iter().cloned().collect();
        if !unique_sets.contains(&wanted) {
            return Err(format!(
                "SQLite schema drift on '{table}': locked unique key ({}) is not enforced by PRIMARY KEY or non-partial UNIQUE index",
                locked_key.join(", ")
            ));
        }
    }
    Ok(())
}

fn verify_sqlite_table_lock_inner(
    conn: &SqliteConn,
    table: &str,
    lock: &EntryLock,
    mode: SqliteLockMode<'_>,
) -> Result<String, String> {
    let rel_type = {
        let mut stmt = conn
            .prepare(
                "SELECT type FROM main.sqlite_master \
                 WHERE type IN ('table', 'view') AND name = ? LIMIT 1",
            )
            .map_err(map_sqlite_err)?;
        stmt.bind_text(1, table).map_err(map_sqlite_err)?;
        let mut rows = stmt.query();
        let Some(row) = rows.next_row().map_err(map_sqlite_err)? else {
            return Err(format!(
                "SQLite schema drift: table '{table}' does not exist"
            ));
        };
        row.column_text(0).map_err(map_sqlite_err)?
    };

    let is_upsert = matches!(mode, SqliteLockMode::Upsert { .. });
    if is_upsert && rel_type == "view" {
        return Err(format!(
            "SQLite db_upsert target '{table}' is a view (read-only)"
        ));
    }

    let quoted_table = quote_sql_ident(table)?;
    let live_cols = load_sqlite_live_columns(conn, &quoted_table)?;
    verify_sqlite_columns(table, lock, &live_cols, &mode)?;
    if !lock.keys.is_empty() || is_upsert {
        verify_sqlite_unique_keys(conn, table, &quoted_table, lock, &live_cols, is_upsert)?;
    }

    Ok(rel_type)
}
