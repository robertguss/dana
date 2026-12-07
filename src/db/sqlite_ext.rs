#![forbid(unsafe_code)]

use crate::db::sqlite::{decode_sqlite_cell, map_sqlite_err, verify_sqlite_table_lock};
use crate::db::{SqlParam, quote_sql_ident};
use crate::ffi::{SqliteConn, SqliteOpenMode, SqliteStmt, SqliteValueType, StepResult};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::formats::{format_date_iso, format_decimal_canonical, format_timestamp_iso};
use crate::host::lock::{EntryLock, NativeType};
use crate::ir::{Payload, Value, quote};
use crate::plan::SqlGroup;
use crate::plan::window_post::finalize_window_post_batch;
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use std::path::Path;

#[derive(Clone, Debug)]
pub struct SqliteIntrospectedColumn {
    pub name: String,
    pub declared_type: String,
    pub native_type: Option<NativeType>,
    pub nullable: bool,
    pub hidden: i64,
    pub pk: i64,
}

#[derive(Clone, Debug)]
pub struct SqliteIntrospectedTable {
    pub name: String,
    pub columns: Vec<SqliteIntrospectedColumn>,
    pub unique_keys: Vec<Vec<String>>,
}

pub fn introspect_sqlite_tables(db_path: &Path) -> Result<Vec<SqliteIntrospectedTable>, String> {
    let (resolved, _) = resolve_host_sqlite_path(db_path)?;
    let conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;
    let res = introspect_sqlite_in_tx(&conn);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

fn introspect_sqlite_in_tx(conn: &SqliteConn) -> Result<Vec<SqliteIntrospectedTable>, String> {
    let mut table_names = Vec::new();
    {
        let mut stmt = conn
            .prepare(
                "SELECT name, sql FROM main.sqlite_master \
                 WHERE type = 'table' AND name NOT LIKE 'sqlite_%' \
                 ORDER BY name",
            )
            .map_err(map_sqlite_err)?;
        while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
            let name = stmt.column_text(0).map_err(map_sqlite_err)?;
            let is_virtual = if stmt.column_type(1) != SqliteValueType::Null {
                let ddl = stmt.column_text(1).map_err(map_sqlite_err)?;
                ddl.trim_start()
                    .to_ascii_uppercase()
                    .starts_with("CREATE VIRTUAL TABLE")
            } else {
                false
            };
            if !is_virtual {
                table_names.push(name);
            }
        }
    }

    let mut tables = Vec::with_capacity(table_names.len());
    for tname in table_names {
        let quoted_table = quote_sql_ident(&tname)?;
        let mut columns = Vec::new();
        {
            let pragma = format!("PRAGMA main.table_xinfo({quoted_table})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let name = stmt.column_text(1).map_err(map_sqlite_err)?;
                let declared_type = stmt.column_text(2).map_err(map_sqlite_err)?;
                let notnull = stmt.column_int64(3) != 0;
                let pk = stmt.column_int64(5);
                let hidden = stmt.column_int64(6);
                let native_type = map_sqlite_declared_type(&declared_type);
                columns.push(SqliteIntrospectedColumn {
                    name,
                    declared_type,
                    native_type,
                    nullable: !notnull,
                    hidden,
                    pk,
                });
            }
        }

        let mut unique_keys: Vec<Vec<String>> = Vec::new();
        let pk_cols: Vec<String> = columns
            .iter()
            .filter(|c| c.pk > 0)
            .map(|c| c.name.clone())
            .collect();
        if !pk_cols.is_empty()
            && pk_cols.iter().all(|cn| {
                columns
                    .iter()
                    .any(|c| c.name == *cn && !c.nullable && c.hidden == 0)
            })
        {
            let mut sorted = pk_cols;
            sorted.sort_by_key(|c| quote(c));
            sorted.dedup();
            unique_keys.push(sorted);
        }

        let mut idx_names = Vec::new();
        {
            let pragma = format!("PRAGMA main.index_list({quoted_table})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let idx_name = stmt.column_text(1).map_err(map_sqlite_err)?;
                let unique = stmt.column_int64(2) != 0;
                let partial = stmt.column_int64(4) != 0;
                if unique && !partial {
                    idx_names.push(idx_name);
                }
            }
        }
        for idx_name in idx_names {
            let quoted_idx = quote_sql_ident(&idx_name)?;
            let pragma = format!("PRAGMA main.index_info({quoted_idx})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            let mut cols = Vec::new();
            let mut valid = true;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let cid = stmt.column_int64(1);
                if cid < 0 {
                    valid = false;
                    break;
                }
                let cname = stmt.column_text(2).map_err(map_sqlite_err)?;
                if !columns
                    .iter()
                    .any(|c| c.name == cname && !c.nullable && c.hidden == 0)
                {
                    valid = false;
                    break;
                }
                cols.push(cname);
            }
            if valid && !cols.is_empty() {
                cols.sort_by_key(|c| quote(c));
                cols.dedup();
                if !unique_keys.contains(&cols) {
                    unique_keys.push(cols);
                }
            }
        }

        tables.push(SqliteIntrospectedTable {
            name: tname,
            columns,
            unique_keys,
        });
    }
    Ok(tables)
}

#[must_use]
pub fn map_sqlite_declared_type(declared: &str) -> Option<NativeType> {
    let base = declared
        .split('(')
        .next()
        .unwrap_or(declared)
        .trim()
        .to_ascii_uppercase();
    match base.as_str() {
        "BIGINT" => Some(NativeType::Bigint),
        "INT" | "INTEGER" | "TINYINT" | "SMALLINT" | "MEDIUMINT" => Some(NativeType::Integer),
        "DURATION_US" | "DURATION" => Some(NativeType::DurationUs),
        "BOOLEAN" | "BOOL" => Some(NativeType::Boolean),
        "DOUBLE" | "DOUBLE PRECISION" => Some(NativeType::Double),
        "REAL" | "FLOAT" => Some(NativeType::Real),
        "TEXT" | "CLOB" | "VARCHAR" | "CHARACTER VARYING" | "CHAR" | "CHARACTER" => {
            Some(NativeType::Text)
        }
        "BLOB" => Some(NativeType::Blob),
        "DATE" => Some(NativeType::Date),
        "TIMESTAMPTZ" | "TIMESTAMP" | "DATETIME" => Some(NativeType::Timestamptz),
        _ => None,
    }
}

pub fn stream_sqlite_sql_group(
    db_path: &Path,
    locks: &[(&str, &EntryLock)],
    group: &SqlGroup,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    let (resolved, _) = resolve_host_sqlite_path(db_path)?;
    let conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;

    let res = run_sqlite_sql_group_in_tx(&conn, locks, group, on_batch);
    let _ = conn.set_read_authorizer(false);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

fn run_sqlite_sql_group_in_tx(
    conn: &SqliteConn,
    locks: &[(&str, &EntryLock)],
    group: &SqlGroup,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    for &(table, lock) in locks {
        verify_sqlite_table_lock(conn, table, lock)?;
    }
    conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
    query_sqlite_sql_group_in_tx(conn, group, on_batch)
}

pub(crate) fn query_sqlite_sql_group_in_tx(
    conn: &SqliteConn,
    group: &SqlGroup,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    let mut stmt = conn.prepare(&group.sql).map_err(map_sqlite_err)?;
    for (pi, param) in group.params.iter().enumerate() {
        let idx =
            i32::try_from(pi + 1).map_err(|_| "SQLite parameter index overflow".to_owned())?;
        bind_sql_param(&mut stmt, idx, param)?;
    }

    let actual_cols = stmt.column_count();
    if actual_cols != group.sql_col_tys.len() {
        return Err(format!(
            "SQLite pushdown column count mismatch: expected {}, got {actual_cols}",
            group.sql_col_tys.len()
        ));
    }

    let mut bb = BatchBuilder::new(group.sql_col_tys.clone(), DEFAULT_BATCH_SIZE);
    let mut row_payloads = vec![Payload::None; group.sql_col_tys.len()];

    while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
        for (ci, &ty) in group.sql_col_tys.iter().enumerate() {
            let cname = stmt.column_name(ci).unwrap_or_else(|| format!("col_{ci}"));
            let payload = decode_sqlite_cell(&stmt, ci, &cname, ty)?;
            if !Value(ty, payload.clone()).valid() {
                return Err(format!(
                    "SQLite pushdown column '{cname}' value out of Dana domain"
                ));
            }
            row_payloads[ci] = payload;
        }
        bb.push_payloads(&row_payloads);
        if bb.is_full()
            && let Some(batch) = bb.flush()
        {
            let finalized = finalize_window_post_batch(batch, &group.post_ops, &group.out_col_tys)?;
            on_batch(finalized)?;
        }
    }

    if let Some(batch) = bb.flush() {
        let finalized = finalize_window_post_batch(batch, &group.post_ops, &group.out_col_tys)?;
        on_batch(finalized)?;
    }
    Ok(())
}

pub fn bind_sql_param(stmt: &mut SqliteStmt<'_>, idx: i32, param: &SqlParam) -> Result<(), String> {
    match param {
        SqlParam::Null => stmt.bind_null(idx).map_err(map_sqlite_err),
        SqlParam::Int(v) | SqlParam::Duration(v) => {
            stmt.bind_int64(idx, *v).map_err(map_sqlite_err)
        }
        SqlParam::Bool(b) => stmt.bind_int64(idx, i64::from(*b)).map_err(map_sqlite_err),
        SqlParam::Float(bits) => stmt
            .bind_double(idx, f64::from_bits(*bits))
            .map_err(map_sqlite_err),
        SqlParam::Decimal(d) => stmt
            .bind_text(idx, &format_decimal_canonical(*d))
            .map_err(map_sqlite_err),
        SqlParam::Text(s) => stmt.bind_text(idx, s).map_err(map_sqlite_err),
        SqlParam::Bytes(b) => stmt.bind_blob(idx, b).map_err(map_sqlite_err),
        SqlParam::Date(d) => stmt
            .bind_text(idx, &format_date_iso(*d))
            .map_err(map_sqlite_err),
        SqlParam::Timestamp(t) => stmt
            .bind_text(idx, &format_timestamp_iso(*t))
            .map_err(map_sqlite_err),
    }
}
