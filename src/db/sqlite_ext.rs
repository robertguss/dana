#![forbid(unsafe_code)]

use crate::db::SqlParam;
use crate::db::sqlite::{decode_sqlite_cell, map_sqlite_err, verify_sqlite_table_lock};
use crate::ffi::{SqliteConn, SqliteOpenMode, SqliteStmt, StepResult};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::formats::{format_date_iso, format_decimal_canonical, format_timestamp_iso};
use crate::host::lock::EntryLock;
use crate::ir::{Payload, Value};
use crate::plan::SqlGroup;
use crate::plan::window_post::finalize_window_post_batch;
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use std::path::Path;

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
