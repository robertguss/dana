#![forbid(unsafe_code)]

use super::quote_sql_ident;
pub use super::sqlite_conn::{
    SQLITE_AUTH, SqliteConn, SqliteError, SqliteOpenMode, SqliteRow, SqliteRows, SqliteStmt,
    SqliteValueType,
};
pub use super::sqlite_lock::{
    verify_sqlite_table_lock, verify_sqlite_table_lock_for_upsert,
    verify_sqlite_table_lock_with_covered,
};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::formats::{
    ExactKeySet, format_date_iso, format_decimal_canonical, format_timestamp_iso,
    parse_decimal_strict,
};
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch, ColumnData, DEFAULT_BATCH_SIZE};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget};
use crate::vm::stream::{IntoPushFlow, PushFlow};
use dana_core::frontend::literal::{parse_date, parse_timestamp};
use dana_core::host::lock::{DbEngine, EntryLock};
use dana_core::ir::{Base, Field, Payload, ScalarTy, Source, Value};
use dana_core::oracle::scalar::{compare, eval_expr};
use std::collections::BTreeSet;
use std::path::Path;

pub(crate) fn map_sqlite_err(e: SqliteError) -> String {
    let primary = e.code & 0xFF;
    match e.code {
        SQLITE_AUTH => "statement not permitted on read-only SQLite connection".to_owned(),
        -1 => "SQLite interface error (code -1)".to_owned(),
        code => {
            let category = match primary {
                1 => "error",
                4 => "abort",
                5 => "busy",
                6 => "locked",
                7 => "nomem",
                8 => "readonly",
                9 => "interrupt",
                10 => "ioerr",
                11 => "corrupt",
                13 => "full",
                14 => "cantopen",
                18 => "toobig",
                19 => "constraint",
                20 => "mismatch",
                21 => "misuse",
                26 => "notadb",
                _ => "other",
            };
            format!("SQLite {category} (code {code})")
        }
    }
}

pub fn stream_sqlite_source(
    db_path: &Path,
    engine: DbEngine,
    table: &str,
    lock: &EntryLock,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    if engine != DbEngine::Sqlite {
        return Err(format!(
            "database source '{table}' uses {engine:?} which is unsupported in Phase 3 (only sqlite is supported)"
        ));
    }
    let (resolved, _) = resolve_host_sqlite_path(db_path)?;
    let mut conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;

    let res = read_sqlite_snapshot(&mut conn, table, lock, source, on_batch);
    let _ = conn.set_read_authorizer(false);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

fn read_sqlite_snapshot(
    conn: &mut SqliteConn,
    table: &str,
    lock: &EntryLock,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    verify_sqlite_table_lock(conn, table, lock)?;
    conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
    query_sqlite_source_in_tx(conn, table, source, on_batch)
}

pub(crate) fn query_sqlite_source_in_tx<R: IntoPushFlow>(
    conn: &SqliteConn,
    table: &str,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<R, String>,
) -> Result<(), String> {
    let mut wrap =
        |b: ColumnBatch| -> Result<PushFlow, String> { Ok(on_batch(b)?.into_push_flow()) };
    scan_sqlite_source_in_tx(conn, table, source, Some(&mut wrap))
}

fn build_sqlite_select_sql(
    table: &str,
    source: &Source,
    emit: bool,
) -> Result<(String, Vec<usize>, bool), String> {
    let quoted_table = quote_sql_ident(table)?;
    let select_cols: Vec<String> = source
        .columns
        .iter()
        .map(|c| quote_sql_ident(&c.raw))
        .collect::<Result<Vec<_>, _>>()?;
    let key_logical = source
        .keys
        .first()
        .cloned()
        .unwrap_or_else(|| source.columns.iter().map(|c| c.name.clone()).collect());
    let key_col_indices: Vec<usize> = key_logical
        .iter()
        .map(|name| {
            source
                .columns
                .iter()
                .position(|c| c.name == *name)
                .ok_or_else(|| format!("missing key column '{name}'"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let can_sql_order = emit
        && key_col_indices.iter().all(|&ci| {
            matches!(
                source.columns[ci].ty.base,
                Base::Int | Base::Bool | Base::Text | Base::Bytes | Base::Date | Base::Duration
            )
        });
    let sql = if can_sql_order && !key_col_indices.is_empty() {
        let order_parts: Vec<String> = key_col_indices
            .iter()
            .map(|&ci| {
                let q = quote_sql_ident(&source.columns[ci].raw)?;
                if source.columns[ci].ty.base == Base::Text {
                    Ok(format!("{q} COLLATE BINARY ASC NULLS LAST"))
                } else {
                    Ok(format!("{q} ASC NULLS LAST"))
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        format!(
            "SELECT {} FROM {quoted_table} ORDER BY {}",
            select_cols.join(", "),
            order_parts.join(", ")
        )
    } else {
        format!("SELECT {} FROM {quoted_table}", select_cols.join(", "))
    };
    Ok((sql, key_col_indices, can_sql_order))
}

struct SqliteSourceScanBuf {
    row_vals: Vec<Value>,
    row_payloads: Vec<Payload>,
    all_key_indices: Vec<Vec<usize>>,
    seen_keys: Vec<ExactKeySet>,
}

impl SqliteSourceScanBuf {
    fn new(source: &Source) -> Self {
        let all_key_indices = source
            .keys
            .iter()
            .map(|k| {
                k.iter()
                    .filter_map(|name| source.columns.iter().position(|c| c.name == *name))
                    .collect()
            })
            .collect();
        Self {
            row_vals: source
                .columns
                .iter()
                .map(|c| Value(c.ty, Payload::None))
                .collect(),
            row_payloads: vec![Payload::None; source.columns.len()],
            all_key_indices,
            seen_keys: (0..source.keys.len()).map(|_| ExactKeySet::new()).collect(),
        }
    }

    fn decode_and_check_row(
        &mut self,
        table: &str,
        source: &Source,
        row: &SqliteRow<'_>,
    ) -> Result<(), String> {
        for (ci, col) in source.columns.iter().enumerate() {
            let payload = decode_sqlite_cell(row, ci, &col.raw, col.ty)?;
            self.row_vals[ci].1 = payload.clone();
            if !self.row_vals[ci].valid() {
                return Err(format!(
                    "SQLite column '{table}.{}' value out of Dana domain",
                    col.raw
                ));
            }
            self.row_payloads[ci] = payload;
        }
        for col in &source.columns {
            if let Some(cond) = &col.predicate {
                let res = eval_expr(cond, &source.ty.1.fields, &self.row_vals).map_err(|code| {
                    format!(
                        "SQLite constraint evaluation failed on '{table}': {}",
                        dana_core::ir::Wire::render(&code)
                    )
                })?;
                if res.1 != Payload::Bool(true) {
                    return Err(format!(
                        "SQLite source '{table}' violated schema constraint on '{}'",
                        col.name
                    ));
                }
            }
        }
        for (ki, idxs) in self.all_key_indices.iter().enumerate() {
            if !self.seen_keys[ki].insert_payloads(idxs.iter().map(|&ci| &self.row_payloads[ci])) {
                return Err(format!("duplicate key in SQLite source '{table}'"));
            }
        }
        Ok(())
    }
}

fn emit_sorted_sqlite_rows(
    all_rows: &mut [Vec<Value>],
    key_col_indices: &[usize],
    builder: &mut BatchBuilder,
    emit_fn: &mut dyn FnMut(ColumnBatch) -> Result<PushFlow, String>,
) -> Result<(), String> {
    all_rows.sort_by(|a, b| {
        for &ci in key_col_indices {
            let ord = compare(&a[ci].1, &b[ci].1);
            if !ord.is_eq() {
                return ord;
            }
        }
        std::cmp::Ordering::Equal
    });
    for chunk in all_rows.chunks(DEFAULT_BATCH_SIZE) {
        for r in chunk {
            builder.push_values(r);
        }
        if let Some(batch) = builder.flush()
            && emit_fn(batch)? == PushFlow::Done
        {
            return Ok(());
        }
    }
    Ok(())
}

fn scan_sqlite_source_in_tx(
    conn: &SqliteConn,
    table: &str,
    source: &Source,
    mut on_batch: Option<&mut dyn FnMut(ColumnBatch) -> Result<PushFlow, String>>,
) -> Result<(), String> {
    let emit = on_batch.is_some();
    let (sql, key_col_indices, can_sql_order) = build_sqlite_select_sql(table, source, emit)?;

    let mut stmt = conn.prepare(&sql).map_err(map_sqlite_err)?;
    let actual_cols = stmt.column_count();
    if actual_cols != source.columns.len() {
        return Err(format!(
            "SQLite query column count mismatch on '{table}': expected {}, got {actual_cols}",
            source.columns.len()
        ));
    }

    let tys: Vec<ScalarTy> = source.columns.iter().map(|c| c.ty).collect();
    let mut bb = emit.then(|| BatchBuilder::new(tys, DEFAULT_BATCH_SIZE));
    let mut scan_buf = SqliteSourceScanBuf::new(source);
    let mut collected_for_sort: Option<Vec<Vec<Value>>> = (emit && !can_sql_order).then(Vec::new);

    let mut rows = stmt.query();
    while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
        scan_buf.decode_and_check_row(table, source, &row)?;
        if let Some(all_rows) = collected_for_sort.as_mut() {
            all_rows.push(scan_buf.row_vals.clone());
        } else if let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch.as_deref_mut()) {
            builder.push_payloads(&scan_buf.row_payloads);
            if builder.is_full()
                && let Some(batch) = builder.flush()
                && emit_fn(batch)? == PushFlow::Done
            {
                return Ok(());
            }
        }
    }

    if let (Some(mut all_rows), Some(builder), Some(emit_fn)) =
        (collected_for_sort, bb.as_mut(), on_batch.as_deref_mut())
    {
        emit_sorted_sqlite_rows(&mut all_rows, &key_col_indices, builder, emit_fn)?;
    } else if let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch)
        && let Some(batch) = builder.flush()
    {
        let _ = emit_fn(batch)?;
    }

    Ok(())
}

fn decode_sqlite_float(
    stmt: &SqliteRow<'_>,
    col_idx: usize,
    col_name: &str,
    storage: SqliteValueType,
) -> Result<Payload, String> {
    match storage {
        SqliteValueType::Float => {
            let f = stmt.column_double(col_idx);
            if !f.is_finite() {
                return Err(format!(
                    "SQLite column '{col_name}' contains non-finite float"
                ));
            }
            Ok(Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
        }
        SqliteValueType::Integer => {
            let i = stmt.column_int64(col_idx);
            let f = i as f64;
            if (f as i128) != i128::from(i) {
                return Err(format!(
                    "SQLite integer in Float column '{col_name}' is not exact in binary64"
                ));
            }
            Ok(Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
        }
        other => Err(format!(
            "SQLite column '{col_name}' expected REAL for Float, got {other:?}"
        )),
    }
}

fn decode_sqlite_decimal(
    stmt: &SqliteRow<'_>,
    col_idx: usize,
    col_name: &str,
    storage: SqliteValueType,
) -> Result<Payload, String> {
    match storage {
        SqliteValueType::Text => {
            let s = stmt.column_text(col_idx).map_err(map_sqlite_err)?;
            parse_decimal_strict(&s)
                .map(Payload::Decimal)
                .map_err(|_| format!("SQLite column '{col_name}' contains invalid decimal text"))
        }
        SqliteValueType::Integer => {
            let i = stmt.column_int64(col_idx);
            let scaled = i128::from(i)
                .checked_mul(dana_core::oracle::scalar::SCALE)
                .ok_or_else(|| format!("SQLite column '{col_name}' decimal overflow"))?;
            Ok(Payload::Decimal(scaled))
        }
        other => Err(format!(
            "SQLite column '{col_name}' expected lossless TEXT/INTEGER for Decimal, got {other:?}"
        )),
    }
}

pub(crate) fn decode_sqlite_cell(
    stmt: &SqliteRow<'_>,
    col_idx: usize,
    col_name: &str,
    ty: ScalarTy,
) -> Result<Payload, String> {
    let storage = stmt.column_type(col_idx);
    if storage == SqliteValueType::Null {
        return if ty.nullable {
            Ok(Payload::None)
        } else {
            Err(format!(
                "unexpected NULL in non-nullable SQLite column '{col_name}'"
            ))
        };
    }
    match ty.base {
        Base::Int => match storage {
            SqliteValueType::Integer => Ok(Payload::Int(stmt.column_int64(col_idx))),
            other => Err(format!(
                "SQLite column '{col_name}' expected INTEGER for Int, got {other:?}"
            )),
        },
        Base::Duration => match storage {
            SqliteValueType::Integer => Ok(Payload::Duration(stmt.column_int64(col_idx))),
            other => Err(format!(
                "SQLite column '{col_name}' expected INTEGER for Duration, got {other:?}"
            )),
        },
        Base::Bool => match storage {
            SqliteValueType::Integer => match stmt.column_int64(col_idx) {
                0 => Ok(Payload::Bool(false)),
                1 => Ok(Payload::Bool(true)),
                _ => Err(format!("SQLite column '{col_name}' expected 0/1 for Bool")),
            },
            other => Err(format!(
                "SQLite column '{col_name}' expected INTEGER 0/1 for Bool, got {other:?}"
            )),
        },
        Base::Float => decode_sqlite_float(stmt, col_idx, col_name, storage),
        Base::Decimal => decode_sqlite_decimal(stmt, col_idx, col_name, storage),
        Base::Text => match storage {
            SqliteValueType::Text => stmt
                .column_text(col_idx)
                .map(Payload::Text)
                .map_err(map_sqlite_err),
            other => Err(format!(
                "SQLite column '{col_name}' expected TEXT, got {other:?}"
            )),
        },
        Base::Bytes => match storage {
            SqliteValueType::Blob => stmt
                .column_blob(col_idx)
                .map(Payload::Bytes)
                .map_err(map_sqlite_err),
            other => Err(format!(
                "SQLite column '{col_name}' expected BLOB for Bytes, got {other:?}"
            )),
        },
        Base::Date => match storage {
            SqliteValueType::Text => {
                let s = stmt.column_text(col_idx).map_err(map_sqlite_err)?;
                parse_date(&s, None)
                    .map(Payload::Date)
                    .map_err(|_| format!("SQLite column '{col_name}' invalid ISO Date"))
            }
            other => Err(format!(
                "SQLite column '{col_name}' expected ISO TEXT for Date, got {other:?}"
            )),
        },
        Base::Timestamp => match storage {
            SqliteValueType::Text => {
                let s = stmt.column_text(col_idx).map_err(map_sqlite_err)?;
                parse_timestamp(&s, None)
                    .map(Payload::Timestamp)
                    .map_err(|_| format!("SQLite column '{col_name}' invalid ISO Timestamp"))
            }
            other => Err(format!(
                "SQLite column '{col_name}' expected ISO TEXT for Timestamp, got {other:?}"
            )),
        },
    }
}

pub struct SqliteUpsertTx {
    conn: SqliteConn,
    upsert_sql: String,
    fields: Vec<Field>,
    key_indices: Vec<usize>,
    seen_keys: ExactKeySet,
    mem: Option<MemoryReservation>,
    committed: bool,
}

impl SqliteUpsertTx {
    pub fn begin(
        db_path: &Path,
        engine: DbEngine,
        table: &str,
        lock: &EntryLock,
        fields: &[Field],
        keys: &[String],
    ) -> Result<Self, String> {
        if engine != DbEngine::Sqlite {
            return Err(format!(
                "db_upsert target '{table}' uses {engine:?} which is unsupported in Phase 3 (only sqlite is supported)"
            ));
        }
        let key_indices = validate_sqlite_upsert_columns(lock, fields, keys)?;
        let (resolved, _) = resolve_host_sqlite_path(db_path)?;
        let conn = SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadWrite)
            .map_err(map_sqlite_err)?;
        conn.execute_batch("BEGIN IMMEDIATE;")
            .map_err(map_sqlite_err)?;
        let write_cols: Vec<String> = fields.iter().map(|f| f.name.clone()).collect();
        if let Err(e) = verify_sqlite_table_lock_for_upsert(&conn, table, lock, &write_cols) {
            let _ = conn.execute_batch("ROLLBACK;");
            return Err(e);
        }
        let upsert_sql = build_sqlite_upsert_sql(table, fields, keys)?;
        let _ = conn.prepare(&upsert_sql).map_err(map_sqlite_err)?;
        Ok(Self {
            conn,
            upsert_sql,
            fields: fields.to_vec(),
            key_indices,
            seen_keys: ExactKeySet::new(),
            mem: None,
            committed: false,
        })
    }

    #[must_use]
    pub fn with_budget(mut self, budget: &VmMemoryBudget) -> Self {
        self.mem = Some(budget.reservation());
        self
    }

    pub fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), String> {
        if batch.is_empty() {
            return Ok(());
        }
        if batch.cols.len() != self.fields.len() {
            return Err(format!(
                "db_upsert batch column count mismatch: expected {}, got {}",
                self.fields.len(),
                batch.cols.len()
            ));
        }
        let mut stmt = self
            .conn
            .prepare(&self.upsert_sql)
            .map_err(map_sqlite_err)?;
        for row in 0..batch.len {
            let Some(added) =
                self.seen_keys
                    .insert_batch_row_tracked(&batch.cols, &self.key_indices, row)
            else {
                return Err("duplicate key in db_upsert input".into());
            };
            if let Some(ref mut mem) = self.mem {
                mem.reserve(added).map_err(|e| e.into_message())?;
            }

            stmt.clear_bindings();
            for (ci, (col, _field)) in batch.cols.iter().zip(&self.fields).enumerate() {
                let idx =
                    i32::try_from(ci + 1).map_err(|_| "SQL parameter index overflow".to_owned())?;
                bind_col_cell(&mut stmt, idx, col, row)?;
            }
            stmt.execute().map_err(map_sqlite_err)?;
        }
        Ok(())
    }

    pub fn commit(mut self) -> Result<(), String> {
        self.conn.execute_batch("COMMIT;").map_err(map_sqlite_err)?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for SqliteUpsertTx {
    fn drop(&mut self) {
        if !self.committed {
            let _ = self.conn.execute_batch("ROLLBACK;");
        }
    }
}

fn validate_sqlite_upsert_columns(
    lock: &EntryLock,
    fields: &[Field],
    keys: &[String],
) -> Result<Vec<usize>, String> {
    if fields.is_empty() {
        return Err("cannot upsert table with zero columns".into());
    }
    if keys.is_empty() {
        return Err("db_upsert requires at least one key column".into());
    }
    let mut seen_fields = BTreeSet::new();
    for f in fields {
        if !seen_fields.insert(&f.name) {
            return Err(format!("duplicate column '{}' in db_upsert", f.name));
        }
        if lock.col(&f.name).is_none() {
            return Err(format!(
                "db_upsert column '{}' is missing from schema.lock",
                f.name
            ));
        }
    }
    let mut seen_key_names = BTreeSet::new();
    for k in keys {
        if !seen_key_names.insert(k) {
            return Err(format!("duplicate key column '{k}' in db_upsert"));
        }
    }
    keys.iter()
        .map(|k| {
            fields
                .iter()
                .position(|f| f.name == *k)
                .ok_or_else(|| format!("db_upsert key '{k}' missing from sink input"))
        })
        .collect()
}

fn build_sqlite_upsert_sql(
    table: &str,
    fields: &[Field],
    keys: &[String],
) -> Result<String, String> {
    let quoted_table = quote_sql_ident(table)?;
    let quoted_cols: Vec<String> = fields
        .iter()
        .map(|f| quote_sql_ident(&f.name))
        .collect::<Result<Vec<_>, _>>()?;
    let quoted_keys: Vec<String> = keys
        .iter()
        .map(|k| quote_sql_ident(k))
        .collect::<Result<Vec<_>, _>>()?;
    let placeholders = vec!["?"; fields.len()].join(", ");
    let update_cols: Vec<String> = fields
        .iter()
        .filter(|f| !keys.contains(&f.name))
        .map(|f| {
            let q = quote_sql_ident(&f.name)?;
            Ok(format!("{q} = excluded.{q}"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if update_cols.is_empty() {
        Ok(format!(
            "INSERT INTO {quoted_table} ({}) VALUES ({placeholders}) ON CONFLICT({}) DO NOTHING",
            quoted_cols.join(", "),
            quoted_keys.join(", ")
        ))
    } else {
        Ok(format!(
            "INSERT INTO {quoted_table} ({}) VALUES ({placeholders}) ON CONFLICT({}) DO UPDATE SET {}",
            quoted_cols.join(", "),
            quoted_keys.join(", "),
            update_cols.join(", ")
        ))
    }
}

fn bind_col_cell(
    stmt: &mut SqliteStmt<'_>,
    idx: i32,
    col: &Column,
    row: usize,
) -> Result<(), String> {
    if !col.is_valid(row) {
        return stmt.bind_null(idx).map_err(map_sqlite_err);
    }
    match &col.data {
        ColumnData::Int(v) | ColumnData::Duration(v) => {
            stmt.bind_int64(idx, v[row]).map_err(map_sqlite_err)
        }
        ColumnData::Bool(v) => stmt
            .bind_int64(idx, i64::from(v[row] != 0))
            .map_err(map_sqlite_err),
        ColumnData::Float(v) => stmt
            .bind_double(idx, f64::from_bits(v[row]))
            .map_err(map_sqlite_err),
        ColumnData::Decimal(v) => stmt
            .bind_text(idx, &format_decimal_canonical(v[row]))
            .map_err(map_sqlite_err),
        ColumnData::Text { .. } => {
            let s = col.data.text_at(row).unwrap_or("");
            stmt.bind_text(idx, s).map_err(map_sqlite_err)
        }
        ColumnData::Bytes { .. } => {
            let b = col.data.bytes_at(row).unwrap_or(&[]);
            stmt.bind_blob(idx, b).map_err(map_sqlite_err)
        }
        ColumnData::Date(v) => stmt
            .bind_text(idx, &format_date_iso(v[row]))
            .map_err(map_sqlite_err),
        ColumnData::Timestamp(v) => stmt
            .bind_text(idx, &format_timestamp_iso(v[row]))
            .map_err(map_sqlite_err),
    }
}
