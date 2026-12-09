#![forbid(unsafe_code)]

use super::quote_sql_ident;
use crate::ffi::{
    SQLITE_AUTH, SqliteConn, SqliteFfiError, SqliteOpenMode, SqliteStmt, SqliteValueType,
    StepResult,
};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::formats::{
    ExactKeySet, format_date_iso, format_decimal_canonical, format_timestamp_iso,
    parse_decimal_strict,
};
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch, ColumnData, DEFAULT_BATCH_SIZE};
use dana_core::frontend::literal::{parse_date, parse_timestamp};
use dana_core::host::lock::{DbEngine, EntryLock, NativeType};
use dana_core::ir::{Base, Field, Payload, ScalarTy, Source, Value};
use dana_core::oracle::scalar::{compare, eval_expr};
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Debug)]
struct LiveColInfo {
    name: String,
    declared_type: String,
    notnull: bool,
    pk: i64,
    hidden: i64,
}

pub(crate) fn map_sqlite_err(e: SqliteFfiError) -> String {
    if e.code == SQLITE_AUTH {
        "statement not permitted on read-only SQLite connection".to_owned()
    } else {
        e.to_string()
    }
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
        | NativeType::NumericSized { .. }
        | NativeType::TimestamptzSized(_) => false,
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
    {
        let mut stmt = conn
            .prepare("SELECT 1 FROM main.sqlite_master WHERE type = 'table' AND name = ? LIMIT 1")
            .map_err(map_sqlite_err)?;
        stmt.bind_text(1, table).map_err(map_sqlite_err)?;
        if stmt.step().map_err(map_sqlite_err)? != StepResult::Row {
            return Err(format!(
                "SQLite schema drift: table '{table}' does not exist"
            ));
        }
    }

    let quoted_table = quote_sql_ident(table)?;
    let mut live_cols = Vec::new();
    {
        let pragma = format!("PRAGMA main.table_xinfo({quoted_table})");
        let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
        while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
            let name = stmt.column_text(1).map_err(map_sqlite_err)?;
            let declared_type = stmt.column_text(2).map_err(map_sqlite_err)?;
            let notnull = stmt.column_int64(3) != 0;
            let pk = stmt.column_int64(5);
            let hidden = stmt.column_int64(6);
            if hidden != 0 {
                return Err(format!(
                    "SQLite schema drift: hidden/generated column '{name}' in '{table}' is unsupported"
                ));
            }
            live_cols.push(LiveColInfo {
                name,
                declared_type,
                notnull,
                pk,
                hidden,
            });
        }
    }

    if live_cols.len() != lock.columns.len() {
        return Err(format!(
            "SQLite schema drift on '{table}': expected {} columns, found {}",
            lock.columns.len(),
            live_cols.len()
        ));
    }

    for (live, lk) in live_cols.iter().zip(&lock.columns) {
        let _ = live.hidden;
        if live.name != lk.name {
            return Err(format!(
                "SQLite schema drift on '{table}': expected column '{}', found '{}'",
                lk.name, live.name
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

    if !lock.keys.is_empty() {
        let mut unique_sets: Vec<BTreeSet<String>> = Vec::new();
        let pk_cols: BTreeSet<String> = live_cols
            .iter()
            .filter(|c| c.pk > 0)
            .map(|c| c.name.clone())
            .collect();
        if !pk_cols.is_empty() {
            unique_sets.push(pk_cols);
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
            let mut cols = BTreeSet::new();
            let mut valid = true;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let cid = stmt.column_int64(1);
                if cid < 0 {
                    valid = false;
                    break;
                }
                let col_name = stmt.column_text(2).map_err(map_sqlite_err)?;
                cols.insert(col_name);
            }
            if valid && !cols.is_empty() {
                unique_sets.push(cols);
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
    }

    Ok(())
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
    let conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;

    let res = read_sqlite_snapshot(&conn, table, lock, source, on_batch);
    let _ = conn.set_read_authorizer(false);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

fn read_sqlite_snapshot(
    conn: &SqliteConn,
    table: &str,
    lock: &EntryLock,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    verify_sqlite_table_lock(conn, table, lock)?;
    conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
    query_sqlite_source_in_tx(conn, table, source, on_batch)
}

pub(crate) fn query_sqlite_source_in_tx(
    conn: &SqliteConn,
    table: &str,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
) -> Result<(), String> {
    scan_sqlite_source_in_tx(conn, table, source, Some(on_batch))
}

pub(crate) fn admit_sqlite_source_in_tx(
    conn: &SqliteConn,
    table: &str,
    source: &Source,
) -> Result<(), String> {
    scan_sqlite_source_in_tx(conn, table, source, None)
}

fn scan_sqlite_source_in_tx(
    conn: &SqliteConn,
    table: &str,
    source: &Source,
    mut on_batch: Option<&mut dyn FnMut(ColumnBatch) -> Result<(), String>>,
) -> Result<(), String> {
    let emit = on_batch.is_some();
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
    let mut row_vals: Vec<Value> = source
        .columns
        .iter()
        .map(|c| Value(c.ty, Payload::None))
        .collect();
    let mut row_payloads = vec![Payload::None; source.columns.len()];
    let mut seen_keys: Vec<ExactKeySet> =
        (0..source.keys.len()).map(|_| ExactKeySet::new()).collect();
    let all_key_indices: Vec<Vec<usize>> = source
        .keys
        .iter()
        .map(|k| {
            k.iter()
                .filter_map(|name| source.columns.iter().position(|c| c.name == *name))
                .collect()
        })
        .collect();

    let mut collected_for_sort: Option<Vec<Vec<Value>>> = (emit && !can_sql_order).then(Vec::new);

    while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
        for (ci, col) in source.columns.iter().enumerate() {
            let payload = decode_sqlite_cell(&stmt, ci, &col.raw, col.ty)?;
            row_vals[ci].1 = payload.clone();
            if !row_vals[ci].valid() {
                return Err(format!(
                    "SQLite column '{table}.{}' value out of Dana domain",
                    col.raw
                ));
            }
            row_payloads[ci] = payload;
        }
        for col in &source.columns {
            if let Some(cond) = &col.predicate {
                let res = eval_expr(cond, &source.ty.1.fields, &row_vals).map_err(|code| {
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
        for (ki, idxs) in all_key_indices.iter().enumerate() {
            if !seen_keys[ki].insert_payloads(idxs.iter().map(|&ci| &row_payloads[ci])) {
                return Err(format!("duplicate key in SQLite source '{table}'"));
            }
        }

        if let Some(all_rows) = collected_for_sort.as_mut() {
            all_rows.push(row_vals.clone());
        } else if let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch.as_deref_mut()) {
            builder.push_payloads(&row_payloads);
            if builder.is_full()
                && let Some(batch) = builder.flush()
            {
                emit_fn(batch)?;
            }
        }
    }

    if let (Some(mut all_rows), Some(builder), Some(emit_fn)) =
        (collected_for_sort, bb.as_mut(), on_batch.as_deref_mut())
    {
        all_rows.sort_by(|a, b| {
            for &ci in &key_col_indices {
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
            if let Some(batch) = builder.flush() {
                emit_fn(batch)?;
            }
        }
    } else if let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch)
        && let Some(batch) = builder.flush()
    {
        emit_fn(batch)?;
    }

    Ok(())
}

pub(crate) fn decode_sqlite_cell(
    stmt: &SqliteStmt<'_>,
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
                v => Err(format!(
                    "SQLite column '{col_name}' expected 0/1 for Bool, got {v}"
                )),
            },
            other => Err(format!(
                "SQLite column '{col_name}' expected INTEGER 0/1 for Bool, got {other:?}"
            )),
        },
        Base::Float => match storage {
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
                        "SQLite integer {i} in Float column '{col_name}' is not exact in binary64"
                    ));
                }
                Ok(Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
            }
            other => Err(format!(
                "SQLite column '{col_name}' expected REAL for Float, got {other:?}"
            )),
        },
        Base::Decimal => match storage {
            SqliteValueType::Text => {
                let s = stmt.column_text(col_idx).map_err(map_sqlite_err)?;
                parse_decimal_strict(&s).map(Payload::Decimal).map_err(|_| {
                    format!("SQLite column '{col_name}' contains invalid decimal text")
                })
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
        },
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
            SqliteValueType::Blob => Ok(Payload::Bytes(stmt.column_blob(col_idx))),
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
    stmt: SqliteStmt<'static>,
    fields: Vec<Field>,
    key_indices: Vec<usize>,
    seen_keys: ExactKeySet,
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
        let (resolved, _) = resolve_host_sqlite_path(db_path)?;
        let conn = SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadWrite)
            .map_err(map_sqlite_err)?;
        conn.execute_batch("BEGIN IMMEDIATE;")
            .map_err(map_sqlite_err)?;
        if let Err(e) = verify_sqlite_table_lock(&conn, table, lock) {
            let _ = conn.execute_batch("ROLLBACK;");
            return Err(e);
        }

        let key_indices: Vec<usize> = keys
            .iter()
            .map(|k| {
                fields
                    .iter()
                    .position(|f| f.name == *k)
                    .ok_or_else(|| format!("db_upsert key '{k}' missing from sink input"))
            })
            .collect::<Result<Vec<_>, _>>()?;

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

        let upsert_sql = if update_cols.is_empty() {
            format!(
                "INSERT INTO {quoted_table} ({}) VALUES ({placeholders}) ON CONFLICT({}) DO NOTHING",
                quoted_cols.join(", "),
                quoted_keys.join(", ")
            )
        } else {
            format!(
                "INSERT INTO {quoted_table} ({}) VALUES ({placeholders}) ON CONFLICT({}) DO UPDATE SET {}",
                quoted_cols.join(", "),
                quoted_keys.join(", "),
                update_cols.join(", ")
            )
        };

        let stmt = conn.prepare_owned(&upsert_sql).map_err(map_sqlite_err)?;
        Ok(Self {
            stmt,
            fields: fields.to_vec(),
            key_indices,
            seen_keys: ExactKeySet::new(),
            committed: false,
        })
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
        let stmt = &mut self.stmt;
        for row in 0..batch.len {
            if !self
                .seen_keys
                .insert_batch_row(&batch.cols, &self.key_indices, row)
            {
                return Err("duplicate key in db_upsert input".into());
            }

            stmt.reset().map_err(map_sqlite_err)?;
            stmt.clear_bindings().map_err(map_sqlite_err)?;
            for (ci, (col, _field)) in batch.cols.iter().zip(&self.fields).enumerate() {
                let idx =
                    i32::try_from(ci + 1).map_err(|_| "SQL parameter index overflow".to_owned())?;
                bind_col_cell(stmt, idx, col, row)?;
            }
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {}
        }
        Ok(())
    }

    pub fn commit(mut self) -> Result<(), String> {
        self.stmt
            .connection()
            .execute_batch("COMMIT;")
            .map_err(map_sqlite_err)?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for SqliteUpsertTx {
    fn drop(&mut self) {
        if !self.committed {
            let _ = self.stmt.connection().execute_batch("ROLLBACK;");
        }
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
