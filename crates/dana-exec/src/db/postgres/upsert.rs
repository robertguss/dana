#![forbid(unsafe_code)]

use crate::db::postgres::PostgresClient;
use crate::db::{PostgresUri, SqlParam, quote_pg_table_ref, quote_sql_ident};
use crate::formats::ExactKeySet;
use crate::vm::batch::{Column, ColumnBatch, ColumnData};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget};
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::ir::Field;
use std::collections::BTreeSet;
use std::fmt::Write as _;

pub struct PostgresUpsertTx {
    client: Box<PostgresClient>,
    quoted_table: String,
    quoted_cols: Vec<String>,
    col_casts: Vec<&'static str>,
    quoted_keys: Vec<String>,
    update_clause: Option<String>,
    fields: Vec<Field>,
    key_indices: Vec<usize>,
    seen_keys: ExactKeySet,
    mem: Option<MemoryReservation>,
    committed: bool,
}

impl PostgresUpsertTx {
    pub fn begin(
        uri: &PostgresUri,
        table: &str,
        lock: &EntryLock,
        fields: &[Field],
        keys: &[String],
    ) -> Result<Self, String> {
        if fields.is_empty() {
            return Err("cannot upsert table with zero columns".into());
        }
        if fields.len() > i16::MAX as usize {
            return Err("cannot upsert table with more than i16::MAX columns".into());
        }
        if keys.is_empty() {
            return Err("db_upsert requires at least one key column".into());
        }
        let mut seen_fields = BTreeSet::new();
        let mut col_casts = Vec::with_capacity(fields.len());
        for f in fields {
            if !seen_fields.insert(&f.name) {
                return Err(format!("duplicate column '{}' in db_upsert", f.name));
            }
            let target = lock.col(&f.name).ok_or_else(|| {
                format!("db_upsert column '{}' is missing from schema.lock", f.name)
            })?;
            if target.native_type.narrows_postgres_write() {
                return Err(format!(
                    "PostgreSQL db_upsert target '{table}.{}' cannot store the full Dana value domain",
                    f.name
                ));
            }
            col_casts.push(match target.native_type {
                NativeType::Timestamp | NativeType::TimestampSized(_) => "::timestamp",
                _ => "",
            });
        }
        let mut seen_key_names = BTreeSet::new();
        for k in keys {
            if !seen_key_names.insert(k) {
                return Err(format!("duplicate key column '{k}' in db_upsert"));
            }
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

        let quoted_table = quote_pg_table_ref(table)?;
        let quoted_cols: Vec<String> = fields
            .iter()
            .map(|f| quote_sql_ident(&f.name))
            .collect::<Result<Vec<_>, _>>()?;
        let quoted_keys: Vec<String> = keys
            .iter()
            .map(|k| quote_sql_ident(k))
            .collect::<Result<Vec<_>, _>>()?;
        let update_cols: Vec<String> = fields
            .iter()
            .filter(|f| !keys.contains(&f.name))
            .map(|f| {
                let q = quote_sql_ident(&f.name)?;
                Ok(format!("{q} = EXCLUDED.{q}"))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let update_clause = (!update_cols.is_empty()).then(|| update_cols.join(", "));

        let mut client = PostgresClient::connect(uri)?;
        client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ", &[])?;
        let write_cols: Vec<String> = fields.iter().map(|f| f.name.clone()).collect();
        if let Err(e) = client.verify_table_lock_for_upsert(table, lock, &write_cols) {
            let _ = client.execute("ROLLBACK", &[]);
            return Err(e);
        }

        Ok(Self {
            client: Box::new(client),
            quoted_table,
            quoted_cols,
            col_casts,
            quoted_keys,
            update_clause,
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
        }

        let ncols = self.fields.len();
        if batch.cols.len() != ncols {
            return Err(format!(
                "db_upsert batch column count mismatch: expected {ncols}, got {}",
                batch.cols.len()
            ));
        }
        let max_rows = (32_767 / ncols.max(1)).clamp(1, 512);
        let mut start = 0;
        while start < batch.len {
            let end = (start + max_rows).min(batch.len);
            let chunk_rows = end - start;
            let mut sql = format!(
                "INSERT INTO {} ({}) VALUES ",
                self.quoted_table,
                self.quoted_cols.join(", ")
            );
            let mut params = Vec::with_capacity(chunk_rows * ncols);
            let mut p_idx = 1usize;
            for r in start..end {
                if r > start {
                    sql.push_str(", ");
                }
                sql.push('(');
                for (ci, col) in batch.cols.iter().enumerate() {
                    if ci > 0 {
                        sql.push_str(", ");
                    }
                    let cast = self.col_casts[ci];
                    let _ = write!(sql, "${p_idx}{cast}");
                    p_idx += 1;
                    params.push(col_cell_to_param(col, r));
                }
                sql.push(')');
            }
            if let Some(ref set_clause) = self.update_clause {
                let _ = write!(
                    sql,
                    " ON CONFLICT ({}) DO UPDATE SET {set_clause}",
                    self.quoted_keys.join(", ")
                );
            } else {
                let _ = write!(
                    sql,
                    " ON CONFLICT ({}) DO NOTHING",
                    self.quoted_keys.join(", ")
                );
            }
            self.client.execute(&sql, &params)?;
            start = end;
        }
        Ok(())
    }

    pub fn commit(mut self) -> Result<(), String> {
        self.client.execute("COMMIT", &[])?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for PostgresUpsertTx {
    fn drop(&mut self) {
        if !self.committed {
            let _ = self.client.execute("ROLLBACK", &[]);
        }
    }
}

fn col_cell_to_param(col: &Column, row: usize) -> SqlParam {
    if !col.is_valid(row) {
        return SqlParam::Null;
    }
    match &col.data {
        ColumnData::Int(v) => SqlParam::Int(v[row]),
        ColumnData::Decimal(v) => SqlParam::Decimal(v[row]),
        ColumnData::Float(v) => SqlParam::Float(v[row]),
        ColumnData::Bool(v) => SqlParam::Bool(v[row] != 0),
        ColumnData::Text { .. } => SqlParam::Text(col.data.text_at(row).unwrap_or("").to_owned()),
        ColumnData::Bytes { .. } => SqlParam::Bytes(col.data.bytes_at(row).unwrap_or(&[]).to_vec()),
        ColumnData::Date(v) => SqlParam::Date(v[row]),
        ColumnData::Timestamp(v) => SqlParam::Timestamp(v[row]),
        ColumnData::Duration(v) => SqlParam::Duration(v[row]),
    }
}
