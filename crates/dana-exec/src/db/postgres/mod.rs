#![forbid(unsafe_code)]

pub mod auth;
pub mod catalog;
pub mod codec;
mod codec_text;
pub mod upsert;
pub mod wire;

pub use catalog::{PgClusterId, PgIntrospectedColumn, PgIntrospectedTable, PgTableIdentity};

use crate::db::{PostgresUri, SqlParam, quote_pg_table_ref, quote_sql_ident};
use crate::formats::ExactKeySet;
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::stream::{IntoPushFlow, PushFlow};
use auth::complete_auth;
use codec::{decode_pg_cell, encode_pg_param, oid_compatible_with_base, pg_binary_supported};
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::ir::{Base, Payload, ScalarTy, Source, Value};
use dana_core::oracle::scalar::eval_expr;
use wire::{
    PgFieldDesc, PgWire, append_tagged, parse_command_complete_rows, parse_data_row,
    parse_error_response_sanitized, parse_param_description, parse_param_status,
    parse_row_description, parse_single_cstr, push_cstr,
};

#[derive(Debug)]
pub struct PostgresClient {
    wire: PgWire,
    cluster_id: PgClusterId,
}

impl PostgresClient {
    pub fn connect(uri: &PostgresUri) -> Result<Self, String> {
        let mut wire = PgWire::connect(uri)?;
        wire.send_startup(uri)?;
        complete_auth(&mut wire, uri)?;
        wire.set_query_io_timeout(uri)?;
        let mut client = Self {
            wire,
            cluster_id: PgClusterId::Unknown,
        };
        if let Some(ref sp) = uri.search_path {
            let mut parts = Vec::new();
            for raw_seg in sp.split(',') {
                let seg = raw_seg.trim();
                if seg.is_empty() {
                    return Err("empty schema entry in PostgreSQL search_path".into());
                }
                parts.push(quote_sql_ident(seg)?);
            }
            if parts.is_empty() {
                return Err("empty search_path in PostgreSQL URI".into());
            }
            let sql = format!("SET search_path TO {}", parts.join(", "));
            client.execute(&sql, &[])?;
        }
        Ok(client)
    }

    pub fn init_cluster_id(&mut self) {
        let mut found: Option<String> = None;
        let sql = "SELECT system_identifier::text FROM pg_catalog.pg_control_system()";
        if self
            .query_rows_text(sql, &[], |_, cells| {
                if let Some(Some(bytes)) = cells.first()
                    && let Ok(s) = std::str::from_utf8(bytes)
                    && !s.is_empty()
                {
                    found = Some(s.to_owned());
                }
                Ok(())
            })
            .is_ok()
            && let Some(id) = found
        {
            self.cluster_id = PgClusterId::SystemIdentifier(id);
        }
    }

    #[must_use]
    pub fn cluster_id(&self) -> &PgClusterId {
        &self.cluster_id
    }

    #[must_use]
    pub fn is_tls(&self) -> bool {
        self.wire.in_tls
    }

    #[must_use]
    pub fn server_param(&self, key: &str) -> Option<&str> {
        self.wire.server_params.get(key).map(String::as_str)
    }

    pub fn execute(&mut self, sql: &str, params: &[SqlParam]) -> Result<u64, String> {
        let (_, affected) = self.run_extended_query(sql, params, None, |_, _| Ok(()))?;
        Ok(affected)
    }

    pub fn query_rows_text<F>(
        &mut self,
        sql: &str,
        params: &[SqlParam],
        on_row: F,
    ) -> Result<Vec<PgFieldDesc>, String>
    where
        F: FnMut(&[PgFieldDesc], &[Option<&[u8]>]) -> Result<(), String>,
    {
        let (fields, _) = self.run_extended_query(sql, params, None, on_row)?;
        Ok(fields)
    }

    pub fn query_batches(
        &mut self,
        sql: &str,
        params: &[SqlParam],
        col_tys: &[ScalarTy],
        on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut bb = BatchBuilder::new(col_tys.to_vec(), DEFAULT_BATCH_SIZE);
        let mut row_payloads = vec![Payload::None; col_tys.len()];
        let mut checked = false;

        let (fields, _) =
            self.run_extended_query(sql, params, Some(col_tys), |fields, raw_cells| {
                if !checked {
                    validate_pg_result_schema(fields, col_tys)?;
                    checked = true;
                }
                if raw_cells.len() != col_tys.len() {
                    return Err("PostgreSQL DataRow column count mismatch".into());
                }
                for (ci, ((field, raw), &ty)) in
                    fields.iter().zip(raw_cells).zip(col_tys).enumerate()
                {
                    let p =
                        decode_pg_cell(field.type_oid, field.format_code, *raw, &field.name, ty)?;
                    if !Value(ty, p.clone()).valid() {
                        return Err(format!(
                            "PostgreSQL column '{}' value out of Dana domain",
                            field.name
                        ));
                    }
                    row_payloads[ci] = p;
                }
                bb.push_payloads(&row_payloads);
                if bb.is_full()
                    && let Some(batch) = bb.flush()
                {
                    on_batch(batch)?;
                }
                Ok(())
            })?;

        if !checked {
            validate_pg_result_schema(&fields, col_tys)?;
        }
        if let Some(batch) = bb.flush() {
            on_batch(batch)?;
        }
        Ok(())
    }

    pub(crate) fn run_extended_query<F>(
        &mut self,
        sql: &str,
        params: &[SqlParam],
        expected_tys: Option<&[ScalarTy]>,
        on_row: F,
    ) -> Result<(Vec<PgFieldDesc>, u64), String>
    where
        F: FnMut(&[PgFieldDesc], &[Option<&[u8]>]) -> Result<(), String>,
    {
        if !self.wire.usable {
            return Err("PostgreSQL connection is unusable after previous failure".into());
        }
        let mut wire_buf = Vec::new();
        {
            let mut p = Vec::with_capacity(sql.len() + 4);
            p.push(0);
            push_cstr(&mut p, sql)?;
            p.extend_from_slice(&0i16.to_be_bytes());
            append_tagged(&mut wire_buf, b'P', &p)?;
        }
        let need_describe = expected_tys.is_some()
            || params
                .iter()
                .any(|p| matches!(p, SqlParam::Duration(_) | SqlParam::Timestamp(_)));
        let (param_oids, result_formats) = if need_describe {
            append_tagged(&mut wire_buf, b'D', &[b'S', 0])?;
            append_tagged(&mut wire_buf, b'S', &[])?;
            let (fields, param_oids, _) = self.exchange_query(&wire_buf, |_, _| Ok(()))?;
            wire_buf.clear();
            let formats = if let Some(tys) = expected_tys {
                validate_pg_result_schema(&fields, tys)?;
                fields
                    .iter()
                    .zip(tys)
                    .map(|(f, ty)| i16::from(pg_binary_supported(f.type_oid, ty.base)))
                    .collect()
            } else {
                Vec::new()
            };
            (param_oids, formats)
        } else {
            (Vec::new(), Vec::new())
        };

        {
            let mut b = Vec::new();
            b.push(0);
            b.push(0);
            let n_params = i16::try_from(params.len())
                .map_err(|_| "too many SQL parameters (> i16::MAX)".to_owned())?;
            b.extend_from_slice(&n_params.to_be_bytes());
            let mut encoded = Vec::with_capacity(params.len());
            for (idx, param) in params.iter().enumerate() {
                let p_oid = param_oids.get(idx).copied().unwrap_or(0);
                let (fmt, val) = encode_pg_param(param, p_oid);
                b.extend_from_slice(&fmt.to_be_bytes());
                encoded.push(val);
            }
            b.extend_from_slice(&n_params.to_be_bytes());
            for val in encoded {
                match val {
                    None => b.extend_from_slice(&(-1i32).to_be_bytes()),
                    Some(bytes) => {
                        let len = i32::try_from(bytes.len())
                            .map_err(|_| "SQL parameter payload exceeds i32::MAX".to_owned())?;
                        b.extend_from_slice(&len.to_be_bytes());
                        b.extend_from_slice(&bytes);
                    }
                }
            }
            let fmt_count = i16::try_from(result_formats.len())
                .map_err(|_| "too many result columns".to_owned())?;
            b.extend_from_slice(&fmt_count.to_be_bytes());
            for fmt in result_formats {
                b.extend_from_slice(&fmt.to_be_bytes());
            }
            append_tagged(&mut wire_buf, b'B', &b)?;
        }
        append_tagged(&mut wire_buf, b'D', &[b'P', 0])?;
        {
            let mut e = Vec::with_capacity(5);
            e.push(0);
            e.extend_from_slice(&0i32.to_be_bytes());
            append_tagged(&mut wire_buf, b'E', &e)?;
        }
        append_tagged(&mut wire_buf, b'S', &[])?;

        let (fields, _, affected) = self.exchange_query(&wire_buf, on_row)?;
        Ok((fields, affected))
    }

    fn exchange_query<F>(
        &mut self,
        wire_bytes: &[u8],
        mut on_row: F,
    ) -> Result<(Vec<PgFieldDesc>, Vec<u32>, u64), String>
    where
        F: FnMut(&[PgFieldDesc], &[Option<&[u8]>]) -> Result<(), String>,
    {
        self.wire
            .write_all_flush(wire_bytes)
            .inspect_err(|_| self.wire.cancel_if_timed_out())?;

        let mut fields: Vec<PgFieldDesc> = Vec::new();
        let mut param_oids: Vec<u32> = Vec::new();
        let mut affected: u64 = 0;
        let mut deferred_err: Option<String> = None;

        loop {
            let (tag, body) = self
                .wire
                .read_message()
                .inspect_err(|_| self.wire.cancel_if_timed_out())?;
            match tag {
                b'1' | b'2' | b'3' | b'n' | b'I' | b'N' | b'A' => {}
                b't' => match parse_param_description(&body) {
                    Ok(oids) => param_oids = oids,
                    Err(e) => {
                        self.wire.usable = false;
                        return Err(e);
                    }
                },
                b'S' => {
                    if let Some((k, v)) = parse_param_status(&body) {
                        self.wire.insert_server_param(k, v);
                    }
                }
                b'T' => match parse_row_description(&body) {
                    Ok(desc) => fields = desc,
                    Err(e) => {
                        self.wire.usable = false;
                        return Err(e);
                    }
                },
                b'D' => {
                    if deferred_err.is_none() {
                        let raw_cells = match parse_data_row(&body) {
                            Ok(cells) => cells,
                            Err(e) => {
                                self.wire.usable = false;
                                return Err(e);
                            }
                        };
                        if let Err(e) = on_row(&fields, &raw_cells) {
                            deferred_err = Some(e);
                        }
                    }
                }
                b'C' => {
                    let cmd_tag = parse_single_cstr(&body);
                    affected = parse_command_complete_rows(&cmd_tag);
                }
                b'E' => {
                    let msg = parse_error_response_sanitized(&body);
                    if deferred_err.is_none() {
                        deferred_err = Some(msg);
                    }
                }
                b'Z' => {
                    if body.len() != 1 || !matches!(body[0], b'I' | b'T' | b'E') {
                        self.wire.usable = false;
                        return Err("malformed PostgreSQL ReadyForQuery".into());
                    }
                    if let Some(e) = deferred_err {
                        return Err(e);
                    }
                    return Ok((fields, param_oids, affected));
                }
                other => {
                    self.wire.usable = false;
                    return Err(format!(
                        "unexpected PostgreSQL message tag '{}' ({other})",
                        other as char
                    ));
                }
            }
        }
    }
}

pub(crate) fn query_postgres_sql_group_in_tx(
    client: &mut PostgresClient,
    group: &crate::plan::SqlGroup,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<PushFlow, String>,
) -> Result<(), String> {
    let mut done = false;
    client.query_batches(
        &group.sql,
        &group.params,
        &group.sql_col_tys,
        &mut |batch| {
            let finalized = crate::plan::window_post::finalize_window_post_batch(
                batch,
                &group.post_ops,
                &group.out_col_tys,
            )?;
            if !done && on_batch(finalized)? == PushFlow::Done {
                done = true;
            }
            Ok(())
        },
    )
}

pub(crate) fn query_postgres_source_in_tx<R: IntoPushFlow>(
    client: &mut PostgresClient,
    table: &str,
    lock: &EntryLock,
    source: &Source,
    on_batch: &mut impl FnMut(ColumnBatch) -> Result<R, String>,
) -> Result<(), String> {
    let mut wrap =
        |b: ColumnBatch| -> Result<PushFlow, String> { Ok(on_batch(b)?.into_push_flow()) };
    scan_postgres_source_in_tx(client, table, Some(lock), source, Some(&mut wrap))
}

pub(crate) fn admit_postgres_source_in_tx(
    client: &mut PostgresClient,
    table: &str,
    source: &Source,
) -> Result<(), String> {
    scan_postgres_source_in_tx(client, table, None, source, None)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PgSqlAdmissionPlan {
    CatalogProven,
    SqlCheck(String),
    NeedsFullScan,
}

#[must_use]
pub fn pg_check_proves_float_finite(
    col: &str,
    checks: &std::collections::BTreeSet<String>,
) -> bool {
    let norm = |s: &str| {
        s.chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
            .to_ascii_lowercase()
    };
    let bare = col.to_ascii_lowercase();
    let quoted = format!("\"{}\"", col.replace('"', "\"\"").to_ascii_lowercase());
    let has_col = |n: &str| n.contains(&format!("({bare}")) || n.contains(&format!("({quoted}"));
    checks.iter().any(|def| {
        let n = norm(def);
        has_col(&n)
            && n.contains("<>'nan'")
            && n.contains("<>'infinity'")
            && n.contains("<>'-infinity'")
            && !n.contains("or(")
            && !n.contains(")or")
    })
}

pub fn plan_pg_sql_admission(
    table: &str,
    lock: &EntryLock,
    identity: &PgTableIdentity,
    source: &Source,
) -> Result<PgSqlAdmissionPlan, String> {
    for col in &source.columns {
        if col.predicate.is_some() {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
    }
    for key in &source.keys {
        let raw_cols: std::collections::BTreeSet<&str> = key
            .iter()
            .filter_map(|name| {
                source
                    .columns
                    .iter()
                    .find(|c| c.name == *name)
                    .map(|c| c.raw.as_str())
            })
            .collect();
        if raw_cols.len() != key.len() {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
        let covered = lock
            .keys
            .iter()
            .any(|lk| lk.iter().all(|c| raw_cols.contains(c.as_str())));
        if !covered {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
    }

    let mut bad_preds = Vec::new();
    for col in &source.columns {
        let Some(col_lock) = lock.col(&col.raw) else {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        };
        let q = quote_sql_ident(&col.raw)?;
        let domain_pred = match col_lock.native_type {
            NativeType::Bigint
            | NativeType::Integer
            | NativeType::Smallint
            | NativeType::Boolean
            | NativeType::Text
            | NativeType::TextSized(_)
            | NativeType::Uuid
            | NativeType::Bytea => None,
            NativeType::DurationUs => {
                if identity.interval_cols.contains(&col.raw) {
                    return Ok(PgSqlAdmissionPlan::NeedsFullScan);
                }
                None
            }
            NativeType::Double | NativeType::Real => {
                if pg_check_proves_float_finite(&col.raw, &identity.validated_checks) {
                    None
                } else {
                    Some(format!(
                        "({q} IS NOT NULL AND ({q}::float8 = 'NaN'::float8 OR {q}::float8 = 'Infinity'::float8 OR {q}::float8 = '-Infinity'::float8))"
                    ))
                }
            }
            NativeType::Numeric | NativeType::NumericSized { .. } => Some(format!(
                "(CASE WHEN {q} IS NULL THEN FALSE WHEN {q} = 'NaN'::numeric OR {q} = 'Infinity'::numeric OR {q} = '-Infinity'::numeric THEN TRUE ELSE {q} <> trunc({q}, 18) OR abs({q}) > 170141183460469231731.687303715884105727::numeric END)"
            )),
            NativeType::Date => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::date OR {q} = '-infinity'::date OR {q} < DATE '0001-01-01' OR {q} > DATE '9999-12-31'))"
            )),
            NativeType::Timestamptz | NativeType::TimestamptzSized(_) => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::timestamptz OR {q} = '-infinity'::timestamptz OR {q} < TIMESTAMPTZ '0001-01-01 00:00:00+00' OR {q} > TIMESTAMPTZ '9999-12-31 23:59:59.999999+00'))"
            )),
            NativeType::Timestamp | NativeType::TimestampSized(_) => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::timestamp OR {q} = '-infinity'::timestamp OR {q} < TIMESTAMP '0001-01-01 00:00:00' OR {q} > TIMESTAMP '9999-12-31 23:59:59.999999'))"
            )),
            NativeType::Blob => return Ok(PgSqlAdmissionPlan::NeedsFullScan),
        };
        if let Some(pred) = domain_pred {
            bad_preds.push(pred);
        }
    }

    if bad_preds.is_empty() {
        return Ok(PgSqlAdmissionPlan::CatalogProven);
    }
    let quoted_table = quote_pg_table_ref(table)?;
    Ok(PgSqlAdmissionPlan::SqlCheck(format!(
        "SELECT 1 FROM {quoted_table} WHERE {} LIMIT 1",
        bad_preds.join(" OR ")
    )))
}

pub(crate) fn admit_postgres_source_fast_in_tx(
    client: &mut PostgresClient,
    table: &str,
    lock: &EntryLock,
    identity: &PgTableIdentity,
    source: &Source,
) -> Result<(), String> {
    match plan_pg_sql_admission(table, lock, identity, source)? {
        PgSqlAdmissionPlan::CatalogProven => Ok(()),
        PgSqlAdmissionPlan::SqlCheck(sql) => {
            let mut found_bad = false;
            client.query_rows_text(&sql, &[], |_, _| {
                found_bad = true;
                Ok(())
            })?;
            if found_bad {
                return Err(format!(
                    "PostgreSQL source '{table}' contains value out of Dana domain"
                ));
            }
            Ok(())
        }
        PgSqlAdmissionPlan::NeedsFullScan => admit_postgres_source_in_tx(client, table, source),
    }
}

fn scan_postgres_source_in_tx(
    client: &mut PostgresClient,
    table: &str,
    lock: Option<&EntryLock>,
    source: &Source,
    mut on_batch: Option<&mut dyn FnMut(ColumnBatch) -> Result<PushFlow, String>>,
) -> Result<(), String> {
    let emit = on_batch.is_some();
    let quoted_table = quote_pg_table_ref(table)?;
    let select_cols: Vec<String> = source
        .columns
        .iter()
        .map(|c| quote_sql_ident(&c.raw))
        .collect::<Result<Vec<_>, _>>()?;

    let sql = if emit {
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

        let order_parts: Vec<String> = key_col_indices
            .iter()
            .map(|&ci| {
                let col = &source.columns[ci];
                let q = quote_sql_ident(&col.raw)?;
                let is_uuid = lock
                    .and_then(|lk| lk.col(&col.raw))
                    .is_some_and(|c| c.native_type == NativeType::Uuid);
                if col.ty.base == Base::Text && !is_uuid {
                    Ok(format!("{q} COLLATE \"C\" ASC NULLS LAST"))
                } else {
                    Ok(format!("{q} ASC NULLS LAST"))
                }
            })
            .collect::<Result<Vec<_>, String>>()?;

        if order_parts.is_empty() {
            format!("SELECT {} FROM {quoted_table}", select_cols.join(", "))
        } else {
            format!(
                "SELECT {} FROM {quoted_table} ORDER BY {}",
                select_cols.join(", "),
                order_parts.join(", ")
            )
        }
    } else {
        format!("SELECT {} FROM {quoted_table}", select_cols.join(", "))
    };

    let tys: Vec<ScalarTy> = source.columns.iter().map(|c| c.ty).collect();
    let all_key_indices: Vec<Vec<usize>> = source
        .keys
        .iter()
        .map(|k| {
            k.iter()
                .filter_map(|name| source.columns.iter().position(|c| c.name == *name))
                .collect()
        })
        .collect();
    let mut seen_keys: Vec<ExactKeySet> =
        (0..source.keys.len()).map(|_| ExactKeySet::new()).collect();
    let mut row_vals: Vec<Value> = source
        .columns
        .iter()
        .map(|c| Value(c.ty, Payload::None))
        .collect();
    let mut row_payloads = vec![Payload::None; source.columns.len()];
    let mut bb = emit.then(|| BatchBuilder::new(tys.clone(), DEFAULT_BATCH_SIZE));
    let mut checked = false;
    let mut stopped = false;

    let (fields, _) = client.run_extended_query(&sql, &[], Some(&tys), |fields, raw_cells| {
        if stopped {
            return Ok(());
        }
        if !checked {
            validate_pg_result_schema(fields, &tys)?;
            checked = true;
        }
        if raw_cells.len() != source.columns.len() {
            return Err("PostgreSQL DataRow column count mismatch".into());
        }
        for (ci, ((field, raw), col)) in fields
            .iter()
            .zip(raw_cells)
            .zip(&source.columns)
            .enumerate()
        {
            let payload =
                decode_pg_cell(field.type_oid, field.format_code, *raw, &col.raw, col.ty)?;
            row_vals[ci].1 = payload.clone();
            if !row_vals[ci].valid() {
                return Err(format!(
                    "PostgreSQL column '{table}.{}' value out of Dana domain",
                    col.raw
                ));
            }
            row_payloads[ci] = payload;
        }
        for col in &source.columns {
            if let Some(cond) = &col.predicate {
                let res = eval_expr(cond, &source.ty.1.fields, &row_vals).map_err(|code| {
                    format!(
                        "PostgreSQL constraint evaluation failed on '{table}': {}",
                        dana_core::ir::Wire::render(&code)
                    )
                })?;
                if res.1 != Payload::Bool(true) {
                    return Err(format!(
                        "PostgreSQL source '{table}' violated schema constraint on '{}'",
                        col.name
                    ));
                }
            }
        }
        for (ki, idxs) in all_key_indices.iter().enumerate() {
            if !seen_keys[ki].insert_payloads(idxs.iter().map(|&ci| &row_payloads[ci])) {
                return Err(format!("duplicate key in PostgreSQL source '{table}'"));
            }
        }
        if let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch.as_deref_mut()) {
            builder.push_payloads(&row_payloads);
            if builder.is_full()
                && let Some(batch) = builder.flush()
                && emit_fn(batch)? == PushFlow::Done
            {
                stopped = true;
            }
        }
        Ok(())
    })?;

    if !checked {
        validate_pg_result_schema(&fields, &tys)?;
    }
    if !stopped
        && let (Some(builder), Some(emit_fn)) = (bb.as_mut(), on_batch)
        && let Some(batch) = builder.flush()
    {
        let _ = emit_fn(batch)?;
    }
    Ok(())
}

pub(crate) fn validate_pg_result_schema(
    fields: &[PgFieldDesc],
    expected: &[ScalarTy],
) -> Result<(), String> {
    if fields.len() != expected.len() {
        return Err(format!(
            "PostgreSQL query returned {} columns, expected {}",
            fields.len(),
            expected.len()
        ));
    }
    for (field, ty) in fields.iter().zip(expected) {
        if !oid_compatible_with_base(field.type_oid, ty.base) {
            return Err(format!(
                "PostgreSQL column '{}' OID {} incompatible with Dana type {:?}",
                field.name, field.type_oid, ty.base
            ));
        }
    }
    Ok(())
}
