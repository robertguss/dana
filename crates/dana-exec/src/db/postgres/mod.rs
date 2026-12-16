#![forbid(unsafe_code)]

pub mod catalog;
pub mod codec;
mod codec_text;
pub mod tls;
pub mod upsert;

pub use catalog::{PgClusterId, PgIntrospectedColumn, PgIntrospectedTable, PgTableIdentity};

use crate::db::{
    PgChannelBinding, PostgresUri, SqlParam, SslMode, quote_pg_table_ref, quote_sql_ident,
};
use crate::formats::ExactKeySet;
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::stream::{IntoPushFlow, PushFlow};
use codec::{PgFieldDesc, decode_pg_cell, encode_pg_param, oid, oid_compatible_with_base};
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::host::sanitize_display;
use dana_core::ir::{Base, Payload, ScalarTy, Source, Value};
use dana_core::oracle::scalar::eval_expr;
use postgres::config::{ChannelBinding, SslMode as PgSslMode};
use postgres::fallible_iterator::FallibleIterator;
use postgres::types::private::BytesMut;
use postgres::types::{Format, FromSql, IsNull, ToSql, Type, to_sql_checked};
use postgres::{Client, Config, Error as PgError, NoTls};
use std::error::Error as StdError;
use std::fmt;
use std::time::Duration;

struct PgParamValue<'a>(&'a SqlParam);

impl fmt::Debug for PgParamValue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PgParamValue([REDACTED])")
    }
}

impl ToSql for PgParamValue<'_> {
    fn to_sql(
        &self,
        ty: &Type,
        out: &mut BytesMut,
    ) -> Result<IsNull, Box<dyn StdError + Sync + Send>> {
        let (_, encoded) = encode_pg_param(self.0, ty.oid());
        match encoded {
            None => Ok(IsNull::Yes),
            Some(bytes) => {
                out.extend_from_slice(&bytes);
                Ok(IsNull::No)
            }
        }
    }

    fn accepts(_ty: &Type) -> bool {
        true
    }

    fn encode_format(&self, ty: &Type) -> Format {
        let (fmt_code, _) = encode_pg_param(self.0, ty.oid());
        if fmt_code == 1 {
            Format::Binary
        } else {
            Format::Text
        }
    }

    to_sql_checked!();
}

struct PgRawBytes<'a>(&'a [u8]);

impl<'a> FromSql<'a> for PgRawBytes<'a> {
    fn from_sql(_ty: &Type, raw: &'a [u8]) -> Result<Self, Box<dyn StdError + Sync + Send>> {
        Ok(Self(raw))
    }

    fn accepts(_ty: &Type) -> bool {
        true
    }
}

fn sanitize_pg_error(err: PgError) -> String {
    if let Some(db) = err.as_db_error() {
        let safe_sev = match db.severity() {
            "ERROR" => Some("ERROR"),
            "FATAL" => Some("FATAL"),
            "PANIC" => Some("PANIC"),
            _ => None,
        };
        let raw_code = db.code().code();
        let safe_code = (raw_code.len() == 5
            && raw_code
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit()))
        .then_some(raw_code);
        return match (safe_sev, safe_code) {
            (Some(sev), Some(c)) => format!("PostgreSQL {sev} [SQLSTATE {}]", sanitize_display(c)),
            (Some(sev), None) => format!("PostgreSQL {sev}"),
            (None, Some(c)) => format!("PostgreSQL error [SQLSTATE {}]", sanitize_display(c)),
            (None, None) => "PostgreSQL database error".into(),
        };
    }
    let msg = err.to_string();
    if msg.contains("certificate")
        || msg.contains("TLS")
        || msg.contains("tls")
        || msg.contains("ssl")
    {
        format!("PostgreSQL TLS error: {}", sanitize_display(&msg))
    } else if err.is_closed() {
        "PostgreSQL connection closed".into()
    } else {
        format!("PostgreSQL client error: {}", sanitize_display(&msg))
    }
}

fn binary_cell_to_text(type_oid: u32, raw: Option<&[u8]>) -> Result<Option<Vec<u8>>, String> {
    let Some(bytes) = raw else {
        return Ok(None);
    };
    let text = match type_oid {
        oid::BOOL => match bytes {
            [0] => b"f".to_vec(),
            [1] => b"t".to_vec(),
            _ => return Err("invalid binary boolean in PostgreSQL row".into()),
        },
        oid::INT2 => {
            let arr: [u8; 2] = bytes
                .try_into()
                .map_err(|_| "invalid binary int2 in PostgreSQL row".to_owned())?;
            i16::from_be_bytes(arr).to_string().into_bytes()
        }
        oid::INT4 => {
            let arr: [u8; 4] = bytes
                .try_into()
                .map_err(|_| "invalid binary int4 in PostgreSQL row".to_owned())?;
            i32::from_be_bytes(arr).to_string().into_bytes()
        }
        oid::INT8 => {
            let arr: [u8; 8] = bytes
                .try_into()
                .map_err(|_| "invalid binary int8 in PostgreSQL row".to_owned())?;
            i64::from_be_bytes(arr).to_string().into_bytes()
        }
        oid::OID => {
            let arr: [u8; 4] = bytes
                .try_into()
                .map_err(|_| "invalid binary oid in PostgreSQL row".to_owned())?;
            u32::from_be_bytes(arr).to_string().into_bytes()
        }
        oid::TEXT | oid::VARCHAR | oid::BPCHAR | oid::CHAR | oid::NAME => bytes.to_vec(),
        _ => bytes.to_vec(),
    };
    Ok(Some(text))
}

pub struct PostgresClient {
    client: Client,
    cluster_id: PgClusterId,
    in_tls: bool,
}

impl fmt::Debug for PostgresClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PostgresClient")
            .field("cluster_id", &self.cluster_id)
            .field("in_tls", &self.in_tls)
            .finish_non_exhaustive()
    }
}

impl PostgresClient {
    pub fn connect(uri: &PostgresUri) -> Result<Self, String> {
        let mut cfg = Config::new();
        cfg.host(&uri.host);
        cfg.port(uri.port);
        cfg.user(&uri.user);
        cfg.dbname(&uri.database);
        cfg.application_name("dana");
        if let Some(ref pw) = uri.password {
            cfg.password(pw.as_bytes());
        }
        let mut opts = String::from("-c TimeZone=UTC -c client_encoding=UTF8");
        if let Some(secs) = uri.io_timeout_secs {
            let ms = secs.saturating_mul(1_000).min(i32::MAX as u64);
            opts.push_str(&format!(" -c statement_timeout={ms}"));
        }
        cfg.options(&opts);
        if let Some(secs) = uri.connect_timeout_secs {
            cfg.connect_timeout(Duration::from_secs(secs));
        }
        cfg.channel_binding(match uri.channel_binding {
            PgChannelBinding::Disable => ChannelBinding::Disable,
            PgChannelBinding::Prefer => ChannelBinding::Prefer,
            PgChannelBinding::Require => ChannelBinding::Require,
        });

        let (client, mut in_tls) = match uri.sslmode {
            SslMode::Disable => {
                cfg.ssl_mode(PgSslMode::Disable);
                let c = cfg.connect(NoTls).map_err(sanitize_pg_error)?;
                (c, false)
            }
            SslMode::Prefer => {
                cfg.ssl_mode(PgSslMode::Prefer);
                let connector = tls::build_pg_tls_connector(uri)?;
                let c = cfg.connect(connector).map_err(sanitize_pg_error)?;
                (c, true)
            }
            SslMode::Require | SslMode::VerifyCa | SslMode::VerifyFull => {
                cfg.ssl_mode(PgSslMode::Require);
                let connector = tls::build_pg_tls_connector(uri)?;
                let c = cfg.connect(connector).map_err(sanitize_pg_error)?;
                (c, true)
            }
        };

        let mut pg = Self {
            client,
            cluster_id: PgClusterId::Unknown,
            in_tls,
        };
        if uri.sslmode == SslMode::Prefer {
            let mut active = false;
            if pg
                .query_rows_text(
                    "SELECT COALESCE(ssl, false) FROM pg_catalog.pg_stat_ssl WHERE pid = pg_backend_pid()",
                    &[],
                    |_, cells| {
                        if let Some(Some(b)) = cells.first() {
                            active = matches!(*b, b"t" | b"true");
                        }
                        Ok(())
                    },
                )
                .is_ok()
            {
                in_tls = active;
                pg.in_tls = in_tls;
            }
        }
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
            pg.execute(&sql, &[])?;
        }
        Ok(pg)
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
        self.in_tls
    }

    #[must_use]
    pub fn server_param(&self, key: &str) -> Option<&str> {
        match key {
            "client_encoding" => Some("UTF8"),
            "TimeZone" => Some("UTC"),
            _ => None,
        }
    }

    pub fn execute(&mut self, sql: &str, params: &[SqlParam]) -> Result<u64, String> {
        if params.is_empty() {
            return self
                .client
                .execute_typed(sql, &[])
                .map_err(sanitize_pg_error);
        }
        let wrapped: Vec<PgParamValue<'_>> = params.iter().map(PgParamValue).collect();
        let refs: Vec<&(dyn ToSql + Sync)> =
            wrapped.iter().map(|p| p as &(dyn ToSql + Sync)).collect();
        self.client.execute(sql, &refs).map_err(sanitize_pg_error)
    }

    pub fn query_rows_text<F>(
        &mut self,
        sql: &str,
        params: &[SqlParam],
        mut on_row: F,
    ) -> Result<Vec<PgFieldDesc>, String>
    where
        F: FnMut(&[PgFieldDesc], &[Option<&[u8]>]) -> Result<(), String>,
    {
        let mut iter = if params.is_empty() {
            self.client
                .query_typed_raw(sql, std::iter::empty::<(PgParamValue<'_>, Type)>())
                .map_err(sanitize_pg_error)?
        } else {
            let wrapped: Vec<PgParamValue<'_>> = params.iter().map(PgParamValue).collect();
            self.client
                .query_raw(sql, wrapped)
                .map_err(sanitize_pg_error)?
        };
        let mut fields: Vec<PgFieldDesc> = Vec::new();
        while let Some(row) = iter.next().map_err(sanitize_pg_error)? {
            if fields.is_empty() {
                fields = row
                    .columns()
                    .iter()
                    .map(|c| PgFieldDesc {
                        name: c.name().to_owned(),
                        type_oid: c.type_().oid(),
                        format_code: 0,
                    })
                    .collect();
            }
            let mut owned: Vec<Option<Vec<u8>>> = Vec::with_capacity(fields.len());
            for (ci, field) in fields.iter().enumerate() {
                let raw: Option<PgRawBytes<'_>> = row.try_get(ci).map_err(sanitize_pg_error)?;
                owned.push(binary_cell_to_text(field.type_oid, raw.map(|b| b.0))?);
            }
            let refs: Vec<Option<&[u8]>> = owned.iter().map(|o| o.as_deref()).collect();
            on_row(&fields, &refs)?;
        }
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

        let mut iter = if params.is_empty() {
            self.client
                .query_typed_raw(sql, std::iter::empty::<(PgParamValue<'_>, Type)>())
                .map_err(sanitize_pg_error)?
        } else {
            let wrapped: Vec<PgParamValue<'_>> = params.iter().map(PgParamValue).collect();
            self.client
                .query_raw(sql, wrapped)
                .map_err(sanitize_pg_error)?
        };

        let mut fields: Vec<PgFieldDesc> = Vec::new();
        while let Some(row) = iter.next().map_err(sanitize_pg_error)? {
            if !checked {
                fields = row
                    .columns()
                    .iter()
                    .map(|c| PgFieldDesc {
                        name: c.name().to_owned(),
                        type_oid: c.type_().oid(),
                        format_code: 1,
                    })
                    .collect();
                validate_pg_result_schema(&fields, col_tys)?;
                checked = true;
            }
            for (ci, (field, &ty)) in fields.iter().zip(col_tys).enumerate() {
                let raw: Option<PgRawBytes<'_>> = row.try_get(ci).map_err(sanitize_pg_error)?;
                let p = decode_pg_cell(field.type_oid, 1, raw.map(|b| b.0), &field.name, ty)?;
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
        }

        if let Some(batch) = bb.flush() {
            on_batch(batch)?;
        }
        Ok(())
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
            | NativeType::Bpchar
            | NativeType::BpcharSized(_)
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

    let mut iter = client
        .client
        .query_typed_raw(&sql, std::iter::empty::<(PgParamValue<'_>, Type)>())
        .map_err(sanitize_pg_error)?;
    let mut fields: Vec<PgFieldDesc> = Vec::new();
    while let Some(row) = iter.next().map_err(sanitize_pg_error)? {
        if stopped {
            continue;
        }
        if !checked {
            fields = row
                .columns()
                .iter()
                .map(|c| PgFieldDesc {
                    name: c.name().to_owned(),
                    type_oid: c.type_().oid(),
                    format_code: 1,
                })
                .collect();
            validate_pg_result_schema(&fields, &tys)?;
            checked = true;
        }
        for (ci, (field, col)) in fields.iter().zip(&source.columns).enumerate() {
            let raw: Option<PgRawBytes<'_>> = row.try_get(ci).map_err(sanitize_pg_error)?;
            let payload = decode_pg_cell(field.type_oid, 1, raw.map(|b| b.0), &col.raw, col.ty)?;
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
