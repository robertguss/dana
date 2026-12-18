#![forbid(unsafe_code)]

pub mod compress;
pub mod csv;
pub mod csv_write;
pub mod fs_safe;
pub mod json_io;
pub mod parquet;

use crate::vm::batch::{BatchBuilder, Column, ColumnBatch, ColumnData};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget};
use crate::vm::stream::{IntoPushFlow, PushFlow};
use compress::CompressionKind;
use dana_core::frontend::literal::{
    parse_date, parse_decimal_lit, parse_duration, parse_int_lit, parse_timestamp,
};
use dana_core::ir::{
    Adapter, Base, Code, ExtraColumns, Parsed, Payload, ScalarTy, Source, Value, unhex,
};
use dana_core::oracle::scalar::{SCALE, display, eval_expr};
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileFormat {
    Csv,
    Tsv,
    Json,
    Jsonl,
    Parquet,
}

pub fn detect_file_format(path: &str) -> Result<(FileFormat, CompressionKind), String> {
    let lower = path.to_ascii_lowercase();
    let (inner, comp) = if let Some(s) = lower.strip_suffix(".gz") {
        (s, CompressionKind::Gzip)
    } else if let Some(s) = lower.strip_suffix(".zst") {
        (s, CompressionKind::Zstd)
    } else {
        (lower.as_str(), CompressionKind::Plain)
    };
    let fmt = match (inner, comp) {
        (s, _) if s.ends_with(".csv") => FileFormat::Csv,
        (s, _) if s.ends_with(".tsv") => FileFormat::Tsv,
        (s, CompressionKind::Plain) if s.ends_with(".json") => FileFormat::Json,
        (s, CompressionKind::Plain) if s.ends_with(".jsonl") => FileFormat::Jsonl,
        (s, CompressionKind::Plain) if s.ends_with(".parquet") => FileFormat::Parquet,
        _ => return Err(format!("unsupported file extension: '{path}'")),
    };
    Ok((fmt, comp))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowOutcome {
    Ok,
    Bad,
    Done,
}

pub struct StreamSinks<'a, FOk, FBad> {
    pub collect_ok: bool,
    pub collect_bad: bool,
    pub on_ok: &'a mut FOk,
    pub on_bad: &'a mut FBad,
}

#[derive(Default)]
pub struct ExactKeySet {
    set: HashSet<Box<[u8]>>,
    scratch: Vec<u8>,
}

impl ExactKeySet {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert_payloads<'a>(&mut self, payloads: impl Iterator<Item = &'a Payload>) -> bool {
        self.insert_payloads_tracked(payloads).is_some()
    }

    pub fn insert_payloads_tracked<'a>(
        &mut self,
        payloads: impl Iterator<Item = &'a Payload>,
    ) -> Option<usize> {
        self.scratch.clear();
        for p in payloads {
            encode_payload_key(p, &mut self.scratch);
        }
        self.commit_scratch_tracked()
    }

    pub fn insert_batch_row(&mut self, cols: &[Column], key_indices: &[usize], row: usize) -> bool {
        self.insert_batch_row_tracked(cols, key_indices, row)
            .is_some()
    }

    pub fn insert_batch_row_tracked(
        &mut self,
        cols: &[Column],
        key_indices: &[usize],
        row: usize,
    ) -> Option<usize> {
        self.scratch.clear();
        for &ci in key_indices {
            encode_col_key(&cols[ci], row, &mut self.scratch);
        }
        self.commit_scratch_tracked()
    }

    pub fn insert_raw_bytes(&mut self, key: &[u8]) -> Option<usize> {
        if self.set.contains(key) {
            return None;
        }
        let added = key.len() + 64;
        self.set.insert(key.into());
        Some(added)
    }

    fn commit_scratch_tracked(&mut self) -> Option<usize> {
        if self.set.contains(self.scratch.as_slice()) {
            return None;
        }
        let added = self.scratch.len() + 64;
        self.set.insert(self.scratch.as_slice().into());
        Some(added)
    }
}

pub struct AdmissionState<'a> {
    source: &'a Source,
    projected_cols: Option<Vec<usize>>,
    proj_buf: Vec<Payload>,
    key_indices: Vec<Vec<usize>>,
    seen_keys: Vec<ExactKeySet>,
    mem: Option<MemoryReservation>,
    ok_builder: BatchBuilder,
    bad_builder: BatchBuilder,
    collect_ok: bool,
    collect_bad: bool,
    eval_row: Vec<Value>,
}

impl<'a> AdmissionState<'a> {
    #[must_use]
    pub fn new(source: &'a Source, collect_ok: bool, collect_bad: bool, batch_size: usize) -> Self {
        Self::with_projection(source, None, collect_ok, collect_bad, batch_size)
    }

    #[must_use]
    pub fn with_projection(
        source: &'a Source,
        projected_cols: Option<&[usize]>,
        collect_ok: bool,
        collect_bad: bool,
        batch_size: usize,
    ) -> Self {
        let ok_tys: Vec<ScalarTy> = match projected_cols {
            Some(cols) => cols.iter().map(|&ci| source.columns[ci].ty).collect(),
            None => source.columns.iter().map(|c| c.ty).collect(),
        };
        let proj_buf = vec![Payload::None; projected_cols.map_or(0, <[usize]>::len)];
        let bad_tys = vec![
            ScalarTy::required(Base::Int),
            ScalarTy::required(Base::Text),
            ScalarTy::required(Base::Text),
        ];
        let key_indices: Vec<Vec<usize>> = source
            .keys
            .iter()
            .map(|k| {
                k.iter()
                    .filter_map(|name| source.columns.iter().position(|c| c.name == *name))
                    .collect()
            })
            .collect();
        let n_keys = key_indices.len();
        let eval_row: Vec<Value> = source
            .columns
            .iter()
            .map(|c| Value(c.ty, Payload::None))
            .collect();
        Self {
            source,
            projected_cols: projected_cols.map(<[usize]>::to_vec),
            proj_buf,
            key_indices,
            seen_keys: (0..n_keys).map(|_| ExactKeySet::new()).collect(),
            mem: None,
            ok_builder: BatchBuilder::new(ok_tys, batch_size),
            bad_builder: BatchBuilder::new(bad_tys, batch_size),
            collect_ok,
            collect_bad,
            eval_row,
        }
    }

    #[must_use]
    pub fn with_budget(mut self, budget: &VmMemoryBudget) -> Self {
        self.mem = Some(budget.reservation());
        self
    }

    pub fn push_shape_error(
        &mut self,
        record_line: usize,
        on_bad: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        self.emit_bad(record_line, "", Code::Shape, on_bad)
    }

    pub fn push_decode_error(
        &mut self,
        record_line: usize,
        logical_col: &str,
        on_bad: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        self.emit_bad(record_line, logical_col, Code::Decode, on_bad)
    }

    pub fn admit_decoded_row<R: IntoPushFlow>(
        &mut self,
        record_line: usize,
        payloads: &[Payload],
        on_ok: &mut impl FnMut(ColumnBatch) -> Result<R, String>,
        on_bad: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<RowOutcome, String> {
        if payloads.len() != self.source.columns.len() {
            self.push_shape_error(record_line, on_bad)?;
            return Ok(RowOutcome::Bad);
        }
        for (idx, (col, p)) in self.source.columns.iter().zip(payloads).enumerate() {
            if matches!(p, Payload::None) && !col.ty.nullable {
                self.push_decode_error(record_line, &col.name, on_bad)?;
                return Ok(RowOutcome::Bad);
            }
            self.eval_row[idx].0 = col.ty;
            self.eval_row[idx].1 = p.clone();
            if !self.eval_row[idx].valid() {
                self.push_decode_error(record_line, &col.name, on_bad)?;
                return Ok(RowOutcome::Bad);
            }
        }
        for col in &self.source.columns {
            if let Some(cond) = &col.predicate {
                let res =
                    eval_expr(cond, &self.source.ty.1.fields, &self.eval_row).map_err(|code| {
                        format!(
                            "admission constraint error: {}",
                            dana_core::ir::Wire::render(&code)
                        )
                    })?;
                if res.1 != Payload::Bool(true) {
                    self.emit_bad(record_line, &col.name, Code::Constraint, on_bad)?;
                    return Ok(RowOutcome::Bad);
                }
            }
        }
        for (ki, idxs) in self.key_indices.iter().enumerate() {
            let Some(added) =
                self.seen_keys[ki].insert_payloads_tracked(idxs.iter().map(|&ci| &payloads[ci]))
            else {
                return Err("duplicate key value in source input".into());
            };
            if let Some(mem) = &mut self.mem {
                mem.reserve(added).map_err(|e| e.into_message())?;
            }
        }
        if self.collect_ok {
            if let Some(cols) = &self.projected_cols {
                for (dst, &ci) in self.proj_buf.iter_mut().zip(cols) {
                    *dst = payloads[ci].clone();
                }
                self.ok_builder.push_payloads(&self.proj_buf);
            } else {
                self.ok_builder.push_payloads(payloads);
            }
            if self.ok_builder.is_full()
                && let Some(batch) = self.ok_builder.flush()
                && on_ok(batch)?.into_push_flow() == PushFlow::Done
            {
                return Ok(RowOutcome::Done);
            }
        }
        Ok(RowOutcome::Ok)
    }

    fn emit_bad(
        &mut self,
        record_line: usize,
        col_name: &str,
        code: Code,
        on_bad: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        if !self.collect_bad {
            return Ok(());
        }
        let line_i64 =
            i64::try_from(record_line).map_err(|_| "record line count exceeds i64".to_owned())?;
        let row = [
            Payload::Int(line_i64),
            Payload::Text(col_name.to_owned()),
            Payload::Text(dana_core::ir::Wire::render(&code)),
        ];
        self.bad_builder.push_payloads(&row);
        if self.bad_builder.is_full()
            && let Some(batch) = self.bad_builder.flush()
        {
            on_bad(batch)?;
        }
        Ok(())
    }

    pub fn finish<R: IntoPushFlow>(
        mut self,
        on_ok: &mut impl FnMut(ColumnBatch) -> Result<R, String>,
        on_bad: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        if let Some(batch) = self.ok_builder.flush() {
            let _ = on_ok(batch)?;
        }
        if let Some(batch) = self.bad_builder.flush() {
            on_bad(batch)?;
        }
        Ok(())
    }
}

pub fn encode_batch_key_row(
    cols: &[Column],
    key_indices: &[usize],
    row: usize,
    out: &mut Vec<u8>,
) -> bool {
    let mut all_non_null = true;
    for &ci in key_indices {
        if !encode_col_key(&cols[ci], row, out) {
            all_non_null = false;
        }
    }
    all_non_null
}

pub fn encode_payload_key(p: &Payload, out: &mut Vec<u8>) {
    match p {
        Payload::None => out.push(0),
        Payload::Bool(x) => {
            out.push(1);
            out.push(u8::from(*x));
        }
        Payload::Int(x) => {
            out.push(2);
            out.extend_from_slice(&x.to_le_bytes());
        }
        Payload::Decimal(x) => {
            out.push(3);
            out.extend_from_slice(&x.to_le_bytes());
        }
        Payload::Float(x) => {
            out.push(4);
            out.extend_from_slice(&x.to_le_bytes());
        }
        Payload::Text(x) => {
            out.push(5);
            out.extend_from_slice(&(x.len() as u64).to_le_bytes());
            out.extend_from_slice(x.as_bytes());
        }
        Payload::Bytes(x) => {
            out.push(6);
            out.extend_from_slice(&(x.len() as u64).to_le_bytes());
            out.extend_from_slice(x);
        }
        Payload::Date(x) => {
            out.push(7);
            out.extend_from_slice(&x.to_le_bytes());
        }
        Payload::Timestamp(x) => {
            out.push(8);
            out.extend_from_slice(&x.to_le_bytes());
        }
        Payload::Duration(x) => {
            out.push(9);
            out.extend_from_slice(&x.to_le_bytes());
        }
    }
}

pub fn encode_col_key(col: &Column, row: usize, out: &mut Vec<u8>) -> bool {
    if !col.is_valid(row) {
        out.push(0);
        return false;
    }
    match &col.data {
        ColumnData::Bool(v) => {
            out.push(1);
            out.push(u8::from(v[row] != 0));
        }
        ColumnData::Int(v) => {
            out.push(2);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
        ColumnData::Decimal(v) => {
            out.push(3);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
        ColumnData::Float(v) => {
            out.push(4);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
        ColumnData::Text { .. } => {
            out.push(5);
            let s = col.data.text_at(row).unwrap_or("");
            out.extend_from_slice(&(s.len() as u64).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        }
        ColumnData::Bytes { .. } => {
            out.push(6);
            let b = col.data.bytes_at(row).unwrap_or(&[]);
            out.extend_from_slice(&(b.len() as u64).to_le_bytes());
            out.extend_from_slice(b);
        }
        ColumnData::Date(v) => {
            out.push(7);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
        ColumnData::Timestamp(v) => {
            out.push(8);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
        ColumnData::Duration(v) => {
            out.push(9);
            out.extend_from_slice(&v[row].to_le_bytes());
        }
    }
    true
}

#[must_use]
pub fn source_extra_columns(source: &Source) -> ExtraColumns {
    match &source.ty.0 {
        Adapter::File(_, extra) => *extra,
        Adapter::Db(..) => ExtraColumns::Reject,
    }
}

pub fn header_permutation(
    expected_raw: &[&str],
    actual_headers: &[&str],
    extra: ExtraColumns,
) -> Result<(Vec<usize>, bool), String> {
    let mut seen = BTreeSet::new();
    for &h in actual_headers {
        if !seen.insert(h) {
            return Err("duplicate header column in input".into());
        }
    }
    let mut perm = Vec::with_capacity(expected_raw.len());
    for &raw in expected_raw {
        let Some(pos) = actual_headers.iter().position(|&h| h == raw) else {
            return Err(format!("missing required column '{raw}' in header"));
        };
        perm.push(pos);
    }
    let has_extra = actual_headers.len() > expected_raw.len();
    if has_extra && extra == ExtraColumns::Reject {
        return Err(format!(
            "header column count mismatch: expected {}, got {}",
            expected_raw.len(),
            actual_headers.len()
        ));
    }
    Ok((perm, has_extra))
}

pub fn parse_decimal_strict(raw: &str) -> Parsed<i128> {
    if raw.is_empty() {
        return Err(Code::Decode);
    }
    let (neg, rest) = match raw.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, raw),
    };
    if let Some((whole, frac)) = rest.split_once('.') {
        let _ = (whole, frac);
        parse_decimal_lit(rest, neg, None).map_err(|_| Code::Decode)
    } else {
        if rest.is_empty()
            || !rest.bytes().all(|b| b.is_ascii_digit())
            || (rest.len() > 1 && rest.starts_with('0'))
        {
            return Err(Code::Decode);
        }
        let w = rest.parse::<u128>().map_err(|_| Code::Decode)?;
        let coeff = w.checked_mul(SCALE as u128).ok_or(Code::Decode)?;
        if coeff > i128::MAX as u128 {
            return Err(Code::Decode);
        }
        let signed = coeff as i128;
        Ok(if neg { -signed } else { signed })
    }
}

pub fn parse_csv_scalar(raw: &str, was_quoted: bool, ty: ScalarTy) -> Parsed<Payload> {
    if !was_quoted && raw.is_empty() {
        return if ty.nullable {
            Ok(Payload::None)
        } else {
            Err(Code::Decode)
        };
    }
    let payload = match ty.base {
        Base::Text => Payload::Text(raw.to_owned()),
        Base::Bytes => Payload::Bytes(unhex(raw).map_err(|_| Code::Decode)?),
        Base::Int => {
            if raw.is_empty() {
                return Err(Code::Decode);
            }
            let (neg, digits) = match raw.strip_prefix('-') {
                Some(d) => (true, d),
                None => (false, raw),
            };
            Payload::Int(parse_int_lit(digits, neg, None).map_err(|_| Code::Decode)?)
        }
        Base::Decimal => Payload::Decimal(parse_decimal_strict(raw)?),
        Base::Float => {
            if raw.is_empty() || raw.trim() != raw {
                return Err(Code::Decode);
            }
            let f = raw.parse::<f64>().map_err(|_| Code::Decode)?;
            if !f.is_finite() {
                return Err(Code::Decode);
            }
            Payload::Float(if f == 0.0 { 0 } else { f.to_bits() })
        }
        Base::Bool => match raw {
            "true" => Payload::Bool(true),
            "false" => Payload::Bool(false),
            _ => return Err(Code::Decode),
        },
        Base::Date => Payload::Date(parse_date(raw, None).map_err(|_| Code::Decode)?),
        Base::Timestamp => {
            Payload::Timestamp(parse_timestamp(raw, None).map_err(|_| Code::Decode)?)
        }
        Base::Duration => Payload::Duration(parse_duration(raw, None).map_err(|_| Code::Decode)?),
    };
    let val = Value(ty, payload.clone());
    if !val.valid() {
        return Err(Code::Decode);
    }
    Ok(payload)
}

#[must_use]
pub fn format_date_iso(day: i32) -> String {
    let d = display(&Payload::Date(day));
    d.strip_prefix("Date(\"")
        .and_then(|s| s.strip_suffix("\")"))
        .unwrap_or(&d)
        .to_owned()
}

#[must_use]
pub fn format_timestamp_iso(us: i64) -> String {
    let d = display(&Payload::Timestamp(us));
    d.strip_prefix("Timestamp(\"")
        .and_then(|s| s.strip_suffix("\")"))
        .unwrap_or(&d)
        .to_owned()
}

#[must_use]
pub fn format_duration_iso(us: i64) -> String {
    let d = display(&Payload::Duration(us));
    d.strip_prefix("Duration(\"")
        .and_then(|s| s.strip_suffix("\")"))
        .unwrap_or(&d)
        .to_owned()
}

#[must_use]
pub fn format_decimal_canonical(coeff: i128) -> String {
    display(&Payload::Decimal(coeff))
}

#[must_use]
pub fn format_float_canonical(bits: u64) -> String {
    let f = f64::from_bits(bits);
    if f == 0.0 {
        "0".to_owned()
    } else {
        f.to_string()
    }
}
