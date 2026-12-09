#![forbid(unsafe_code)]

use super::decode::{ColDecodeSpec, scale_be_decimal, scale_i128_decimal};
use super::thrift::Statistics;
use crate::vm::batch::{Column, ColumnData};
use dana_core::ir::{Base, Payload, ScalarTy, Value};
use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowGroupPred {
    Eq(String, Payload),
    Ne(String, Payload),
    Lt(String, Payload),
    Le(String, Payload),
    Gt(String, Payload),
    Ge(String, Payload),
    And(Box<RowGroupPred>, Box<RowGroupPred>),
    Or(Box<RowGroupPred>, Box<RowGroupPred>),
}

const MAX_STAT_BYTE_LEN: usize = 4096;

pub fn compute_column_statistics(col: &Column) -> Statistics {
    let n = col.len();
    let mut null_count = 0i64;
    for r in 0..n {
        if !col.is_valid(r) {
            null_count += 1;
        }
    }
    let non_null = n as i64 - null_count;
    if non_null == 0 {
        return Statistics {
            null_count: Some(null_count),
            is_max_value_exact: Some(true),
            is_min_value_exact: Some(true),
            ..Statistics::default()
        };
    }

    let (min_bytes, max_bytes) = match &col.data {
        ColumnData::Int(v) => min_max_ord(n, col, |r| v[r], |x| x.to_le_bytes().to_vec()),
        ColumnData::Timestamp(v) | ColumnData::Duration(v) => {
            min_max_ord(n, col, |r| v[r], |x| x.to_le_bytes().to_vec())
        }
        ColumnData::Date(v) => min_max_ord(n, col, |r| v[r], |x| x.to_le_bytes().to_vec()),
        ColumnData::Decimal(v) => min_max_ord(n, col, |r| v[r], |x| x.to_be_bytes().to_vec()),
        ColumnData::Bool(v) => min_max_ord(n, col, |r| v[r] != 0, |b| vec![u8::from(b)]),
        ColumnData::Float(v) => {
            let mut min_v: Option<f64> = None;
            let mut max_v: Option<f64> = None;
            for (r, &bits) in v.iter().enumerate() {
                if !col.is_valid(r) {
                    continue;
                }
                let f = f64::from_bits(bits);
                let norm = if f == 0.0 { 0.0 } else { f };
                min_v = Some(match min_v {
                    None => norm,
                    Some(cur) => {
                        if norm.total_cmp(&cur).is_lt() {
                            norm
                        } else {
                            cur
                        }
                    }
                });
                max_v = Some(match max_v {
                    None => norm,
                    Some(cur) => {
                        if norm.total_cmp(&cur).is_gt() {
                            norm
                        } else {
                            cur
                        }
                    }
                });
            }
            (
                min_v.map(|f| f.to_bits().to_le_bytes().to_vec()),
                max_v.map(|f| f.to_bits().to_le_bytes().to_vec()),
            )
        }
        ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
            let mut min_s: Option<&[u8]> = None;
            let mut max_s: Option<&[u8]> = None;
            for r in 0..n {
                if !col.is_valid(r) {
                    continue;
                }
                let s = &data[offsets[r]..offsets[r + 1]];
                if s.len() > MAX_STAT_BYTE_LEN {
                    return Statistics {
                        null_count: Some(null_count),
                        is_max_value_exact: Some(false),
                        is_min_value_exact: Some(false),
                        ..Statistics::default()
                    };
                }
                min_s = Some(match min_s {
                    None => s,
                    Some(cur) => {
                        if s < cur {
                            s
                        } else {
                            cur
                        }
                    }
                });
                max_s = Some(match max_s {
                    None => s,
                    Some(cur) => {
                        if s > cur {
                            s
                        } else {
                            cur
                        }
                    }
                });
            }
            (min_s.map(<[u8]>::to_vec), max_s.map(<[u8]>::to_vec))
        }
    };

    Statistics {
        null_count: Some(null_count),
        distinct_count: None,
        min_value: min_bytes.clone(),
        max_value: max_bytes.clone(),
        min: min_bytes,
        max: max_bytes,
        is_min_value_exact: Some(true),
        is_max_value_exact: Some(true),
    }
}

fn min_max_ord<T: Ord + Copy>(
    n: usize,
    col: &Column,
    get: impl Fn(usize) -> T,
    enc: impl Fn(T) -> Vec<u8>,
) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    let mut min_v: Option<T> = None;
    let mut max_v: Option<T> = None;
    for r in 0..n {
        if !col.is_valid(r) {
            continue;
        }
        let val = get(r);
        min_v = Some(match min_v {
            None => val,
            Some(c) => c.min(val),
        });
        max_v = Some(match max_v {
            None => val,
            Some(c) => c.max(val),
        });
    }
    (min_v.map(&enc), max_v.map(enc))
}

#[must_use]
pub fn decode_stat_payload(spec: ColDecodeSpec, bytes: &[u8]) -> Option<Payload> {
    match spec {
        ColDecodeSpec::Int64 => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            Some(Payload::Int(i64::from_le_bytes(arr)))
        }
        ColDecodeSpec::Int32 => {
            let arr: [u8; 4] = bytes.try_into().ok()?;
            Some(Payload::Int(i64::from(i32::from_le_bytes(arr))))
        }
        ColDecodeSpec::DecimalFixed(len, scale) => {
            if bytes.len() != len {
                return None;
            }
            scale_be_decimal(bytes, scale).ok().map(Payload::Decimal)
        }
        ColDecodeSpec::DecimalVar(scale) => {
            scale_be_decimal(bytes, scale).ok().map(Payload::Decimal)
        }
        ColDecodeSpec::DecimalI64(scale) => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            scale_i128_decimal(i128::from(i64::from_le_bytes(arr)), scale)
                .ok()
                .map(Payload::Decimal)
        }
        ColDecodeSpec::DecimalI32(scale) => {
            let arr: [u8; 4] = bytes.try_into().ok()?;
            scale_i128_decimal(i128::from(i32::from_le_bytes(arr)), scale)
                .ok()
                .map(Payload::Decimal)
        }
        ColDecodeSpec::Float64 => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            let f = f64::from_le_bytes(arr);
            f.is_finite()
                .then(|| Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
        }
        ColDecodeSpec::Float32 => {
            let arr: [u8; 4] = bytes.try_into().ok()?;
            let f = f64::from(f32::from_le_bytes(arr));
            f.is_finite()
                .then(|| Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
        }
        ColDecodeSpec::Bool => {
            if bytes.len() != 1 {
                return None;
            }
            Some(Payload::Bool(bytes[0] != 0))
        }
        ColDecodeSpec::Text => std::str::from_utf8(bytes)
            .ok()
            .map(|s| Payload::Text(s.to_owned())),
        ColDecodeSpec::Bytes => Some(Payload::Bytes(bytes.to_vec())),
        ColDecodeSpec::Date => {
            let arr: [u8; 4] = bytes.try_into().ok()?;
            let p = Payload::Date(i32::from_le_bytes(arr));
            Value(ScalarTy::required(Base::Date), p.clone())
                .valid()
                .then_some(p)
        }
        ColDecodeSpec::TimestampMicros => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            let p = Payload::Timestamp(i64::from_le_bytes(arr));
            Value(ScalarTy::required(Base::Timestamp), p.clone())
                .valid()
                .then_some(p)
        }
        ColDecodeSpec::TimestampMillis => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            let us = i64::from_le_bytes(arr).checked_mul(1_000)?;
            let p = Payload::Timestamp(us);
            Value(ScalarTy::required(Base::Timestamp), p.clone())
                .valid()
                .then_some(p)
        }
        ColDecodeSpec::TimestampNanos => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            let ns = i64::from_le_bytes(arr);
            if ns.rem_euclid(1_000) != 0 {
                return None;
            }
            let p = Payload::Timestamp(ns.div_euclid(1_000));
            Value(ScalarTy::required(Base::Timestamp), p.clone())
                .valid()
                .then_some(p)
        }
        ColDecodeSpec::Duration => {
            let arr: [u8; 8] = bytes.try_into().ok()?;
            Some(Payload::Duration(i64::from_le_bytes(arr)))
        }
    }
}

pub fn row_group_may_match<'s, F>(pred: &RowGroupPred, num_rows: i64, col_stats: &F) -> bool
where
    F: Fn(&str) -> Option<(ColDecodeSpec, Option<&'s Statistics>)>,
{
    if num_rows <= 0 {
        return false;
    }
    match pred {
        RowGroupPred::And(a, b) => {
            row_group_may_match(a, num_rows, col_stats)
                && row_group_may_match(b, num_rows, col_stats)
        }
        RowGroupPred::Or(a, b) => {
            row_group_may_match(a, num_rows, col_stats)
                || row_group_may_match(b, num_rows, col_stats)
        }
        RowGroupPred::Eq(col, lit)
        | RowGroupPred::Ne(col, lit)
        | RowGroupPred::Lt(col, lit)
        | RowGroupPred::Le(col, lit)
        | RowGroupPred::Gt(col, lit)
        | RowGroupPred::Ge(col, lit) => {
            let Some((spec, Some(st))) = col_stats(col) else {
                return true;
            };
            let null_count = st.null_count.unwrap_or(-1);
            let all_null = null_count >= 0 && null_count == num_rows;
            if matches!(lit, Payload::None) {
                return match pred {
                    RowGroupPred::Eq(..) => null_count != 0,
                    RowGroupPred::Ne(..) => !all_null,
                    _ => false,
                };
            }
            if all_null {
                return matches!(pred, RowGroupPred::Ne(..));
            }
            if st.is_min_value_exact == Some(false) || st.is_max_value_exact == Some(false) {
                return true;
            }
            let min_p = st
                .min_value
                .as_deref()
                .and_then(|b| decode_stat_payload(spec, b));
            let max_p = st
                .max_value
                .as_deref()
                .and_then(|b| decode_stat_payload(spec, b));
            let (Some(min_p), Some(max_p)) = (min_p, max_p) else {
                return true;
            };
            let cmp_min = compare_stat(&min_p, lit);
            let cmp_max = compare_stat(&max_p, lit);
            match pred {
                RowGroupPred::Eq(..) => {
                    cmp_min != Some(Ordering::Greater) && cmp_max != Some(Ordering::Less)
                }
                RowGroupPred::Ne(..) => {
                    !(null_count == 0
                        && cmp_min == Some(Ordering::Equal)
                        && cmp_max == Some(Ordering::Equal))
                }
                RowGroupPred::Lt(..) => cmp_min == Some(Ordering::Less),
                RowGroupPred::Le(..) => cmp_min != Some(Ordering::Greater),
                RowGroupPred::Gt(..) => cmp_max == Some(Ordering::Greater),
                RowGroupPred::Ge(..) => cmp_max != Some(Ordering::Less),
                RowGroupPred::And(..) | RowGroupPred::Or(..) => true,
            }
        }
    }
}

fn compare_stat(a: &Payload, b: &Payload) -> Option<Ordering> {
    match (a, b) {
        (Payload::Int(x), Payload::Int(y)) => Some(x.cmp(y)),
        (Payload::Decimal(x), Payload::Decimal(y)) => Some(x.cmp(y)),
        (Payload::Float(x), Payload::Float(y)) => {
            Some(f64::from_bits(*x).total_cmp(&f64::from_bits(*y)))
        }
        (Payload::Bool(x), Payload::Bool(y)) => Some(x.cmp(y)),
        (Payload::Text(x), Payload::Text(y)) => Some(x.cmp(y)),
        (Payload::Bytes(x), Payload::Bytes(y)) => Some(x.cmp(y)),
        (Payload::Date(x), Payload::Date(y)) => Some(x.cmp(y)),
        (Payload::Timestamp(x), Payload::Timestamp(y)) => Some(x.cmp(y)),
        (Payload::Duration(x), Payload::Duration(y)) => Some(x.cmp(y)),
        _ => None,
    }
}
