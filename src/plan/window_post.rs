#![forbid(unsafe_code)]

use crate::ir::bigint::BigInt;
use crate::ir::{Base, Payload, ScalarTy};
use crate::oracle::scalar::SCALE;
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WindowPostOp {
    PassThrough { sql_col: usize },
    RollingMeanInt { sum_col: usize, count_col: usize },
    RollingMeanNumericText { sum_col: usize, count_col: usize },
}

pub fn finalize_window_post_batch(
    batch: ColumnBatch,
    post_ops: &[WindowPostOp],
    out_tys: &[ScalarTy],
) -> Result<ColumnBatch, String> {
    if post_ops.is_empty() {
        return Ok(batch);
    }
    let mut bb = BatchBuilder::new(out_tys.to_vec(), batch.len.max(1));
    let mut row = Vec::with_capacity(post_ops.len());
    for r in 0..batch.len {
        row.clear();
        for (oi, op) in post_ops.iter().enumerate() {
            let val = match op {
                WindowPostOp::PassThrough { sql_col } => batch.cols[*sql_col].get_payload(r),
                WindowPostOp::RollingMeanInt { sum_col, count_col } => {
                    let count = match batch.cols[*count_col].get_payload(r) {
                        Payload::Int(c) => c,
                        other => {
                            return Err(format!(
                                "unexpected rolling_mean count payload: {other:?}"
                            ));
                        }
                    };
                    if count == 0 {
                        Payload::None
                    } else {
                        let sum_i = match batch.cols[*sum_col].get_payload(r) {
                            Payload::Int(s) => s,
                            Payload::None => {
                                return Err("missing rolling_mean sum for non-zero count".into());
                            }
                            other => {
                                return Err(format!(
                                    "unexpected rolling_mean int sum payload: {other:?}"
                                ));
                            }
                        };
                        let num = BigInt::from(i128::from(sum_i)).mul(&BigInt::from(SCALE));
                        let den = BigInt::from(i128::from(count));
                        let q = num
                            .round_div(&den)
                            .and_then(|v| v.coefficient())
                            .map_err(|_| "rolling_mean arithmetic overflow".to_owned())?;
                        Payload::Decimal(q)
                    }
                }
                WindowPostOp::RollingMeanNumericText { sum_col, count_col } => {
                    let count = match batch.cols[*count_col].get_payload(r) {
                        Payload::Int(c) => c,
                        other => {
                            return Err(format!(
                                "unexpected rolling_mean count payload: {other:?}"
                            ));
                        }
                    };
                    if count == 0 {
                        Payload::None
                    } else {
                        let sum_txt = match batch.cols[*sum_col].get_payload(r) {
                            Payload::Text(s) => s,
                            Payload::None => {
                                return Err("missing rolling_mean sum for non-zero count".into());
                            }
                            other => {
                                return Err(format!(
                                    "unexpected rolling_mean text sum payload: {other:?}"
                                ));
                            }
                        };
                        let scaled_sum = parse_arbitrary_decimal_to_scaled_bigint(&sum_txt)?;
                        let den = BigInt::from(i128::from(count));
                        let q = scaled_sum
                            .round_div(&den)
                            .and_then(|v| v.coefficient())
                            .map_err(|_| "rolling_mean arithmetic overflow".to_owned())?;
                        Payload::Decimal(q)
                    }
                }
            };
            if out_tys[oi].0 != Base::Decimal
                && matches!(
                    op,
                    WindowPostOp::RollingMeanInt { .. }
                        | WindowPostOp::RollingMeanNumericText { .. }
                )
            {
                return Err("rolling_mean output type mismatch".into());
            }
            row.push(val);
        }
        bb.push_payloads(&row);
    }
    Ok(bb.flush().unwrap_or_else(|| ColumnBatch {
        cols: out_tys.iter().map(|&ty| Column::empty(ty)).collect(),
        len: 0,
    }))
}

pub fn parse_arbitrary_decimal_to_scaled_bigint(raw: &str) -> Result<BigInt, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("empty numeric text in rolling_mean".into());
    }
    let (neg, rest) = match trimmed.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, trimmed),
    };
    let (whole_s, frac_s) = rest.split_once('.').unwrap_or((rest, ""));
    let frac_trimmed = frac_s.trim_end_matches('0');
    if frac_trimmed.len() > 18 {
        return Err("rolling_mean sum exceeds 18 fractional digits".into());
    }
    let mut digits = String::with_capacity(whole_s.len() + 18);
    for ch in whole_s.bytes() {
        if !ch.is_ascii_digit() {
            return Err("invalid integer digit in numeric text".into());
        }
        digits.push(ch as char);
    }
    for ch in frac_trimmed.bytes() {
        if !ch.is_ascii_digit() {
            return Err("invalid fractional digit in numeric text".into());
        }
        digits.push(ch as char);
    }
    for _ in frac_trimmed.len()..18 {
        digits.push('0');
    }

    let mut acc = BigInt::from(0);
    let ten = BigInt::from(10);
    let chunk_mul = BigInt::from(1_000_000_000i128);
    let mut bytes = digits.as_bytes();
    while bytes.len() >= 9 {
        let (head, tail) = bytes.split_at(9);
        let mut part = 0i128;
        for &b in head {
            part = part * 10 + i128::from(b - b'0');
        }
        acc = acc.mul(&chunk_mul).add(&BigInt::from(part));
        bytes = tail;
    }
    for &b in bytes {
        acc = acc.mul(&ten).add(&BigInt::from(i128::from(b - b'0')));
    }
    Ok(if neg { acc.neg() } else { acc })
}
