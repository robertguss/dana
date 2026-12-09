#![forbid(unsafe_code)]

use crate::vm::batch::{BatchBuilder, Column, ColumnBatch};
use dana_core::ir::bigint::BigInt;
use dana_core::ir::{Base, Payload, ScalarTy};
use dana_core::oracle::scalar::SCALE;

pub const INT_SPLIT_RADIX: i128 = 1_000_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WindowPostOp {
    PassThrough {
        sql_col: usize,
    },
    SumIntSplit {
        hi_col: usize,
        lo_col: usize,
    },
    RollingMeanIntSplit {
        hi_col: usize,
        lo_col: usize,
        count_col: usize,
    },
    RollingMeanNumericText {
        sum_col: usize,
        count_col: usize,
    },
}

pub fn finalize_window_post_batch(
    batch: ColumnBatch,
    post_ops: &[WindowPostOp],
    out_tys: &[ScalarTy],
) -> Result<ColumnBatch, String> {
    if post_ops.is_empty() {
        return Ok(batch);
    }
    if post_ops.len() != out_tys.len() {
        return Err(format!(
            "post-op column count mismatch: expected {}, got {}",
            out_tys.len(),
            post_ops.len()
        ));
    }
    let n_sql = batch.cols.len();
    for (oi, op) in post_ops.iter().enumerate() {
        match *op {
            WindowPostOp::PassThrough { sql_col } => {
                if sql_col >= n_sql {
                    return Err("post-op pass-through column out of bounds".into());
                }
            }
            WindowPostOp::SumIntSplit { hi_col, lo_col } => {
                if hi_col >= n_sql || lo_col >= n_sql {
                    return Err("post-op sum column out of bounds".into());
                }
                if out_tys[oi].base != Base::Int {
                    return Err("split sum output type mismatch".into());
                }
            }
            WindowPostOp::RollingMeanIntSplit {
                hi_col,
                lo_col,
                count_col,
            } => {
                if hi_col >= n_sql || lo_col >= n_sql || count_col >= n_sql {
                    return Err("post-op rolling_mean column out of bounds".into());
                }
                if out_tys[oi].base != Base::Decimal {
                    return Err("rolling_mean output type mismatch".into());
                }
            }
            WindowPostOp::RollingMeanNumericText { sum_col, count_col } => {
                if sum_col >= n_sql || count_col >= n_sql {
                    return Err("post-op rolling_mean column out of bounds".into());
                }
                if out_tys[oi].base != Base::Decimal {
                    return Err("rolling_mean output type mismatch".into());
                }
            }
        }
    }

    let mut bb = BatchBuilder::new(out_tys.to_vec(), batch.len.max(1));
    let mut row = Vec::with_capacity(post_ops.len());
    for r in 0..batch.len {
        row.clear();
        for op in post_ops {
            let val = match *op {
                WindowPostOp::PassThrough { sql_col } => batch.cols[sql_col].get_payload(r),
                WindowPostOp::SumIntSplit { hi_col, lo_col } => {
                    let hi = extract_int(&batch.cols[hi_col], r, "sum hi")?;
                    let lo = extract_int(&batch.cols[lo_col], r, "sum lo")?;
                    let exact = i128::from(hi)
                        .checked_mul(INT_SPLIT_RADIX)
                        .and_then(|v| v.checked_add(i128::from(lo)))
                        .ok_or_else(|| "sum arithmetic overflow".to_owned())?;
                    let exact_i64 =
                        i64::try_from(exact).map_err(|_| "sum arithmetic overflow".to_owned())?;
                    Payload::Int(exact_i64)
                }
                WindowPostOp::RollingMeanIntSplit {
                    hi_col,
                    lo_col,
                    count_col,
                } => {
                    let count = extract_nonneg_count(&batch.cols[count_col], r)?;
                    if count == 0 {
                        Payload::None
                    } else {
                        let hi = extract_int(&batch.cols[hi_col], r, "rolling_mean hi")?;
                        let lo = extract_int(&batch.cols[lo_col], r, "rolling_mean lo")?;
                        let exact = BigInt::from(i128::from(hi))
                            .mul(&BigInt::from(INT_SPLIT_RADIX))
                            .add(&BigInt::from(i128::from(lo)));
                        let num = exact.mul(&BigInt::from(SCALE));
                        let den = BigInt::from(i128::from(count));
                        let q = num
                            .round_div(&den)
                            .and_then(|v| v.coefficient())
                            .map_err(|_| "rolling_mean arithmetic overflow".to_owned())?;
                        Payload::Decimal(q)
                    }
                }
                WindowPostOp::RollingMeanNumericText { sum_col, count_col } => {
                    let count = extract_nonneg_count(&batch.cols[count_col], r)?;
                    if count == 0 {
                        Payload::None
                    } else {
                        let sum_txt = match batch.cols[sum_col].get_payload(r) {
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
            row.push(val);
        }
        bb.push_payloads(&row);
    }
    Ok(bb.flush().unwrap_or_else(|| ColumnBatch {
        cols: out_tys.iter().map(|&ty| Column::empty(ty)).collect(),
        len: 0,
    }))
}

fn extract_int(col: &Column, row: usize, label: &str) -> Result<i64, String> {
    match col.get_payload(row) {
        Payload::Int(v) => Ok(v),
        Payload::None => Err(format!("missing {label} payload")),
        other => Err(format!("unexpected {label} payload: {other:?}")),
    }
}

fn extract_nonneg_count(col: &Column, row: usize) -> Result<i64, String> {
    match col.get_payload(row) {
        Payload::Int(c) if c >= 0 => Ok(c),
        Payload::Int(c) => Err(format!("negative rolling_mean count: {c}")),
        other => Err(format!("unexpected rolling_mean count payload: {other:?}")),
    }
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
    if whole_s.is_empty() && frac_s.is_empty() {
        return Err("missing digits in numeric text".into());
    }
    if !whole_s.bytes().all(|b| b.is_ascii_digit()) || !frac_s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid digit in numeric text".into());
    }
    let frac_trimmed = frac_s.trim_end_matches('0');
    if frac_trimmed.len() > 18 {
        return Err("rolling_mean sum exceeds 18 fractional digits".into());
    }
    let mut digits = String::with_capacity(whole_s.len() + 18);
    digits.push_str(whole_s);
    digits.push_str(frac_trimmed);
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
