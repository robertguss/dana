#![forbid(unsafe_code)]

use super::thrift::Statistics;
use crate::vm::batch::{Column, ColumnData};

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
