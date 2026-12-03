//! Columnar `Sort`, O(N) Hash `Distinct`, O(N log N) Hash-Partitioned `Window`
//! (all 6 `WindowFn`s), `FillGaps`, `PivotWider`, and `Crosstab`.

use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, HashSet};

use crate::core::bigint::BigInt;
use crate::core::check::apply_window_item;
use crate::core::syntax::{
    AggKind, BugKind, ColSpec, Float64, Ident, Literal, ScalarTy, SortDir, TagSet, WindowFn,
    WindowItem,
};
use crate::oracle::eval::eval_literal;
use crate::oracle::value::{
    Bug, TableRow, Val, render_decimal, render_public_val, unwrap_numeric_float, val_cmp, val_eq,
    val_list_cmp,
};
use crate::runtime::ir::DedupeKeep;
use crate::vm::batch::{Batch, Column, ColumnData, rows_to_batches};
use crate::vm::key::{
    KeyTuple, RowCoord, cmp_col_cells, compare_rows, eq_col_cells, hash_row_key, row_coords,
};
use crate::vm::ops::{OpErr, OpExecConfig, VmMode, VmTable};

/// Stable deterministic `Sort` over columnar batches using zero-allocation columnar
/// key comparisons (`cmp_col_cells`) on `(batch_idx, row_idx)` coordinates!
#[must_use]
pub fn op_sort(tbl: VmTable, keys: &[(Ident, SortDir)], cfg: &OpExecConfig) -> VmTable {
    sort_rows(tbl, keys, None, cfg)
}

#[must_use]
pub fn op_sort_limit(
    tbl: VmTable,
    keys: &[(Ident, SortDir)],
    limit: usize,
    cfg: &OpExecConfig,
) -> VmTable {
    sort_rows(tbl, keys, Some(limit), cfg)
}

struct RankedRow<'a> {
    coord: RowCoord,
    ordinal: usize,
    compare: &'a dyn Fn(RowCoord, RowCoord) -> Ordering,
}

impl Ord for RankedRow<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.compare)(self.coord, other.coord).then_with(|| self.ordinal.cmp(&other.ordinal))
    }
}

impl PartialOrd for RankedRow<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for RankedRow<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for RankedRow<'_> {}

fn sort_rows(
    mut tbl: VmTable,
    keys: &[(Ident, SortDir)],
    limit: Option<usize>,
    cfg: &OpExecConfig,
) -> VmTable {
    let core = cfg.mode == VmMode::CoreV01;
    if core {
        for col in &mut tbl.cols {
            col.agg_kind = AggKind::Raw;
        }
    }
    let keys: Vec<_> = keys
        .iter()
        .filter_map(|(name, dir)| tbl.find_col_idx(name).map(|i| (i, *dir)))
        .collect();
    let total = tbl.total_rows();
    if total <= 1 || keys.is_empty() || limit == Some(0) {
        if core {
            for batch in &mut tbl.batches {
                batch.group_meta = None;
                for (col, spec) in batch.cols.iter_mut().zip(&tbl.cols) {
                    col.spec = spec.clone();
                }
            }
        }
        return match limit {
            Some(n) => super::op_limit(tbl, n, cfg.mode),
            None => tbl,
        };
    }
    let cmp = |a, b| compare_rows(&tbl.batches, &keys, a, b);
    let coords = if let Some(limit) = limit.filter(|&limit| limit < total) {
        let mut heap = BinaryHeap::with_capacity(limit);
        for (ordinal, coord) in row_coords(&tbl.batches).enumerate() {
            let row = RankedRow {
                coord,
                ordinal,
                compare: &cmp,
            };
            if heap.len() < limit {
                heap.push(row);
            } else if let Some(mut worst) = heap.peek_mut()
                && row < *worst
            {
                *worst = row;
            }
        }
        heap.into_sorted_vec()
            .into_iter()
            .map(|row| row.coord)
            .collect()
    } else {
        let mut coords: Vec<_> = row_coords(&tbl.batches).collect();
        coords.sort_by(|&a, &b| cmp(a, b));
        coords
    };
    let batches = gather_rows(&tbl, &tbl.cols, &coords, !core, cfg.batch_size);
    VmTable {
        cols: tbl.cols,
        batches,
    }
}

pub(super) fn gather_rows(
    tbl: &VmTable,
    cols: &[ColSpec],
    coords: &[RowCoord],
    keep_meta: bool,
    batch_size: usize,
) -> Vec<Batch> {
    let has_meta = keep_meta
        && coords
            .iter()
            .any(|&(b, _)| tbl.batches[b as usize].group_meta.is_some());
    coords
        .chunks(batch_size.clamp(1, usize::from(u16::MAX)))
        .map(|chunk| {
            let rows = chunk
                .iter()
                .map(|&(b, r)| (&tbl.batches[b as usize], usize::from(r)));
            Batch {
                cols: cols
                    .iter()
                    .enumerate()
                    .map(|(i, spec)| {
                        Column::gather(spec.clone(), rows.clone().map(|(b, r)| (&b.cols[i], r)))
                    })
                    .collect(),
                len: chunk.len(),
                selection: None,
                group_meta: has_meta.then(|| {
                    rows.map(|(b, r)| {
                        b.group_meta
                            .as_ref()
                            .and_then(|m| m.get(r))
                            .copied()
                            .unwrap_or_default()
                    })
                    .collect()
                }),
            }
        })
        .collect()
}

/// O(N) Hash `Distinct` preserving first-seen row order with zero-allocation key probes.
pub fn op_distinct(tbl: VmTable, cols: &[Ident], cfg: &OpExecConfig) -> Result<VmTable, OpErr> {
    let mode = cfg.mode;
    let out_cols: Vec<ColSpec> = if mode == VmMode::CoreV01 {
        tbl.cols
            .iter()
            .map(|c| ColSpec {
                agg_kind: AggKind::Raw,
                ..c.clone()
            })
            .collect()
    } else {
        tbl.cols.clone()
    };

    let key_idxs: Vec<usize> = if cols.is_empty() {
        (0..tbl.cols.len()).collect()
    } else {
        let mut idxs = Vec::with_capacity(cols.len());
        for c in cols {
            match tbl.find_col_idx(c) {
                Some(i) => idxs.push(i),
                None if mode == VmMode::CoreV01 => return Err(OpErr::Wrong),
                None => {}
            }
        }
        idxs
    };

    let mut seen: HashMap<u64, Vec<(u32, u16)>> = HashMap::new();
    let mut out_batches = Vec::with_capacity(tbl.batches.len());
    for (bi, b) in tbl.batches.iter().enumerate() {
        let active = b.active_indices();
        let mut kept = Vec::with_capacity(active.len());
        for &r_u16 in &active {
            let ri = usize::from(r_u16);
            let h = hash_row_key(&b.cols, &key_idxs, ri);
            let bucket = seen.entry(h).or_default();
            let dup = bucket.iter().any(|&(pbi, pri_u16)| {
                let pb = &tbl.batches[pbi as usize];
                let pri = usize::from(pri_u16);
                key_idxs
                    .iter()
                    .all(|&ki| eq_col_cells(&pb.cols[ki], pri, &b.cols[ki], ri))
            });
            if !dup {
                bucket.push((bi as u32, r_u16));
                kept.push(r_u16);
            }
        }
        if !kept.is_empty() {
            let mut nb = Batch {
                cols: b.cols.clone(),
                len: b.len,
                selection: Some(kept),
                group_meta: if mode == VmMode::CoreV01 {
                    None
                } else {
                    b.group_meta.clone()
                },
            }
            .compact();
            if mode == VmMode::CoreV01 {
                for (c, spec) in nb.cols.iter_mut().zip(&out_cols) {
                    c.spec = spec.clone();
                }
            }
            out_batches.push(nb);
        }
    }

    Ok(VmTable {
        cols: out_cols,
        batches: out_batches,
    })
}

/// O(N) Hash `DedupeBy` preserving winning rows in original input batch/row order.
pub fn op_dedupe_by(
    tbl: VmTable,
    keys: &[Ident],
    order_by: &[(Ident, SortDir)],
    keep: DedupeKeep,
    _cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    let out_cols: Vec<ColSpec> = tbl
        .cols
        .iter()
        .map(|c| ColSpec {
            agg_kind: AggKind::Raw,
            ..c.clone()
        })
        .collect();

    if keys.is_empty() {
        return Err(OpErr::Failed(
            "dedupe_by requires at least one key column".to_string(),
        ));
    }
    let mut key_idxs = Vec::with_capacity(keys.len());
    for k in keys {
        let Some(idx) = tbl.find_col_idx(k) else {
            return Err(OpErr::Failed(format!("dedupe_by: missing column `{k}`")));
        };
        key_idxs.push(idx);
    }
    let mut order_specs = Vec::with_capacity(order_by.len());
    for (c, dir) in order_by {
        let Some(idx) = tbl.find_col_idx(c) else {
            return Err(OpErr::Failed(format!(
                "dedupe_by: missing order column `{c}`"
            )));
        };
        order_specs.push((idx, *dir));
    }

    let mut winners: HashMap<u64, Vec<(u32, u16)>> = HashMap::new();
    for (bi, b) in tbl.batches.iter().enumerate() {
        let active = b.active_indices();
        for &r_u16 in &active {
            let ri = usize::from(r_u16);
            let h = hash_row_key(&b.cols, &key_idxs, ri);
            let bucket = winners.entry(h).or_default();
            if let Some(slot) = bucket.iter_mut().find(|&&mut (pbi, pri_u16)| {
                let pb = &tbl.batches[pbi as usize];
                let pri = usize::from(pri_u16);
                key_idxs
                    .iter()
                    .all(|&ki| eq_col_cells(&pb.cols[ki], pri, &b.cols[ki], ri))
            }) {
                let (wbi, wri_u16) = *slot;
                let wb = &tbl.batches[wbi as usize];
                let wri = usize::from(wri_u16);
                let mut ord = Ordering::Equal;
                for &(ci, dir) in &order_specs {
                    let c_ord = cmp_col_cells(&b.cols[ci], ri, &wb.cols[ci], wri);
                    let directed = match dir {
                        SortDir::Asc => c_ord,
                        SortDir::Desc => c_ord.reverse(),
                    };
                    if directed != Ordering::Equal {
                        ord = directed;
                        break;
                    }
                }
                let replace = match keep {
                    DedupeKeep::First => ord == Ordering::Less,
                    DedupeKeep::Last => ord != Ordering::Less,
                };
                if replace {
                    *slot = (bi as u32, r_u16);
                }
            } else {
                bucket.push((bi as u32, r_u16));
            }
        }
    }

    let mut per_batch: Vec<Vec<u16>> = vec![Vec::new(); tbl.batches.len()];
    for bucket in winners.into_values() {
        for (bi, r_u16) in bucket {
            per_batch[bi as usize].push(r_u16);
        }
    }
    let mut out_batches = Vec::with_capacity(tbl.batches.len());
    for (bi, b) in tbl.batches.into_iter().enumerate() {
        let mut kept = std::mem::take(&mut per_batch[bi]);
        if kept.is_empty() {
            continue;
        }
        kept.sort_unstable();
        let mut nb = Batch {
            cols: b.cols,
            len: b.len,
            selection: Some(kept),
            group_meta: None,
        }
        .compact();
        for (c, spec) in nb.cols.iter_mut().zip(&out_cols) {
            c.spec = spec.clone();
        }
        out_batches.push(nb);
    }

    Ok(VmTable {
        cols: out_cols,
        batches: out_batches,
    })
}

fn default_val_for_scalar(ty: &ScalarTy) -> Val {
    match ty {
        ScalarTy::Unit => Val::Unit,
        ScalarTy::Bool => Val::Bool(false),
        ScalarTy::Int => Val::Int(BigInt::ZERO),
        ScalarTy::Decimal => Val::Decimal(BigInt::ZERO),
        ScalarTy::Float => Val::Float(Float64::ZERO),
        ScalarTy::Text => Val::Text(String::new()),
        ScalarTy::Bytes => Val::Bytes(Vec::new()),
        ScalarTy::Date => Val::Date(BigInt::ZERO),
        ScalarTy::Timestamp => Val::Timestamp(BigInt::ZERO),
        ScalarTy::Duration => Val::Duration(BigInt::ZERO),
        ScalarTy::Data(name) => Val::Ctor {
            type_name: name.clone(),
            ctor_name: String::new(),
            fields: Vec::new(),
        },
        ScalarTy::Option(_) => Val::OptNone,
    }
}

fn unwrap_opt_ref(v: &Val) -> Option<&Val> {
    match v {
        Val::OptNone => None,
        Val::OptSome(inner) => Some(inner.as_ref()),
        other => Some(other),
    }
}

enum WindowOutput {
    Int(Vec<i64>),
    Rolling(Vec<Option<u64>>),
    Values(Vec<Val>),
}

impl WindowOutput {
    fn column(&self, spec: ColSpec, range: std::ops::Range<usize>) -> Column {
        match self {
            Self::Int(values) => Column {
                spec,
                data: ColumnData::Int(values[range].iter().copied().collect()),
                validity: None,
            },
            Self::Rolling(values) => {
                let values = &values[range];
                Column {
                    spec,
                    data: ColumnData::Float(values.iter().map(|v| v.unwrap_or(0)).collect()),
                    validity: Some(values.iter().map(Option::is_some).collect()),
                }
            }
            Self::Values(values) => Column::from_vals(spec, &values[range]),
        }
    }
}

/// O(N log N) Hash-Partitioned `Window` supporting all 6 `WindowFn`s
/// (`RowNumber`, `Rank`, `Lag`, `Lead`, `RunningSum`, `RollingMean`).
pub fn op_window(
    tbl: VmTable,
    items: &[WindowItem],
    final_out_cols: Option<Vec<ColSpec>>,
    cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    let mode = cfg.mode;
    let mut tbl = tbl;
    tbl.batches = tbl.batches.into_iter().map(Batch::compact).collect();
    let coords: Vec<_> = row_coords(&tbl.batches).collect();
    if mode == VmMode::CoreV01 {
        for c in &mut tbl.cols {
            c.agg_kind = AggKind::Raw;
        }
        for batch in &mut tbl.batches {
            batch.group_meta = None;
        }
    }

    for item in items {
        let next_cols = if mode == VmMode::CoreV01 {
            apply_window_item(&tbl.cols, &TagSet::empty(), item).map_err(|_| OpErr::Wrong)?
        } else {
            let mut cs = tbl.cols.clone();
            cs.push(ColSpec {
                name: item.name.clone(),
                ty: ScalarTy::Unit,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
            cs
        };
        let target_ty = next_cols
            .iter()
            .find(|c| c.name == item.name)
            .map(|c| c.ty.clone())
            .unwrap_or(ScalarTy::Unit);
        let existing_idx = if mode == VmMode::CoreV01 {
            tbl.cols.iter().position(|c| c.name == item.name)
        } else {
            None
        };

        let over_idxs: Vec<usize> = item
            .over
            .iter()
            .map(|c| {
                tbl.cols.iter().position(|cs| cs.name == *c).ok_or_else(|| {
                    if mode == VmMode::CoreV01 {
                        OpErr::Wrong
                    } else {
                        OpErr::Failed(format!("window: missing over col `{c}`"))
                    }
                })
            })
            .collect::<Result<_, _>>()?;
        let order_specs: Vec<(usize, SortDir)> = item
            .order
            .iter()
            .filter_map(|(c, d)| {
                tbl.cols
                    .iter()
                    .position(|cs| cs.name == *c)
                    .map(|i| (i, *d))
            })
            .collect();

        let cell = |idx: usize, col: usize| {
            let (b, row) = coords[idx];
            (&tbl.batches[b as usize].cols[col], usize::from(row))
        };
        let value = |idx, col| {
            let (c, row) = cell(idx, col);
            c.get_val(row)
        };
        let cmp = |a, b, col| {
            let (ca, ra) = cell(a, col);
            let (cb, rb) = cell(b, col);
            cmp_col_cells(ca, ra, cb, rb)
        };
        let mut part_map: HashMap<u64, Vec<usize>> = HashMap::new();
        let mut parts: Vec<Vec<usize>> = Vec::new();
        for (idx, &(b, row)) in coords.iter().enumerate() {
            let cols = &tbl.batches[b as usize].cols;
            let row = usize::from(row);
            let candidates = part_map
                .entry(hash_row_key(cols, &over_idxs, row))
                .or_default();
            if let Some(part) = candidates.iter().copied().find(|&p| {
                over_idxs.iter().all(|&col| {
                    let (other, other_row) = cell(parts[p][0], col);
                    eq_col_cells(&cols[col], row, other, other_row)
                })
            }) {
                parts[part].push(idx);
            } else {
                candidates.push(parts.len());
                parts.push(vec![idx]);
            }
        }
        let result_len = coords.len();
        let mut results = match item.win_fn {
            WindowFn::RowNumber | WindowFn::Rank { .. } => WindowOutput::Int(vec![0; result_len]),
            WindowFn::RollingMean { .. } => WindowOutput::Rolling(vec![None; result_len]),
            _ => WindowOutput::Values(vec![Val::OptNone; result_len]),
        };
        for mut ridxs in parts {
            if !order_specs.is_empty() {
                ridxs.sort_by(|&a, &b| {
                    compare_rows(&tbl.batches, &order_specs, coords[a], coords[b])
                });
            }
            match (&item.win_fn, &mut results) {
                (WindowFn::RowNumber, WindowOutput::Int(out)) => {
                    for (pos, &ridx) in ridxs.iter().enumerate() {
                        out[ridx] = i64::try_from(pos + 1).unwrap_or(i64::MAX);
                    }
                }
                (WindowFn::Rank { col }, WindowOutput::Int(out)) => {
                    let Some(cidx) = tbl.cols.iter().position(|c| c.name == *col) else {
                        return Err(if mode == VmMode::CoreV01 {
                            OpErr::Wrong
                        } else {
                            OpErr::Failed(format!("rank: missing col `{col}`"))
                        });
                    };
                    let sorted_input = ridxs
                        .windows(2)
                        .all(|w| cmp(w[1], w[0], cidx) != Ordering::Less);
                    if sorted_input {
                        let mut cur_rank = 1usize;
                        for (pos, &ridx) in ridxs.iter().enumerate() {
                            if pos > 0 {
                                let prev_idx = ridxs[pos - 1];
                                if cmp(prev_idx, ridx, cidx) == Ordering::Less {
                                    cur_rank = pos + 1;
                                }
                            }
                            out[ridx] = i64::try_from(cur_rank).unwrap_or(i64::MAX);
                        }
                    } else {
                        let mut values = ridxs.clone();
                        values.sort_unstable_by(|&a, &b| cmp(a, b, cidx));
                        values.dedup_by(|a, b| cmp(*a, *b, cidx) == Ordering::Equal);
                        let mut bit = vec![0usize; values.len() + 1];
                        for &ridx in &ridxs {
                            let idx = values
                                .binary_search_by(|&probe| cmp(probe, ridx, cidx))
                                .unwrap_or(0);
                            let mut strictly_less = 0usize;
                            let mut bit_idx = idx;
                            while bit_idx > 0 {
                                strictly_less += bit[bit_idx];
                                bit_idx -= bit_idx.isolate_lowest_one();
                            }
                            out[ridx] = i64::try_from(strictly_less + 1).unwrap_or(i64::MAX);
                            let mut update_idx = idx + 1;
                            while update_idx < bit.len() {
                                bit[update_idx] += 1;
                                update_idx += update_idx.isolate_lowest_one();
                            }
                        }
                    }
                }
                (WindowFn::Lag { col, offset }, WindowOutput::Values(out)) => {
                    let Some(cidx) = tbl.cols.iter().position(|c| c.name == *col) else {
                        return Err(if mode == VmMode::CoreV01 {
                            OpErr::Wrong
                        } else {
                            OpErr::Failed(format!("lag: missing col `{col}`"))
                        });
                    };
                    let col_is_opt = tbl.cols[cidx].ty.is_option();
                    let off_opt = if mode == VmMode::CoreV01 {
                        offset.to_usize()
                    } else {
                        Some(offset.to_u64().unwrap_or(1) as usize)
                    };
                    for (pos, &ridx) in ridxs.iter().enumerate() {
                        out[ridx] = match off_opt {
                            Some(off) if pos >= off => {
                                let prev = value(ridxs[pos - off], cidx);
                                if mode == VmMode::CoreV01 {
                                    if col_is_opt {
                                        prev
                                    } else {
                                        Val::OptSome(Box::new(prev))
                                    }
                                } else {
                                    match prev {
                                        Val::OptNone | Val::OptSome(_) => prev,
                                        other => Val::OptSome(Box::new(other)),
                                    }
                                }
                            }
                            _ => Val::OptNone,
                        };
                    }
                }
                (WindowFn::Lead { col, offset }, WindowOutput::Values(out)) => {
                    let Some(cidx) = tbl.cols.iter().position(|c| c.name == *col) else {
                        return Err(if mode == VmMode::CoreV01 {
                            OpErr::Wrong
                        } else {
                            OpErr::Failed(format!("lead: missing col `{col}`"))
                        });
                    };
                    let col_is_opt = tbl.cols[cidx].ty.is_option();
                    let off_opt = if mode == VmMode::CoreV01 {
                        offset.to_usize()
                    } else {
                        Some(offset.to_u64().unwrap_or(1) as usize)
                    };
                    for (pos, &ridx) in ridxs.iter().enumerate() {
                        out[ridx] = match off_opt.and_then(|off| pos.checked_add(off)) {
                            Some(next_pos) if next_pos < ridxs.len() => {
                                let next_v = value(ridxs[next_pos], cidx);
                                if mode == VmMode::CoreV01 {
                                    if col_is_opt {
                                        next_v
                                    } else {
                                        Val::OptSome(Box::new(next_v))
                                    }
                                } else {
                                    match next_v {
                                        Val::OptNone | Val::OptSome(_) => next_v,
                                        other => Val::OptSome(Box::new(other)),
                                    }
                                }
                            }
                            _ => Val::OptNone,
                        };
                    }
                }
                (WindowFn::RunningSum { col }, WindowOutput::Values(out)) => {
                    let Some(cidx) = tbl.cols.iter().position(|c| c.name == *col) else {
                        return Err(if mode == VmMode::CoreV01 {
                            OpErr::Wrong
                        } else {
                            OpErr::Failed(format!("running_sum: missing col `{col}`"))
                        });
                    };
                    if mode == VmMode::CoreV01 {
                        let unit = if target_ty == ScalarTy::Float {
                            float_quantum(ridxs.iter().filter_map(|&idx| {
                                let (col, row) = cell(idx, cidx);
                                window_float(col, row, mode)
                            }))
                        } else {
                            1.0
                        };
                        let mut acc = CoreRunningSum::new(&target_ty, unit);
                        for &ridx in &ridxs {
                            let (column, row) = cell(ridx, cidx);
                            out[ridx] = acc.push(column, row);
                        }
                    } else {
                        let mut acc_int: Option<BigInt> = None;
                        let mut acc_dec: Option<BigInt> = None;
                        let mut acc_flt: Option<f64> = None;
                        for &ridx in &ridxs {
                            if let Some(iv) = unwrap_opt_ref(&value(ridx, cidx)) {
                                match iv {
                                    Val::Int(n) => {
                                        let next =
                                            acc_int.as_ref().map_or_else(|| n.clone(), |a| a + n);
                                        if !next.in_int64_range() {
                                            return Err(OpErr::Stopped(Bug {
                                                kind: BugKind::IntOverflow,
                                                message: "sum Int64 overflow".to_string(),
                                            }));
                                        }
                                        acc_int = Some(next);
                                    }
                                    Val::Decimal(d) => {
                                        let next =
                                            acc_dec.as_ref().map_or_else(|| d.clone(), |a| a + d);
                                        if !next.in_decimal_range() {
                                            return Err(OpErr::Stopped(Bug {
                                                kind: BugKind::DecimalOverflow,
                                                message: "sum Decimal overflow".to_string(),
                                            }));
                                        }
                                        acc_dec = Some(next);
                                    }
                                    Val::Float(f) => {
                                        acc_flt = Some(acc_flt.unwrap_or(0.0) + f.to_f64());
                                    }
                                    _ => {
                                        return Err(OpErr::Failed(
                                            "sum on non-numeric column".to_string(),
                                        ));
                                    }
                                }
                            }
                            out[ridx] = if let Some(ref i) = acc_int {
                                Val::Int(i.clone())
                            } else if let Some(ref d) = acc_dec {
                                Val::Decimal(d.clone())
                            } else if let Some(f) = acc_flt {
                                Val::Float(Float64::from_f64(f))
                            } else {
                                Val::Int(BigInt::ZERO)
                            };
                        }
                    }
                }
                (WindowFn::RollingMean { col, window_size }, WindowOutput::Rolling(out)) => {
                    let Some(cidx) = tbl.cols.iter().position(|c| c.name == *col) else {
                        return Err(if mode == VmMode::CoreV01 {
                            OpErr::Wrong
                        } else {
                            OpErr::Failed(format!("rolling_mean: missing col `{col}`"))
                        });
                    };
                    let w_sz = if mode == VmMode::CoreV01 {
                        window_size.to_usize_saturating()
                    } else {
                        window_size.to_u64().unwrap_or(1).max(1) as usize
                    };
                    let values: Vec<_> = ridxs
                        .iter()
                        .map(|&idx| {
                            let (col, row) = cell(idx, cidx);
                            window_float(col, row, mode)
                        })
                        .collect();
                    let unit = float_quantum(values.iter().copied().flatten());
                    let mut count = 0;
                    let mut exact = 0i128;
                    let mut magnitude = 0i128;
                    let mut inexact = 0;
                    for (pos, &ridx) in ridxs.iter().enumerate() {
                        if let Some(x) = values[pos] {
                            count += 1;
                            if let Some(i) = exact_float_units(x, unit) {
                                exact += i;
                                magnitude += i.abs();
                            } else {
                                inexact += 1;
                            }
                        }
                        if let Some(old) = pos.checked_sub(w_sz)
                            && let Some(x) = values[old]
                        {
                            count -= 1;
                            if let Some(i) = exact_float_units(x, unit) {
                                exact -= i;
                                magnitude -= i.abs();
                            } else {
                                inexact -= 1;
                            }
                        }
                        if count != 0 {
                            let total = if inexact == 0 && magnitude <= MAX_EXACT_FLOAT_INT {
                                exact as f64 * unit
                            } else {
                                values[(pos + 1).saturating_sub(w_sz)..=pos]
                                    .iter()
                                    .flatten()
                                    .fold(0.0, |a, x| a + x)
                            };
                            out[ridx] = Some(Float64::from_f64(total / count as f64).bits);
                        }
                    }
                }
                _ => return Err(OpErr::Wrong),
            }
        }

        let target_idx = existing_idx.unwrap_or(tbl.cols.len());
        let spec = next_cols[target_idx].clone();
        let mut start = 0;
        for batch in &mut tbl.batches {
            let end = start + batch.len;
            let column = results.column(spec.clone(), start..end);
            start = end;
            if let Some(idx) = existing_idx {
                batch.cols[idx] = column;
            } else {
                batch.cols.push(column);
            }
        }
        tbl.cols = next_cols;
    }

    if let Some(cols) = final_out_cols {
        tbl.cols = cols;
    }
    for batch in &mut tbl.batches {
        for (column, spec) in batch.cols.iter_mut().zip(&tbl.cols) {
            column.spec = spec.clone();
        }
    }
    Ok(tbl)
}

const MAX_EXACT_FLOAT_INT: i128 = 1 << 53;

fn float_quantum(values: impl Iterator<Item = f64>) -> f64 {
    let mut exponent = 970;
    for x in values {
        if x == 0.0 || !x.is_finite() {
            continue;
        }
        let bits = x.abs().to_bits();
        let biased = (bits >> 52) as i32;
        let fraction = bits & ((1 << 52) - 1);
        let (significand, scale) = if biased == 0 {
            (fraction, -1074)
        } else {
            (fraction | (1 << 52), biased - 1075)
        };
        exponent = exponent.min(scale + significand.trailing_zeros() as i32);
    }
    if exponent >= -1022 {
        f64::from_bits(((exponent + 1023) as u64) << 52)
    } else {
        f64::from_bits(1 << (exponent + 1074))
    }
}

fn exact_float_units(x: f64, unit: f64) -> Option<i128> {
    let scaled = x / unit;
    (scaled.abs() <= MAX_EXACT_FLOAT_INT as f64 && scaled.fract() == 0.0).then_some(scaled as i128)
}

fn window_float(col: &Column, row: usize, mode: VmMode) -> Option<f64> {
    if col.is_null(row) {
        return None;
    }
    match &col.data {
        ColumnData::Int(values) => Some(values[row] as f64),
        ColumnData::Float(values) => Some(f64::from_bits(values[row])),
        ColumnData::Decimal(values) if mode == VmMode::ExecSurface => {
            crate::oracle::value::render_decimal(&BigInt::from(values[row]))
                .parse()
                .ok()
        }
        ColumnData::Decimal(values) => {
            Some(BigInt::from(values[row]).to_f64() / crate::core::bigint::DEC_SCALE as f64)
        }
        _ => {
            let val = col.get_val(row);
            if mode == VmMode::CoreV01 {
                unwrap_numeric_float(&val)
            } else {
                unwrap_opt_ref(&val).and_then(val_to_f64_exec)
            }
        }
    }
}

enum CoreRunningSum {
    Integer {
        decimal: bool,
        positive: BigInt,
        total: BigInt,
        invalid: bool,
    },
    Float {
        pending: Vec<f64>,
        rounded: Option<std::collections::BTreeMap<u64, (f64, usize)>>,
        unit: f64,
        exact: i128,
        magnitude: i128,
    },
    Other(ScalarTy),
}

impl CoreRunningSum {
    fn new(ty: &ScalarTy, unit: f64) -> Self {
        match ty {
            ScalarTy::Int | ScalarTy::Decimal => Self::Integer {
                decimal: *ty == ScalarTy::Decimal,
                positive: BigInt::ZERO,
                total: BigInt::ZERO,
                invalid: false,
            },
            ScalarTy::Float => Self::Float {
                pending: Vec::new(),
                rounded: None,
                unit,
                exact: 0,
                magnitude: 0,
            },
            ty => Self::Other(ty.clone()),
        }
    }

    fn push(&mut self, col: &Column, row: usize) -> Val {
        match self {
            Self::Integer {
                decimal,
                positive,
                total,
                invalid,
            } => {
                if !col.is_null(row) && !*invalid {
                    let value = match &col.data {
                        ColumnData::Int(v) if !*decimal => Some(BigInt::from(v[row])),
                        ColumnData::Decimal(v) if *decimal => Some(BigInt::from(v[row])),
                        _ => match unwrap_opt_ref(&col.get_val(row)) {
                            Some(Val::Int(n)) if !*decimal && n.in_int64_range() => Some(n.clone()),
                            Some(Val::Decimal(n)) if *decimal && n.in_decimal_range() => {
                                Some(n.clone())
                            }
                            _ => None,
                        },
                    };
                    if let Some(value) = value {
                        if value > BigInt::ZERO {
                            *positive = &*positive + &value;
                        }
                        *total = &*total + &value;
                    } else {
                        *invalid = true;
                    }
                }
                if *decimal {
                    Val::Decimal(
                        if !*invalid && positive.in_decimal_range() && total.in_decimal_range() {
                            total.clone()
                        } else {
                            BigInt::ZERO
                        },
                    )
                } else {
                    Val::Int(
                        if !*invalid && positive.in_int64_range() && total.in_int64_range() {
                            total.clone()
                        } else {
                            BigInt::ZERO
                        },
                    )
                }
            }
            Self::Float {
                pending,
                rounded,
                unit,
                exact,
                magnitude,
            } => {
                if let Some(x) = window_float(col, row, VmMode::CoreV01) {
                    let insert = |values: &mut std::collections::BTreeMap<u64, (f64, usize)>, x| {
                        let key = crate::oracle::value::float_order_key(Float64::from_f64(x));
                        values.entry(key).or_insert((x, 0)).1 += 1;
                    };
                    if let Some(values) = rounded {
                        insert(values, x);
                    } else {
                        pending.push(x);
                        if let Some(i) = exact_float_units(x, *unit)
                            && *magnitude + i.abs() <= MAX_EXACT_FLOAT_INT
                        {
                            *exact += i;
                            *magnitude += i.abs();
                        } else {
                            let mut values = std::collections::BTreeMap::new();
                            for value in std::mem::take(pending) {
                                insert(&mut values, value);
                            }
                            *rounded = Some(values);
                        }
                    }
                }
                let sum = if let Some(values) = rounded {
                    values.values().fold(0.0, |mut a, &(x, n)| {
                        for _ in 0..n {
                            a += x;
                        }
                        a
                    })
                } else {
                    *exact as f64 * *unit
                };
                Val::Float(Float64::from_f64(sum))
            }
            Self::Other(ty) => default_val_for_scalar(ty),
        }
    }
}

fn val_to_f64_exec(v: &Val) -> Option<f64> {
    match v {
        Val::Float(f) => Some(f.to_f64()),
        Val::Int(n) => n.to_i64().map(|x| x as f64),
        Val::Decimal(d) => render_decimal(d).parse::<f64>().ok(),
        _ => None,
    }
}

/// Columnar `FillGaps`:
/// - `CoreV01`: sorts by `(over..., col)` matching `Eval.lean` / `src/oracle/eval.rs`.
/// - `ExecSurface`: synthesizes missing timestamp/date rows at `step_micros` intervals matching `src/runtime/exec.rs`.
pub fn op_fill_gaps(
    tbl: VmTable,
    col: &str,
    step_micros: &BigInt,
    over: &[Ident],
    fill: &[(Ident, Literal)],
    final_out_cols: Option<Vec<ColSpec>>,
    cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    if cfg.mode == VmMode::CoreV01 {
        let mut sort_spec: Vec<(Ident, SortDir)> =
            over.iter().map(|k| (k.clone(), SortDir::Asc)).collect();
        sort_spec.push((col.to_string(), SortDir::Asc));
        let mut sorted = op_sort(tbl, &sort_spec, cfg);
        if let Some(cols) = final_out_cols {
            sorted.cols = cols;
        }
        return Ok(sorted);
    }

    let step = step_micros.to_i64().unwrap_or(1);
    let tv = tbl.into_table_val();
    let Some(t_idx) = tv.cols.iter().position(|c| c.name == col) else {
        return Err(OpErr::Failed(format!("fill_gaps: missing col `{col}`")));
    };
    if step <= 0 || tv.rows.is_empty() {
        return Ok(VmTable {
            batches: rows_to_batches(&tv.cols, &tv.rows, cfg.batch_size),
            cols: tv.cols,
        });
    }
    let over_idxs: Vec<usize> = over
        .iter()
        .filter_map(|c| tv.cols.iter().position(|cs| cs.name == *c))
        .collect();
    let fill_map: HashMap<&str, Val> = fill
        .iter()
        .map(|(k, l)| (k.as_str(), eval_literal(l)))
        .collect();

    let mut groups: Vec<(Vec<Val>, Vec<&TableRow>)> = Vec::new();
    let mut g_map: HashMap<KeyTuple, usize> = HashMap::new();
    for r in &tv.rows {
        let key: Vec<Val> = over_idxs.iter().map(|&i| r.cells[i].clone()).collect();
        let kt = KeyTuple::new(key.clone());
        if let Some(&slot) = g_map.get(&kt) {
            groups[slot].1.push(r);
        } else {
            let slot = groups.len();
            g_map.insert(kt, slot);
            groups.push((key, vec![r]));
        }
    }

    let mut out_rows = Vec::new();
    for (gkey, grows) in groups {
        let ts_vals: Vec<i64> = grows
            .iter()
            .filter_map(|r| match &r.cells[t_idx] {
                Val::Timestamp(t) => t.to_i64(),
                Val::Date(d) => d.to_i64(),
                _ => None,
            })
            .collect();
        let (Some(&min_t), Some(&max_t)) = (ts_vals.iter().min(), ts_vals.iter().max()) else {
            for r in grows {
                out_rows.push(r.clone());
            }
            continue;
        };
        let is_date = matches!(grows[0].cells[t_idx], Val::Date(_));
        let mut by_t: HashMap<i64, &TableRow> = HashMap::with_capacity(grows.len());
        for r in &grows {
            let tv_i = match &r.cells[t_idx] {
                Val::Timestamp(t) | Val::Date(t) => t.to_i64(),
                _ => None,
            };
            if let Some(ti) = tv_i {
                by_t.entry(ti).or_insert(r);
            }
        }
        let mut cur = min_t;
        while cur <= max_t {
            if let Some(existing) = by_t.get(&cur) {
                out_rows.push((*existing).clone());
            } else {
                let t_val = if is_date {
                    Val::Date(BigInt::from(cur))
                } else {
                    Val::Timestamp(BigInt::from(cur))
                };
                let mut cells = Vec::with_capacity(tv.cols.len());
                for (ci, cs) in tv.cols.iter().enumerate() {
                    if ci == t_idx {
                        cells.push(t_val.clone());
                    } else if let Some(pos) = over_idxs.iter().position(|&oi| oi == ci) {
                        cells.push(gkey[pos].clone());
                    } else if let Some(fv) = fill_map.get(cs.name.as_str()) {
                        cells.push(fv.clone());
                    } else {
                        cells.push(Val::OptNone);
                    }
                }
                out_rows.push(TableRow {
                    cells,
                    group_meta: None,
                });
            }
            match cur.checked_add(step) {
                Some(n) => cur = n,
                None => break,
            }
        }
    }

    Ok(VmTable {
        batches: rows_to_batches(&tv.cols, &out_rows, cfg.batch_size),
        cols: tv.cols,
    })
}

fn format_display_val_pivot(v: &Val) -> String {
    match v {
        Val::Text(s) => s.clone(),
        Val::Date(d) => d
            .to_i64()
            .map_or_else(|| d.to_string(), crate::formats::time::format_iso_date),
        Val::Timestamp(ts) => ts.to_i64().map_or_else(
            || ts.to_string(),
            crate::formats::time::format_iso_timestamp,
        ),
        Val::Decimal(d) => render_decimal(d),
        Val::Float(f) => format!("{}", f.to_f64()),
        Val::OptNone => "none".to_string(),
        Val::OptSome(inner) => format_display_val_pivot(inner),
        other => render_public_val(other),
    }
}

/// Hash-indexed `PivotWider` (O(N) instead of O(N^2)).
pub fn op_pivot_wider(
    tbl: VmTable,
    names_from: &str,
    values_from: &str,
    static_cols: &[Ident],
    fill: &Literal,
    final_out_cols: Option<Vec<ColSpec>>,
    cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    let mode = cfg.mode;
    let tv = tbl.into_table_val();
    let (Some(n_idx), Some(v_idx)) = (
        tv.cols.iter().position(|c| c.name == names_from),
        tv.cols.iter().position(|c| c.name == values_from),
    ) else {
        return Err(if mode == VmMode::CoreV01 {
            OpErr::Wrong
        } else {
            OpErr::Failed("pivot_wider: missing names_from/values_from".to_string())
        });
    };

    let key_idxs: Vec<usize> = (0..tv.cols.len())
        .filter(|&i| i != n_idx && i != v_idx)
        .collect();
    let out_cols = final_out_cols.unwrap_or_else(|| {
        let mut cs: Vec<ColSpec> = key_idxs.iter().map(|&i| tv.cols[i].clone()).collect();
        let val_spec = tv.cols[v_idx].clone();
        for sc in static_cols {
            cs.push(ColSpec {
                name: sc.clone(),
                ty: val_spec.ty.clone(),
                tags: val_spec.tags.clone(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
        }
        cs
    });

    let fill_val = eval_literal(fill);
    let col_pos_map: HashMap<&str, usize> = static_cols
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut groups: Vec<(KeyTuple, Vec<Option<Val>>)> = Vec::new();
    let mut g_map: HashMap<KeyTuple, usize> = HashMap::new();

    for r in &tv.rows {
        let kv: Vec<Val> = key_idxs.iter().map(|&i| r.cells[i].clone()).collect();
        let kt = KeyTuple::new(kv);
        let slot = if let Some(&s) = g_map.get(&kt) {
            s
        } else {
            let s = groups.len();
            g_map.insert(kt.clone(), s);
            groups.push((kt, vec![None; static_cols.len()]));
            s
        };
        if mode == VmMode::CoreV01 {
            // CoreV01 matches first occurrence (`find`) and strictly checks `Val::Text`.
            if let Val::Text(col_name) = &r.cells[n_idx]
                && let Some(&pos) = col_pos_map.get(col_name.as_str())
                && groups[slot].1[pos].is_none()
            {
                groups[slot].1[pos] = Some(r.cells[v_idx].clone());
            }
        } else {
            // ExecSurface overwrites with last occurrence and formats display string.
            let col_name = format_display_val_pivot(&r.cells[n_idx]);
            if let Some(&pos) = col_pos_map.get(col_name.as_str()) {
                groups[slot].1[pos] = Some(r.cells[v_idx].clone());
            }
        }
    }

    if mode == VmMode::CoreV01 {
        groups.sort_by(|a, b| val_list_cmp(&a.0.vals, &b.0.vals));
    }

    let out_rows: Vec<TableRow> = groups
        .into_iter()
        .map(|(kt, vals)| {
            let mut cells = kt.vals;
            for v in vals {
                cells.push(v.unwrap_or_else(|| fill_val.clone()));
            }
            TableRow {
                cells,
                group_meta: None,
            }
        })
        .collect();

    Ok(VmTable {
        batches: rows_to_batches(&out_cols, &out_rows, cfg.batch_size),
        cols: out_cols,
    })
}

fn coerce_pivot_cell(val: Val, target: &ScalarTy) -> Val {
    match (&val, target) {
        (Val::OptNone, ScalarTy::Option(_)) => Val::OptNone,
        (Val::OptSome(inner), ScalarTy::Option(t)) => {
            Val::OptSome(Box::new(coerce_pivot_cell(inner.as_ref().clone(), t)))
        }
        (_, ScalarTy::Option(t)) => Val::OptSome(Box::new(coerce_pivot_cell(val, t))),
        (Val::Int(n), ScalarTy::Decimal) => {
            Val::Decimal(n * &crate::core::bigint::BigInt::from(crate::core::bigint::DEC_SCALE))
        }
        (Val::Int(n), ScalarTy::Float) => Val::Float(crate::core::syntax::Float64::from_f64(
            n.to_i64().unwrap_or(0) as f64,
        )),
        (Val::Decimal(d), ScalarTy::Float) => Val::Float(crate::core::syntax::Float64::from_f64(
            render_decimal(d).parse::<f64>().unwrap_or(0.0),
        )),
        _ => val,
    }
}

/// Columnar `PivotLonger` unpivoting `cols` into `(names_to, values_to)` with exact
/// scalar type coercion and sensitivity tag propagation.
pub fn op_pivot_longer(
    tbl: VmTable,
    cols: &[Ident],
    names_to: &str,
    values_to: &str,
    value_ty: &ScalarTy,
    value_tags: &crate::core::syntax::TagSet,
    cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    let tv = tbl.into_table_val();
    let mut melt_idxs = Vec::with_capacity(cols.len());
    let mut eff_val_tags = value_tags.clone();
    for cn in cols {
        let Some(idx) = tv.cols.iter().position(|c| &c.name == cn) else {
            return Err(OpErr::Failed(format!(
                "pivot_longer: missing column `{cn}`"
            )));
        };
        eff_val_tags = eff_val_tags.union(&tv.cols[idx].tags);
        melt_idxs.push(idx);
    }
    let id_idxs: Vec<usize> = (0..tv.cols.len())
        .filter(|i| !melt_idxs.contains(i))
        .collect();

    let mut out_cols: Vec<ColSpec> = id_idxs
        .iter()
        .map(|&i| ColSpec {
            agg_kind: AggKind::Raw,
            ..tv.cols[i].clone()
        })
        .collect();
    out_cols.push(ColSpec {
        name: names_to.to_string(),
        ty: ScalarTy::Text,
        tags: crate::core::syntax::TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    });
    out_cols.push(ColSpec {
        name: values_to.to_string(),
        ty: value_ty.clone(),
        tags: eff_val_tags,
        bucketed: false,
        agg_kind: AggKind::Raw,
    });

    let mut out_rows = Vec::with_capacity(tv.rows.len().saturating_mul(cols.len()));
    for r in &tv.rows {
        let base_ids: Vec<Val> = id_idxs.iter().map(|&i| r.cells[i].clone()).collect();
        for (cn, &mi) in cols.iter().zip(&melt_idxs) {
            let mut cells = Vec::with_capacity(base_ids.len() + 2);
            cells.extend(base_ids.iter().cloned());
            cells.push(Val::Text(cn.clone()));
            cells.push(coerce_pivot_cell(r.cells[mi].clone(), value_ty));
            out_rows.push(TableRow {
                cells,
                group_meta: None,
            });
        }
    }

    Ok(VmTable {
        batches: rows_to_batches(&out_cols, &out_rows, cfg.batch_size),
        cols: out_cols,
    })
}

/// Hash-indexed `Crosstab` returning `Val::DynTable`.
pub fn op_crosstab(
    tbl: VmTable,
    rows_col: &str,
    cols_col: &str,
    values_col: &str,
    fill: &Literal,
    cfg: &OpExecConfig,
) -> Result<Val, OpErr> {
    let mode = cfg.mode;
    let tv = tbl.into_table_val();
    let (Some(ri), Some(ci), Some(vi)) = (
        tv.cols.iter().position(|c| c.name == rows_col),
        tv.cols.iter().position(|c| c.name == cols_col),
        tv.cols.iter().position(|c| c.name == values_col),
    ) else {
        return Err(if mode == VmMode::CoreV01 {
            OpErr::Wrong
        } else {
            OpErr::Failed("crosstab: missing columns".to_string())
        });
    };

    let fill_val = eval_literal(fill);
    if mode == VmMode::CoreV01 {
        let mut r_keys: Vec<Val> = Vec::new();
        let mut r_seen = HashSet::new();
        let mut c_keys: Vec<Val> = Vec::new();
        let mut c_seen = HashSet::new();
        let mut cell_map: HashMap<KeyTuple, Val> = HashMap::new();

        for r in &tv.rows {
            let rv = r.cells[ri].clone();
            let cv = r.cells[ci].clone();
            let r_sk = crate::vm::key::SingleKey::new(rv.clone());
            if r_seen.insert(r_sk) {
                r_keys.push(rv.clone());
            }
            let c_sk = crate::vm::key::SingleKey::new(cv.clone());
            if c_seen.insert(c_sk) {
                c_keys.push(cv.clone());
            }
            let pair_key = KeyTuple::new(vec![rv, cv]);
            cell_map
                .entry(pair_key)
                .or_insert_with(|| r.cells[vi].clone());
        }
        r_keys.sort_by(val_cmp);
        c_keys.sort_by(val_cmp);

        let mut headers = Vec::with_capacity(c_keys.len() + 1);
        headers.push(rows_col.to_string());
        headers.extend(c_keys.iter().map(render_public_val));

        let mut matrix = Vec::with_capacity(r_keys.len());
        for rk in &r_keys {
            let mut row = Vec::with_capacity(c_keys.len() + 1);
            row.push(rk.clone());
            for ck in &c_keys {
                let k = KeyTuple::new(vec![rk.clone(), ck.clone()]);
                row.push(
                    cell_map
                        .get(&k)
                        .cloned()
                        .unwrap_or_else(|| fill_val.clone()),
                );
            }
            matrix.push(row);
        }
        Ok(Val::DynTable {
            headers,
            rows: matrix,
        })
    } else {
        let mut dyn_cols: Vec<String> = Vec::new();
        let mut col_set: HashSet<String> = HashSet::new();
        let mut r_keys: Vec<Val> = Vec::new();
        let mut r_seen = HashSet::new();
        let mut cell_map: HashMap<(crate::vm::key::SingleKey, String), Val> = HashMap::new();

        for r in &tv.rows {
            let rv = r.cells[ri].clone();
            let cname = format_display_val_pivot(&r.cells[ci]);
            if col_set.insert(cname.clone()) {
                dyn_cols.push(cname.clone());
            }
            let r_sk = crate::vm::key::SingleKey::new(rv.clone());
            if r_seen.insert(r_sk.clone()) {
                r_keys.push(rv);
            }
            cell_map
                .entry((r_sk, cname))
                .or_insert_with(|| r.cells[vi].clone());
        }
        dyn_cols.sort();
        r_keys.sort_by(val_cmp);

        let mut headers = vec![rows_col.to_string()];
        headers.extend(dyn_cols.iter().cloned());

        let mut out_rows = Vec::with_capacity(r_keys.len());
        for rk in r_keys {
            let r_sk = crate::vm::key::SingleKey::new(rk.clone());
            let mut cells = vec![rk];
            for dc in &dyn_cols {
                cells.push(
                    cell_map
                        .get(&(r_sk.clone(), dc.clone()))
                        .cloned()
                        .unwrap_or_else(|| fill_val.clone()),
                );
            }
            out_rows.push(cells);
        }
        Ok(Val::DynTable {
            headers,
            rows: out_rows,
        })
    }
}

/// Convert an arbitrary [`BigInt`] shuffle seed deterministically to `u64`,
/// matching Lean `seedFromInt` (two's-complement reduction modulo `2^64`).
#[must_use]
pub fn seed_from_bigint(n: &BigInt) -> u64 {
    if let Some(v) = n.to_i64() {
        return v as u64;
    }
    let two_64 = &BigInt::from(u64::MAX) + &BigInt::one();
    if !n.is_negative() {
        n.rem_euclid(&two_64).and_then(|r| r.to_u64()).unwrap_or(0)
    } else {
        let mag = (-n)
            .rem_euclid(&two_64)
            .and_then(|r| r.to_u64())
            .unwrap_or(0);
        0u64.wrapping_sub(mag)
    }
}

#[inline]
fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Deterministic SplitMix64 Fisher-Yates shuffle shared across Oracle and VM.
pub fn fisher_yates_shuffle<T>(items: &mut [T], seed: u64) {
    let mut state = seed;
    for i in (1..items.len()).rev() {
        let j = (splitmix64_next(&mut state) % ((i as u64) + 1)) as usize;
        items.swap(i, j);
    }
}

/// Deterministic `Shuffle` over columnar batches with identical row ordering to Oracle.
#[must_use]
pub fn op_shuffle(tbl: VmTable, seed: u64, cfg: &OpExecConfig) -> VmTable {
    let out_cols: Vec<ColSpec> = tbl
        .cols
        .iter()
        .map(|c| ColSpec {
            agg_kind: AggKind::Raw,
            ..c.clone()
        })
        .collect();
    let mut coords: Vec<_> = row_coords(&tbl.batches).collect();
    fisher_yates_shuffle(&mut coords, seed);
    VmTable {
        batches: gather_rows(&tbl, &out_cols, &coords, false, cfg.batch_size),
        cols: out_cols,
    }
}

const _: fn(&Val, &Val) -> bool = val_eq;
