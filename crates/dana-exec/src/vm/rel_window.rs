#![forbid(unsafe_code)]

use crate::formats::encode_col_key;
use crate::vm::batch::{BatchBuilder, ColumnBatch};
use crate::vm::budget::{BatchLimits, MemoryReservation, batch_bytes, payload_bytes};
use crate::vm::expr::{CompiledExpr, compile_expr, eval_expr_row};
use crate::vm::rel::{cmp_col_cells, col_indices, col_pos};
use crate::vm::stream::VmError;
use crate::vm::window_sum::WindowSum;
use dana_core::ir::{Code, NamedWin, Order, Parsed, Payload, ScalarTy, TableTy, Win};
use std::cmp::Ordering;
use std::collections::HashMap;

struct WindowInputs {
    flat_refs: Vec<(usize, usize)>,
    args: Vec<Vec<Payload>>,
    part_map: HashMap<Box<[u8]>, Vec<usize>>,
}

fn collect_window_inputs(
    batches: &[ColumnBatch],
    keys: &[usize],
    compiled_args: &[Option<CompiledExpr>],
    total: usize,
    mem: &mut MemoryReservation,
) -> Result<WindowInputs, VmError> {
    let mut flat_refs: Vec<(usize, usize)> = Vec::with_capacity(total);
    let mut args: Vec<Vec<Payload>> = Vec::with_capacity(total);
    let mut part_map: HashMap<Box<[u8]>, Vec<usize>> = HashMap::new();
    let mut key_buf = Vec::with_capacity(64);

    for (bi, b) in batches.iter().enumerate() {
        for r in 0..b.len {
            let mut row_args = Vec::with_capacity(compiled_args.len());
            for ce_opt in compiled_args {
                let p = match ce_opt {
                    Some(ce) => eval_expr_row(ce, b, r)?,
                    None => Payload::None,
                };
                let extra = payload_bytes(&p).saturating_sub(std::mem::size_of::<Payload>());
                if extra > 0 {
                    mem.reserve(extra)?;
                }
                row_args.push(p);
            }
            let flat_idx = flat_refs.len();
            flat_refs.push((bi, r));
            args.push(row_args);

            key_buf.clear();
            for &ki in keys {
                let _ = encode_col_key(&b.cols[ki], r, &mut key_buf);
            }
            if let Some(bucket) = part_map.get_mut(key_buf.as_slice()) {
                bucket.push(flat_idx);
            } else {
                mem.reserve(key_buf.len() + 64)?;
                part_map.insert(key_buf.as_slice().into(), vec![flat_idx]);
            }
        }
    }
    Ok(WindowInputs {
        flat_refs,
        args,
        part_map,
    })
}

fn eval_window_cell(
    w: &Win,
    k: usize,
    rank: usize,
    j: usize,
    group: &[usize],
    args: &[Vec<Payload>],
    sum_slot: &mut Option<(WindowSum, usize)>,
) -> Result<Payload, VmError> {
    let flat_i = group[k];
    match w {
        Win::RowNumber => Ok(Payload::Int(
            (k + 1).try_into().map_err(|_| Code::Arithmetic)?,
        )),
        Win::Rank => Ok(Payload::Int(rank.try_into().map_err(|_| Code::Arithmetic)?)),
        Win::Lag(_) => {
            if k == 0 {
                Ok(Payload::None)
            } else {
                Ok(args[group[k - 1]][j].clone())
            }
        }
        Win::Lead(_) => Ok(group
            .get(k + 1)
            .map_or(Payload::None, |&a| args[a][j].clone())),
        Win::RunningSum(_) => {
            let (sum, _) = sum_slot.as_mut().ok_or(Code::Invalid)?;
            sum.add(&args[flat_i][j])?;
            Ok(sum.sum()?)
        }
        Win::RollingMean(_, width) => {
            if *width == 0 {
                return Err(VmError::Code(Code::Invalid));
            }
            let (sum, count) = sum_slot.as_mut().ok_or(Code::Invalid)?;
            if k >= *width {
                let expired = &args[group[k - width]][j];
                sum.remove(expired)?;
                *count -= usize::from(*expired != Payload::None);
            }
            let next = &args[flat_i][j];
            sum.add(next)?;
            *count += usize::from(*next != Payload::None);
            Ok(sum.mean(*count)?)
        }
    }
}

fn eval_window_partition(
    batches: &[ColumnBatch],
    flat_refs: &[(usize, usize)],
    ord_specs: &[(usize, bool)],
    wins: &[NamedWin],
    args: &[Vec<Payload>],
    mut group: Vec<usize>,
    win_results: &mut [Vec<Payload>],
) -> Result<(), VmError> {
    let compare_rows = |ga: usize, gb: usize| {
        let (bi_a, ra) = flat_refs[ga];
        let (bi_b, rb) = flat_refs[gb];
        for &(ci, desc) in ord_specs {
            let ord = cmp_col_cells(
                &batches[bi_a].cols[ci],
                ra,
                &batches[bi_b].cols[ci],
                rb,
                desc,
            );
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    };
    group.sort_by(|&a, &b| compare_rows(a, b));
    let need_rank = wins.iter().any(|(_, w)| matches!(w, Win::Rank));
    let mut rank = 1;
    let mut sums = wins
        .iter()
        .map(|(_, win)| match win {
            Win::RunningSum(e) | Win::RollingMean(e, _) => {
                Ok(Some((WindowSum::new(e.ty.base)?, 0usize)))
            }
            _ => Ok(None),
        })
        .collect::<Parsed<Vec<_>>>()?;

    for (k, &flat_i) in group.iter().enumerate() {
        if need_rank && k > 0 && compare_rows(group[k - 1], flat_i) != Ordering::Equal {
            rank = k + 1;
        }
        for (j, (_, w)) in wins.iter().enumerate() {
            win_results[flat_i][j] = eval_window_cell(w, k, rank, j, &group, args, &mut sums[j])?;
        }
    }
    Ok(())
}

fn build_window_output(
    batches: &[ColumnBatch],
    out_ty: &TableTy,
    flat_refs: &[(usize, usize)],
    win_results: &[Vec<Payload>],
    batch_size: usize,
    mem: &mut MemoryReservation,
) -> Result<Vec<ColumnBatch>, VmError> {
    let out_tys: Vec<ScalarTy> = out_ty.fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(out_tys, batch_size.max(1));
    let mut out = Vec::new();
    let mut row_buf = Vec::with_capacity(out_ty.fields.len());
    for (flat_i, &(bi, r)) in flat_refs.iter().enumerate() {
        row_buf.clear();
        for col in &batches[bi].cols {
            row_buf.push(col.get_payload(r));
        }
        row_buf.extend(win_results[flat_i].iter().cloned());
        bb.push_payloads(&row_buf);
        if bb.is_full()
            && let Some(full) = bb.flush()
        {
            mem.reserve(batch_bytes(&full))?;
            out.push(full);
        }
    }
    if let Some(rem) = bb.flush() {
        mem.reserve(batch_bytes(&rem))?;
        out.push(rem);
    }
    Ok(out)
}

pub fn eval_window(
    batches: &[ColumnBatch],
    in_ty: &TableTy,
    out_ty: &TableTy,
    part_names: &[String],
    orders: &[Order],
    wins: &[NamedWin],
    limits: BatchLimits<'_>,
) -> Result<Vec<ColumnBatch>, VmError> {
    let (batch_size, budget) = (limits.batch_size, limits.budget);
    let keys = col_indices(in_ty, part_names)?;
    let ord_specs: Vec<(usize, bool)> = orders
        .iter()
        .map(|o| {
            let name = match o {
                Order::Asc(n) | Order::Desc(n) => n,
            };
            Ok((col_pos(in_ty, name)?, matches!(o, Order::Desc(_))))
        })
        .collect::<Parsed<Vec<_>>>()?;

    let compiled_args: Vec<Option<_>> = wins
        .iter()
        .map(|(_, w)| match w.arg() {
            Some(e) => Ok(Some(compile_expr(e, &in_ty.fields)?)),
            None => Ok(None),
        })
        .collect::<Parsed<Vec<_>>>()?;

    let total: usize = batches.iter().map(|b| b.len).sum();
    if total == 0 {
        return Ok(Vec::new());
    }

    let mut mem = budget.reservation();
    let base_cost = total
        .saturating_mul(std::mem::size_of::<(usize, usize)>() + std::mem::size_of::<usize>())
        .saturating_add(
            total
                .saturating_mul(wins.len())
                .saturating_mul(std::mem::size_of::<Payload>() * 2),
        );
    mem.reserve(base_cost)?;

    let inputs = collect_window_inputs(batches, &keys, &compiled_args, total, &mut mem)?;
    let mut win_results: Vec<Vec<Payload>> = vec![vec![Payload::None; wins.len()]; total];
    for (_, group) in inputs.part_map {
        eval_window_partition(
            batches,
            &inputs.flat_refs,
            &ord_specs,
            wins,
            &inputs.args,
            group,
            &mut win_results,
        )?;
    }

    build_window_output(
        batches,
        out_ty,
        &inputs.flat_refs,
        &win_results,
        batch_size,
        &mut mem,
    )
}
