#![forbid(unsafe_code)]

use crate::formats::{encode_batch_key_row, encode_col_key};
use crate::secret::os_random_bytes;
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch};
use crate::vm::budget::{
    BatchLimits, GuardedBatches, MemoryReservation, VmMemoryBudget, batch_bytes, payload_bytes,
};
use crate::vm::expr::{compile_expr, eval_expr_row};
use crate::vm::stream::VmError;
use crate::vm::window_sum::WindowSum;
use dana_core::ir::{Code, Field, Kind, NamedWin, Order, Parsed, Payload, ScalarTy, TableTy, Win};
use dana_core::oracle::scalar::compare;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub(crate) fn col_pos(t: &TableTy, name: &str) -> Parsed<usize> {
    t.fields
        .iter()
        .position(|f| f.name == name)
        .ok_or(Code::Invalid)
}

pub(crate) fn col_indices(t: &TableTy, names: &[String]) -> Parsed<Vec<usize>> {
    names.iter().map(|n| col_pos(t, n)).collect()
}

pub fn eval_sort(
    batches: &[ColumnBatch],
    in_ty: &TableTy,
    orders: &[Order],
    batch_size: usize,
    budget: &VmMemoryBudget,
) -> Result<Vec<ColumnBatch>, VmError> {
    let ord_specs: Vec<(usize, bool)> = orders
        .iter()
        .map(|o| {
            let name = match o {
                Order::Asc(n) | Order::Desc(n) => n,
            };
            Ok((col_pos(in_ty, name)?, matches!(o, Order::Desc(_))))
        })
        .collect::<Parsed<Vec<_>>>()?;

    let total: usize = batches.iter().map(|b| b.len).sum();
    if total == 0 {
        return Ok(Vec::new());
    }
    let mut mem = budget.reservation();
    mem.reserve(total.saturating_mul(std::mem::size_of::<(usize, usize)>()))?;
    let mut flat_refs: Vec<(usize, usize)> = Vec::with_capacity(total);
    for (bi, b) in batches.iter().enumerate() {
        for r in 0..b.len {
            flat_refs.push((bi, r));
        }
    }

    flat_refs.sort_by(|&(bi_a, ra), &(bi_b, rb)| {
        for &(ci, desc) in &ord_specs {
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
    });

    emit_reordered_budgeted(batches, &in_ty.fields, &flat_refs, batch_size, &mut mem)
}

fn cmp_col_cells(col_a: &Column, ra: usize, col_b: &Column, rb: usize, desc: bool) -> Ordering {
    let va = col_a.is_valid(ra);
    let vb = col_b.is_valid(rb);
    match (va, vb) {
        (false, false) => Ordering::Equal,
        (false, true) => Ordering::Greater,
        (true, false) => Ordering::Less,
        (true, true) => {
            let ord = compare(&col_a.get_payload(ra), &col_b.get_payload(rb));
            if desc { ord.reverse() } else { ord }
        }
    }
}

fn emit_reordered_budgeted(
    batches: &[ColumnBatch],
    fields: &[Field],
    refs: &[(usize, usize)],
    batch_size: usize,
    mem: &mut MemoryReservation,
) -> Result<Vec<ColumnBatch>, VmError> {
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(tys, batch_size.max(1));
    let mut out = Vec::new();
    for &(bi, r) in refs {
        bb.push_batch_row(&batches[bi], r);
        if bb.is_full()
            && let Some(b) = bb.flush()
        {
            mem.reserve(batch_bytes(&b))?;
            out.push(b);
        }
    }
    if let Some(b) = bb.flush() {
        mem.reserve(batch_bytes(&b))?;
        out.push(b);
    }
    Ok(out)
}

fn emit_reordered(
    batches: &[ColumnBatch],
    fields: &[Field],
    refs: &[(usize, usize)],
    batch_size: usize,
) -> Parsed<Vec<ColumnBatch>> {
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(tys, batch_size.max(1));
    let mut out = Vec::new();
    for &(bi, r) in refs {
        bb.push_batch_row(&batches[bi], r);
        if bb.is_full()
            && let Some(b) = bb.flush()
        {
            out.push(b);
        }
    }
    if let Some(b) = bb.flush() {
        out.push(b);
    }
    Ok(out)
}

pub fn eval_shuffle_checked(
    batches: &[ColumnBatch],
    in_ty: &TableTy,
    perm: &[usize],
    batch_size: usize,
) -> Parsed<Vec<ColumnBatch>> {
    let total: usize = batches.iter().map(|b| b.len).sum();
    if perm.len() != total {
        return Err(Code::Invalid);
    }
    let mut refs = Vec::with_capacity(total);
    let mut flat_map: Vec<(usize, usize)> = Vec::with_capacity(total);
    for (bi, b) in batches.iter().enumerate() {
        for r in 0..b.len {
            flat_map.push((bi, r));
        }
    }
    let mut seen = vec![false; total];
    for &p in perm {
        let Some(slot) = seen.get_mut(p) else {
            return Err(Code::Invalid);
        };
        if *slot {
            return Err(Code::Invalid);
        }
        *slot = true;
        refs.push(flat_map[p]);
    }
    emit_reordered(batches, &in_ty.fields, &refs, batch_size)
}

pub fn eval_shuffle_live(
    batches: &[ColumnBatch],
    in_ty: &TableTy,
    batch_size: usize,
    budget: &VmMemoryBudget,
) -> Result<Vec<ColumnBatch>, String> {
    let total: usize = batches.iter().map(|b| b.len).sum();
    let mut mem = budget.reservation();
    mem.reserve(total.saturating_mul(std::mem::size_of::<(usize, usize)>()))
        .map_err(VmError::into_message)?;
    let mut refs: Vec<(usize, usize)> = Vec::with_capacity(total);
    for (bi, b) in batches.iter().enumerate() {
        for r in 0..b.len {
            refs.push((bi, r));
        }
    }
    for i in (1..refs.len()).rev() {
        let j = random_usize_below(i + 1)?;
        refs.swap(i, j);
    }
    emit_reordered_budgeted(batches, &in_ty.fields, &refs, batch_size, &mut mem)
        .map_err(VmError::into_message)
}

fn random_usize_below(bound: usize) -> Result<usize, String> {
    let bound_u64 = bound as u64;
    let limit = u64::MAX - (u64::MAX % bound_u64);
    let mut raw = [0u8; 8];
    loop {
        os_random_bytes(&mut raw).map_err(|e| format!("CSPRNG failed during shuffle: {e}"))?;
        let val = u64::from_le_bytes(raw);
        if val < limit {
            return Ok((val % bound_u64) as usize);
        }
    }
}

pub struct RightJoinIndex {
    kind: Kind,
    right_batches: Rc<GuardedBatches>,
    l_idx: Vec<usize>,
    r_rest: Vec<usize>,
    r_map: HashMap<Box<[u8]>, Vec<(usize, usize)>>,
    out_tys: Vec<ScalarTy>,
    left_len: usize,
    batch_size: usize,
    _mem: MemoryReservation,
}

pub(crate) struct JoinProbeScratch {
    key_buf: Vec<u8>,
    row_buf: Vec<Payload>,
    left_row_cache: Vec<Payload>,
    bb_mem: MemoryReservation,
}

impl JoinProbeScratch {
    pub(crate) fn take_mem(&mut self, budget: &VmMemoryBudget) -> MemoryReservation {
        std::mem::replace(&mut self.bb_mem, budget.reservation())
    }
}

fn slot_bytes(ty: ScalarTy) -> usize {
    let base = match ty.base {
        dana_core::ir::Base::Int
        | dana_core::ir::Base::Float
        | dana_core::ir::Base::Timestamp
        | dana_core::ir::Base::Duration => 8,
        dana_core::ir::Base::Decimal => 16,
        dana_core::ir::Base::Date => 4,
        dana_core::ir::Base::Bool => 1,
        dana_core::ir::Base::Text | dana_core::ir::Base::Bytes => std::mem::size_of::<usize>(),
    };
    base + usize::from(ty.nullable)
}

fn payloads_row_bytes(row: &[Payload], tys: &[ScalarTy]) -> usize {
    let mut total = 0usize;
    for (p, &ty) in row.iter().zip(tys) {
        total = total.saturating_add(slot_bytes(ty));
        match p {
            Payload::Text(s) => total = total.saturating_add(s.len()),
            Payload::Bytes(b) => total = total.saturating_add(b.len()),
            _ => {}
        }
    }
    total.max(1)
}

fn batch_row_bytes(batch: &ColumnBatch, row: usize) -> usize {
    let mut total = 0usize;
    for col in &batch.cols {
        total = total.saturating_add(slot_bytes(col.ty));
        if col.is_valid(row) {
            match &col.data {
                crate::vm::batch::ColumnData::Text { .. } => {
                    total = total.saturating_add(col.data.text_at(row).map_or(0, str::len));
                }
                crate::vm::batch::ColumnData::Bytes { .. } => {
                    total = total.saturating_add(col.data.bytes_at(row).map_or(0, <[u8]>::len));
                }
                _ => {}
            }
        }
    }
    total.max(1)
}

impl RightJoinIndex {
    pub fn build(
        kind: Kind,
        right_batches: Rc<GuardedBatches>,
        left_ty: &TableTy,
        right_ty: &TableTy,
        out_ty: &TableTy,
        key_names: &[String],
        limits: BatchLimits<'_>,
    ) -> Result<Self, VmError> {
        let (batch_size, budget) = (limits.batch_size, limits.budget);
        let l_idx = col_indices(left_ty, key_names)?;
        let r_idx = col_indices(right_ty, key_names)?;
        let r_rest: Vec<usize> = (0..right_ty.fields.len())
            .filter(|j| !r_idx.contains(j))
            .collect();

        let mut mem = budget.reservation();
        let mut r_map: HashMap<Box<[u8]>, Vec<(usize, usize)>> = HashMap::new();
        let mut key_buf = Vec::with_capacity(64);
        for (rbi, rb) in right_batches.iter().enumerate() {
            for rr in 0..rb.len {
                key_buf.clear();
                if encode_batch_key_row(&rb.cols, &r_idx, rr, &mut key_buf) {
                    if let Some(bucket) = r_map.get_mut(key_buf.as_slice()) {
                        mem.reserve(std::mem::size_of::<(usize, usize)>())?;
                        bucket.push((rbi, rr));
                    } else {
                        mem.reserve(key_buf.len() + 64 + std::mem::size_of::<(usize, usize)>())?;
                        r_map.insert(key_buf.as_slice().into(), vec![(rbi, rr)]);
                    }
                }
            }
        }
        let out_tys = out_ty.fields.iter().map(|f| f.ty).collect();
        Ok(Self {
            kind,
            right_batches,
            l_idx,
            r_rest,
            r_map,
            out_tys,
            left_len: left_ty.fields.len(),
            batch_size: batch_size.max(1),
            _mem: mem,
        })
    }

    pub(crate) fn budget(&self) -> &VmMemoryBudget {
        self._mem.budget()
    }

    pub(crate) fn new_probe_builder(&self) -> BatchBuilder {
        BatchBuilder::new(self.out_tys.clone(), self.batch_size)
    }

    pub(crate) fn new_probe_scratch(&self) -> JoinProbeScratch {
        JoinProbeScratch {
            key_buf: Vec::with_capacity(64),
            row_buf: Vec::with_capacity(self.out_tys.len()),
            left_row_cache: Vec::with_capacity(self.left_len),
            bb_mem: self._mem.budget().reservation(),
        }
    }

    fn reserve_probe_row<R>(
        &self,
        row_bytes: usize,
        bb: &mut BatchBuilder,
        scratch: &mut JoinProbeScratch,
        emit: &mut impl FnMut(ColumnBatch, MemoryReservation) -> Result<R, VmError>,
    ) -> Result<bool, VmError>
    where
        R: crate::vm::stream::IntoPushFlow,
    {
        use crate::vm::stream::PushFlow;
        if scratch.bb_mem.reserve(row_bytes).is_err() {
            if !bb.is_empty()
                && let Some(full) = bb.flush()
            {
                let flushed_mem = scratch.take_mem(self.budget());
                if emit(full, flushed_mem)?.into_push_flow() == PushFlow::Done {
                    return Ok(true);
                }
            }
            scratch.bb_mem.reserve(row_bytes)?;
        }
        Ok(false)
    }

    pub(crate) fn probe_batch<R>(
        &self,
        lb: &ColumnBatch,
        bb: &mut BatchBuilder,
        scratch: &mut JoinProbeScratch,
        emit: &mut impl FnMut(ColumnBatch, MemoryReservation) -> Result<R, VmError>,
    ) -> Result<(), VmError>
    where
        R: crate::vm::stream::IntoPushFlow,
    {
        use crate::vm::stream::PushFlow;
        for lr in 0..lb.len {
            scratch.key_buf.clear();
            let valid_key = encode_batch_key_row(&lb.cols, &self.l_idx, lr, &mut scratch.key_buf);
            let matches = if valid_key {
                self.r_map
                    .get(scratch.key_buf.as_slice())
                    .map(Vec::as_slice)
            } else {
                None
            };
            let matched = matches.is_some_and(|m| !m.is_empty());

            match self.kind {
                Kind::Semi => {
                    if matched {
                        let rb = batch_row_bytes(lb, lr);
                        if self.reserve_probe_row(rb, bb, scratch, emit)? {
                            return Ok(());
                        }
                        bb.push_batch_row(lb, lr);
                    }
                }
                Kind::Anti => {
                    if !matched {
                        let rb = batch_row_bytes(lb, lr);
                        if self.reserve_probe_row(rb, bb, scratch, emit)? {
                            return Ok(());
                        }
                        bb.push_batch_row(lb, lr);
                    }
                }
                _ => {
                    scratch.left_row_cache.clear();
                    for col in &lb.cols {
                        scratch.left_row_cache.push(col.get_payload(lr));
                    }
                    if let Some(ms) = matches {
                        for &(rbi, rr) in ms {
                            scratch.row_buf.clear();
                            scratch
                                .row_buf
                                .extend(scratch.left_row_cache.iter().cloned());
                            for &rj in &self.r_rest {
                                scratch
                                    .row_buf
                                    .push(self.right_batches[rbi].cols[rj].get_payload(rr));
                            }
                            let rb = payloads_row_bytes(&scratch.row_buf, &self.out_tys);
                            if self.reserve_probe_row(rb, bb, scratch, emit)? {
                                return Ok(());
                            }
                            bb.push_payloads(&scratch.row_buf);
                            if bb.is_full()
                                && let Some(full) = bb.flush()
                            {
                                let flushed_mem = scratch.take_mem(self.budget());
                                if emit(full, flushed_mem)?.into_push_flow() == PushFlow::Done {
                                    return Ok(());
                                }
                            }
                        }
                    } else if self.kind.outer() {
                        scratch.row_buf.clear();
                        scratch
                            .row_buf
                            .extend(scratch.left_row_cache.iter().cloned());
                        scratch
                            .row_buf
                            .resize(self.left_len + self.r_rest.len(), Payload::None);
                        let rb = payloads_row_bytes(&scratch.row_buf, &self.out_tys);
                        if self.reserve_probe_row(rb, bb, scratch, emit)? {
                            return Ok(());
                        }
                        bb.push_payloads(&scratch.row_buf);
                    }
                }
            }
            if bb.is_full()
                && let Some(full) = bb.flush()
            {
                let flushed_mem = scratch.take_mem(self.budget());
                if emit(full, flushed_mem)?.into_push_flow() == PushFlow::Done {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    pub fn probe(
        &self,
        left_batches: &[ColumnBatch],
        budget: &VmMemoryBudget,
    ) -> Result<GuardedBatches, VmError> {
        let mut bb = self.new_probe_builder();
        let mut scratch = self.new_probe_scratch();
        let mut mem = budget.reservation();
        let mut out = Vec::new();
        for lb in left_batches {
            self.probe_batch::<()>(lb, &mut bb, &mut scratch, &mut |full, flushed_mem| {
                mem.absorb(flushed_mem);
                out.push(full);
                Ok(())
            })?;
        }
        if let Some(rem) = bb.flush() {
            mem.absorb(scratch.take_mem(self.budget()));
            out.push(rem);
        }
        Ok(GuardedBatches::new(out, mem))
    }
}

pub fn eval_wider(
    batches: &[ColumnBatch],
    in_ty: &TableTy,
    out_ty: &TableTy,
    name_col: &str,
    val_col: &str,
    pivot_cols: &[String],
    limits: BatchLimits<'_>,
) -> Result<Vec<ColumnBatch>, VmError> {
    let (batch_size, budget) = (limits.batch_size, limits.budget);
    let a = col_pos(in_ty, name_col)?;
    let b = col_pos(in_ty, val_col)?;
    let keep: Vec<usize> = (0..in_ty.fields.len())
        .filter(|&i| i != a && i != b)
        .collect();

    let mut mem = budget.reservation();
    let mut group_map: HashMap<Box<[u8]>, usize> = HashMap::new();
    let mut rows_out: Vec<Vec<Payload>> = Vec::new();
    let mut seen_cells: HashSet<(usize, usize)> = HashSet::new();
    let mut key_buf = Vec::with_capacity(64);

    for batch in batches {
        for r in 0..batch.len {
            let Payload::Text(col_name) = batch.cols[a].get_payload(r) else {
                return Err(VmError::Code(Code::Pivot));
            };
            let pj = pivot_cols
                .iter()
                .position(|c| *c == col_name)
                .ok_or(Code::Pivot)?;
            key_buf.clear();
            let _ = encode_batch_key_row(&batch.cols, &keep, r, &mut key_buf);
            let gi = if let Some(&idx) = group_map.get(key_buf.as_slice()) {
                idx
            } else {
                let mut row = Vec::with_capacity(keep.len() + pivot_cols.len());
                let mut row_bytes = key_buf.len() + 64;
                for &ki in &keep {
                    let p = batch.cols[ki].get_payload(r);
                    row_bytes += payload_bytes(&p);
                    row.push(p);
                }
                row_bytes += pivot_cols.len() * std::mem::size_of::<Payload>();
                mem.reserve(row_bytes)?;
                row.resize(keep.len() + pivot_cols.len(), Payload::None);
                let idx = rows_out.len();
                group_map.insert(key_buf.as_slice().into(), idx);
                rows_out.push(row);
                idx
            };
            if !seen_cells.insert((gi, pj)) {
                return Err(VmError::Code(Code::Pivot));
            }
            let val = batch.cols[b].get_payload(r);
            mem.reserve(payload_bytes(&val) + 24)?;
            rows_out[gi][keep.len() + pj] = val;
        }
    }

    let out_tys: Vec<ScalarTy> = out_ty.fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(out_tys, batch_size.max(1));
    let mut out = Vec::new();
    for r in rows_out {
        bb.push_payloads(&r);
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

pub fn eval_longer_batch(
    batch: &ColumnBatch,
    in_ty: &TableTy,
    out_ty: &TableTy,
    melt_cols: &[String],
) -> Parsed<Vec<ColumnBatch>> {
    let idx = col_indices(in_ty, melt_cols)?;
    let keep: Vec<usize> = (0..in_ty.fields.len())
        .filter(|i| !idx.contains(i))
        .collect();
    let out_tys: Vec<ScalarTy> = out_ty.fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(out_tys, (batch.len * melt_cols.len()).max(1));
    let mut out = Vec::new();
    let mut row_buf = Vec::with_capacity(keep.len() + 2);
    for r in 0..batch.len {
        for (name, &ci) in melt_cols.iter().zip(&idx) {
            row_buf.clear();
            for &ki in &keep {
                row_buf.push(batch.cols[ki].get_payload(r));
            }
            row_buf.push(Payload::Text(name.clone()));
            row_buf.push(batch.cols[ci].get_payload(r));
            bb.push_payloads(&row_buf);
            if bb.is_full()
                && let Some(full) = bb.flush()
            {
                out.push(full);
            }
        }
    }
    if let Some(rem) = bb.flush() {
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

    let mut flat_refs: Vec<(usize, usize)> = Vec::with_capacity(total);
    let mut args: Vec<Vec<Payload>> = Vec::with_capacity(total);
    let mut part_map: HashMap<Box<[u8]>, Vec<usize>> = HashMap::new();
    let mut key_buf = Vec::with_capacity(64);

    for (bi, b) in batches.iter().enumerate() {
        for r in 0..b.len {
            let mut row_args = Vec::with_capacity(wins.len());
            for ce_opt in &compiled_args {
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
            for &ki in &keys {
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

    let mut win_results: Vec<Vec<Payload>> = vec![vec![Payload::None; wins.len()]; total];
    let need_rank = wins.iter().any(|(_, w)| matches!(w, Win::Rank));
    for (_, mut group) in part_map {
        let compare_rows = |ga: usize, gb: usize| {
            let (bi_a, ra) = flat_refs[ga];
            let (bi_b, rb) = flat_refs[gb];
            for &(ci, desc) in &ord_specs {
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
                let val = match w {
                    Win::RowNumber => {
                        Payload::Int((k + 1).try_into().map_err(|_| Code::Arithmetic)?)
                    }
                    Win::Rank => Payload::Int(rank.try_into().map_err(|_| Code::Arithmetic)?),
                    Win::Lag(_) => {
                        if k == 0 {
                            Payload::None
                        } else {
                            args[group[k - 1]][j].clone()
                        }
                    }
                    Win::Lead(_) => group
                        .get(k + 1)
                        .map_or(Payload::None, |&a| args[a][j].clone()),
                    Win::RunningSum(_) => {
                        let (sum, _) = sums[j].as_mut().ok_or(Code::Invalid)?;
                        sum.add(&args[flat_i][j])?;
                        sum.sum()?
                    }
                    Win::RollingMean(_, width) => {
                        if *width == 0 {
                            return Err(VmError::Code(Code::Invalid));
                        }
                        let (sum, count) = sums[j].as_mut().ok_or(Code::Invalid)?;
                        if k >= *width {
                            let expired = &args[group[k - width]][j];
                            sum.remove(expired)?;
                            *count -= usize::from(*expired != Payload::None);
                        }
                        let next = &args[flat_i][j];
                        sum.add(next)?;
                        *count += usize::from(*next != Payload::None);
                        sum.mean(*count)?
                    }
                };
                win_results[flat_i][j] = val;
            }
        }
    }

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
