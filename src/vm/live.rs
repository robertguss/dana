#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::ir::fixtures::sink_steps;
use crate::ir::{Adapter, Arm, Code, MacEntry, Op, Program, TableTy};
use crate::plan::PlanAnalysis;
use crate::vm::agg::{HashAggregateState, SummaryResult, eval_suppress};
use crate::vm::batch::ColumnBatch;
use crate::vm::optimize::{ParquetScanOpt, optimize_parquet_read};
use crate::vm::plan_exec::{LiveHost, LiveSinkWriter, SourceCallbacks, build_step_consumer};
use crate::vm::rel::{RightJoinIndex, col_indices, col_pos, eval_sort, eval_wider, eval_window};
use crate::vm::stream::{
    BatchConsumer, MacLookup, ProjectConsumer, SummarizeConsumer, TeeConsumer, VmError,
    push_batches_through,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

struct LiveSinkConsumer {
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
}

impl BatchConsumer for LiveSinkConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let mut guard = self.writer.borrow_mut();
        let w = guard
            .as_mut()
            .ok_or_else(|| VmError::Host("sink writer already finished".to_owned()))?;
        w.write_batch(&batch)
    }

    fn finish(&mut self) -> Result<(), VmError> {
        Ok(())
    }
}

type BatchSlot = Rc<RefCell<Option<Rc<Vec<ColumnBatch>>>>>;

struct MatCollectConsumer {
    slot: BatchSlot,
    buf: Vec<ColumnBatch>,
}

struct DiscardConsumer;

impl BatchConsumer for DiscardConsumer {
    fn push(&mut self, _: ColumnBatch) -> Result<(), VmError> {
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        Ok(())
    }
}

impl MatCollectConsumer {
    fn new(slot: BatchSlot) -> Self {
        Self {
            slot,
            buf: Vec::new(),
        }
    }
}

impl BatchConsumer for MatCollectConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        if !batch.is_empty() {
            self.buf.push(batch);
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        *self.slot.borrow_mut() = Some(Rc::new(std::mem::take(&mut self.buf)));
        Ok(())
    }
}

struct SinkCell {
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
}

fn is_stream_unary(op: &Op) -> bool {
    matches!(
        op,
        Op::Where(..)
            | Op::Select(..)
            | Op::Drop(..)
            | Op::Rename(..)
            | Op::Derive(..)
            | Op::Limit(..)
            | Op::Redact(..)
            | Op::Pseudonymize(..)
            | Op::Declassify(..)
            | Op::Longer(..)
            | Op::Distinct(..)
            | Op::Dedupe(..)
    )
}

pub fn execute_live_program(
    p: &Program,
    host: &mut dyn LiveHost,
    batch_size: usize,
) -> Result<(), VmError> {
    let n_steps = p.plans.len();
    let active = sink_steps(p);
    let opts: Vec<ParquetScanOpt> = (0..p.sources.len())
        .map(|si| {
            if matches!(p.sources[si].ty.0, Adapter::File(ref path) if path.to_ascii_lowercase().ends_with(".parquet"))
            {
                optimize_parquet_read(p, si)
            } else {
                ParquetScanOpt::default()
            }
        })
        .collect();

    let eff_tys = compute_effective_tys(p, &opts);
    let mut secrets: BTreeMap<String, Rc<SecretBuf>> = BTreeMap::new();
    let macs = host.macs();
    for &step in &active {
        let plan = &p.plans[step];
        if macs.is_none()
            && let Op::Pseudonymize(_, _, key, _) = &plan.1
            && !secrets.contains_key(key)
        {
            let s = host
                .secret(key)
                .ok_or_else(|| VmError::Host(format!("missing runtime secret key '{key}'")))?;
            secrets.insert(key.clone(), s);
        }
    }

    let mut sink_cells = Vec::with_capacity(p.sinks.len());
    for si in 0..p.sinks.len() {
        let w = host.open_sink(si)?;
        sink_cells.push(SinkCell {
            writer: Rc::new(RefCell::new(Some(w))),
        });
    }

    let mut step_consumers: Vec<Vec<usize>> = vec![Vec::new(); n_steps];
    for &pi in &active {
        for dep in p.plans[pi].1.parents() {
            step_consumers[dep].push(pi);
        }
    }
    let mut step_sinks: Vec<Vec<usize>> = vec![Vec::new(); n_steps];
    for (si, sink) in p.sinks.iter().enumerate() {
        step_sinks[sink.plan].push(si);
    }

    let sql_plan = host.sql_plan().cloned();

    let mut must_mat = vec![false; n_steps];
    for &pi in &active {
        let plan = &p.plans[pi];
        if sql_plan
            .as_ref()
            .is_some_and(|a| a.is_absorbed(pi) || a.group_for_root(pi).is_some())
        {
            continue;
        }
        match &plan.1 {
            Op::Sort(j, _) | Op::Window(j, ..) | Op::Wider(j, ..) | Op::Shuffle(j) => {
                must_mat[*j] = true;
            }
            Op::Join(_, a, b, _) | Op::Union(a, b) => {
                must_mat[*a] = true;
                must_mat[*b] = true;
            }
            Op::Groups(j, ..) | Op::Cells(j, ..) => {
                must_mat[*j] = true;
            }
            _ => {}
        }
    }
    for si in 0..p.sources.len() {
        let ok_steps: Vec<usize> = p
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| {
                (active.contains(&pi) && pl.1 == Op::Read(si, Arm::Ok)).then_some(pi)
            })
            .collect();
        let bad_steps: Vec<usize> = p
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| {
                (active.contains(&pi) && pl.1 == Op::Read(si, Arm::Bad)).then_some(pi)
            })
            .collect();
        if ok_steps.len() > 1 {
            for &pi in &ok_steps {
                must_mat[pi] = true;
            }
        }
        if bad_steps.len() > 1 {
            for &pi in &bad_steps {
                must_mat[pi] = true;
            }
        }
        if let (Some(&ok_i), Some(&bad_i)) = (ok_steps.first(), bad_steps.first()) {
            let mut ok_reach = BTreeSet::new();
            let mut bad_reach = BTreeSet::new();
            collect_downstream(ok_i, &step_consumers, &mut ok_reach);
            collect_downstream(bad_i, &step_consumers, &mut bad_reach);
            if ok_reach.intersection(&bad_reach).next().is_some() {
                must_mat[bad_i] = true;
            }
        }
    }

    let needed_people = collect_needed_people(p, &eff_tys, &active)?;
    let mat_slots: Vec<BatchSlot> = (0..n_steps).map(|_| Rc::new(RefCell::new(None))).collect();
    let summary_slots: Vec<Option<Rc<RefCell<Option<SummaryResult>>>>> = (0..n_steps)
        .map(|i| {
            needed_people
                .contains_key(&i)
                .then(|| Rc::new(RefCell::new(None)))
        })
        .collect();

    let mut read_done: Vec<[bool; 2]> = vec![[false, false]; p.sources.len()];
    let mut step_done = vec![false; n_steps];
    let mut sink_done = vec![false; p.sinks.len()];
    if let Some(ref analysis) = sql_plan {
        for (i, done) in step_done.iter_mut().enumerate() {
            if analysis.is_absorbed(i) {
                *done = true;
            }
        }
    }

    let mut ctx = BuildCtx {
        p,
        eff_tys: &eff_tys,
        secrets: &secrets,
        macs,
        sql_plan: sql_plan.as_ref(),
        step_consumers: &step_consumers,
        step_sinks: &step_sinks,
        sink_cells: &sink_cells,
        must_mat: &must_mat,
        needed_people: &needed_people,
        summary_slots: &summary_slots,
        mat_slots: &mat_slots,
        step_done: &mut step_done,
        sink_done: &mut sink_done,
        batch_size,
    };

    for &i in &active {
        if ctx.step_done[i] {
            continue;
        }
        if let Some(group) = sql_plan.as_ref().and_then(|a| a.group_for_root(i)) {
            let mut downstream = ctx.build_downstream(i)?;
            let mut push = |batch: ColumnBatch| -> Result<(), VmError> { downstream.push(batch) };
            host.execute_sql_group(group, &mut push)?;
            downstream.finish()?;
            continue;
        }
        match &p.plans[i].1 {
            Op::Read(src_idx, arm) => {
                let is_bad = *arm == Arm::Bad;
                if read_done[*src_idx][usize::from(is_bad)] {
                    continue;
                }
                let ok_steps: Vec<usize> = p
                    .plans
                    .iter()
                    .enumerate()
                    .filter_map(|(pi, pl)| {
                        (active.contains(&pi) && pl.1 == Op::Read(*src_idx, Arm::Ok)).then_some(pi)
                    })
                    .collect();
                let bad_steps: Vec<usize> = p
                    .plans
                    .iter()
                    .enumerate()
                    .filter_map(|(pi, pl)| {
                        (active.contains(&pi) && pl.1 == Op::Read(*src_idx, Arm::Bad)).then_some(pi)
                    })
                    .collect();

                let ok_slot_collect = Rc::new(RefCell::new(None));
                let bad_slot_collect = Rc::new(RefCell::new(None));

                let mut ok_consumer: Option<Box<dyn BatchConsumer>> = if ok_steps.is_empty() {
                    None
                } else if ok_steps.len() == 1 {
                    Some(ctx.build_downstream(ok_steps[0])?)
                } else {
                    Some(Box::new(MatCollectConsumer::new(Rc::clone(
                        &ok_slot_collect,
                    ))))
                };

                let mut bad_consumer: Option<Box<dyn BatchConsumer>> = if bad_steps.is_empty() {
                    None
                } else if bad_steps.len() == 1 {
                    Some(ctx.build_downstream(bad_steps[0])?)
                } else {
                    Some(Box::new(MatCollectConsumer::new(Rc::clone(
                        &bad_slot_collect,
                    ))))
                };

                let mut push_ok = |batch: ColumnBatch| -> Result<(), VmError> {
                    if let Some(c) = ok_consumer.as_mut() {
                        c.push(batch)?;
                    }
                    Ok(())
                };
                let mut push_bad = |batch: ColumnBatch| -> Result<(), VmError> {
                    if let Some(c) = bad_consumer.as_mut() {
                        c.push(batch)?;
                    }
                    Ok(())
                };

                host.read_source(
                    *src_idx,
                    &p.sources[*src_idx],
                    &opts[*src_idx],
                    SourceCallbacks {
                        on_ok: (!ok_steps.is_empty()).then_some(&mut push_ok),
                        on_bad: (!bad_steps.is_empty()).then_some(&mut push_bad),
                    },
                )?;
                if let Some(mut c) = ok_consumer {
                    c.finish()?;
                }
                if let Some(mut c) = bad_consumer {
                    c.finish()?;
                }

                read_done[*src_idx] = [true, true];
                if ok_steps.len() > 1 {
                    let data = ok_slot_collect.borrow_mut().take().unwrap_or_default();
                    for &pi in &ok_steps {
                        ctx.step_done[pi] = true;
                        dispatch_batches(pi, data.clone(), &mut ctx)?;
                    }
                }
                if bad_steps.len() > 1 {
                    let data = bad_slot_collect.borrow_mut().take().unwrap_or_default();
                    for &pi in &bad_steps {
                        ctx.step_done[pi] = true;
                        dispatch_batches(pi, data.clone(), &mut ctx)?;
                    }
                }
            }
            Op::Summarize(j, keys, aggs) => {
                let up = ctx.input_batches(*j, i)?;
                let pcols: Vec<usize> = needed_people
                    .get(&i)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default();
                let mut st = HashAggregateState::new(
                    &eff_tys[*j],
                    &eff_tys[i],
                    keys,
                    aggs,
                    pcols,
                    batch_size,
                )?;
                for b in up.iter() {
                    st.push_batch(b)?;
                }
                let res = st.finish()?;
                let batches = res.batches.clone();
                if let Some(slot) = &summary_slots[i] {
                    *slot.borrow_mut() = Some(res);
                }
                dispatch_batches(i, batches, &mut ctx)?;
            }
            Op::Groups(j, ..) | Op::Cells(j, ..) => {
                let Op::Summarize(base, keys, aggs) = &p.plans[*j].1 else {
                    return Err(VmError::Code(Code::Invalid));
                };
                let summary_ref = summary_slots[*j]
                    .as_ref()
                    .ok_or(VmError::Code(Code::Invalid))?
                    .borrow();
                let summary = summary_ref.as_ref().ok_or(VmError::Code(Code::Invalid))?;
                let batches = eval_suppress(
                    &p.plans[i].1,
                    &eff_tys[*base],
                    keys.len(),
                    aggs,
                    &eff_tys[i],
                    summary,
                    batch_size,
                )?;
                drop(summary_ref);
                dispatch_batches(i, batches, &mut ctx)?;
            }
            Op::Sort(j, order) => {
                let up = ctx.input_batches(*j, i)?;
                let out = eval_sort(&up, &eff_tys[*j], order, batch_size)?;
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Shuffle(j) => {
                let up = ctx.input_batches(*j, i)?;
                let out = host.shuffle(i, &up, &eff_tys[*j], batch_size)?;
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Window(j, names, orders, wins) => {
                let up = ctx.input_batches(*j, i)?;
                let out = eval_window(
                    &up,
                    &eff_tys[*j],
                    &eff_tys[i],
                    names,
                    orders,
                    wins,
                    batch_size,
                )?;
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Wider(j, name, val, cols) => {
                let up = ctx.input_batches(*j, i)?;
                let out = eval_wider(&up, &eff_tys[*j], &eff_tys[i], name, val, cols, batch_size)?;
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Join(kind, a, b, keys) => {
                let left = ctx.input_batches(*a, i)?;
                let right = if a == b {
                    Rc::clone(&left)
                } else {
                    ctx.input_batches(*b, i)?
                };
                let idx = RightJoinIndex::build(
                    *kind,
                    right,
                    &eff_tys[*a],
                    &eff_tys[*b],
                    &eff_tys[i],
                    keys,
                    batch_size,
                )?;
                let out = idx.probe(&left)?;
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Union(a, b) => {
                let left = ctx.input_batches(*a, i)?;
                let right = if a == b {
                    Rc::clone(&left)
                } else {
                    ctx.input_batches(*b, i)?
                };
                let mut combined = Rc::unwrap_or_clone(left);
                match Rc::try_unwrap(right) {
                    Ok(rhs) => combined.extend(rhs),
                    Err(rhs) => combined.extend(rhs.iter().cloned()),
                }
                dispatch_batches(i, combined, &mut ctx)?;
            }
            op if is_stream_unary(op) => {
                let parent = op.parents()[0];
                let up = ctx.input_batches(parent, i)?;
                let next = ctx.build_downstream(i)?;
                let consumer = build_step_consumer(
                    op,
                    &eff_tys[parent],
                    &eff_tys[i],
                    ctx.mac_lookup(),
                    batch_size,
                    next,
                )?;
                push_batches_through(&up, consumer)?;
            }
            _ => return Err(VmError::Code(Code::Invalid)),
        }
    }

    for (si, cell) in sink_cells.into_iter().enumerate() {
        let _ = sink_done[si];
        if let Some(w) = cell.writer.borrow_mut().take() {
            w.finish()?;
        }
    }
    Ok(())
}

struct BuildCtx<'a> {
    p: &'a Program,
    eff_tys: &'a [TableTy],
    secrets: &'a BTreeMap<String, Rc<SecretBuf>>,
    macs: Option<Rc<[MacEntry]>>,
    sql_plan: Option<&'a PlanAnalysis>,
    step_consumers: &'a [Vec<usize>],
    step_sinks: &'a [Vec<usize>],
    sink_cells: &'a [SinkCell],
    must_mat: &'a [bool],
    needed_people: &'a BTreeMap<usize, BTreeSet<usize>>,
    summary_slots: &'a [Option<Rc<RefCell<Option<SummaryResult>>>>],
    mat_slots: &'a [BatchSlot],
    step_done: &'a mut [bool],
    sink_done: &'a mut [bool],
    batch_size: usize,
}

fn make_sink_consumer(
    step_ty: &TableTy,
    sink_ty: &TableTy,
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
) -> Result<Box<dyn BatchConsumer>, VmError> {
    let base: Box<dyn BatchConsumer> = Box::new(LiveSinkConsumer { writer });
    if step_ty.names() == sink_ty.names() {
        Ok(base)
    } else {
        Ok(Box::new(ProjectConsumer::new(step_ty, sink_ty, base)?))
    }
}

fn dispatch_batches(
    step: usize,
    batches: impl Into<Rc<Vec<ColumnBatch>>>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let batches = batches.into();
    for &si in &ctx.step_sinks[step] {
        if !ctx.sink_done[si] {
            ctx.sink_done[si] = true;
            let sink_ty = &ctx.p.sinks[si].ty.1;
            let proj = if ctx.eff_tys[step].names() == sink_ty.names() {
                None
            } else {
                Some(col_indices(&ctx.eff_tys[step], &sink_ty.names())?)
            };
            let mut guard = ctx.sink_cells[si].writer.borrow_mut();
            let w = guard
                .as_mut()
                .ok_or_else(|| VmError::Host("sink writer missing".to_owned()))?;
            for b in batches.iter() {
                if let Some(ref idxs) = proj {
                    let cols = idxs.iter().map(|&ci| b.cols[ci].clone()).collect();
                    let aligned = ColumnBatch::from_cols(cols, b.len);
                    w.write_batch(&aligned)?;
                } else {
                    w.write_batch(b)?;
                }
            }
        }
    }
    if ctx.has_batch_consumer(step, None) {
        *ctx.mat_slots[step].borrow_mut() = Some(batches);
    }
    Ok(())
}

impl BuildCtx<'_> {
    fn mac_lookup(&self) -> MacLookup<'_> {
        match &self.macs {
            Some(macs) => MacLookup::Table(Rc::clone(macs)),
            None => MacLookup::Secrets(self.secrets),
        }
    }

    fn has_batch_consumer(&self, step: usize, except: Option<usize>) -> bool {
        self.step_consumers[step].iter().copied().any(|next| {
            Some(next) != except
                && !self.step_done[next]
                && !matches!(self.p.plans[next].1, Op::Groups(..) | Op::Cells(..))
                && !self
                    .sql_plan
                    .is_some_and(|plan| plan.group_for_root(next).is_some())
        })
    }

    fn input_batches(&self, step: usize, consumer: usize) -> Result<Rc<Vec<ColumnBatch>>, VmError> {
        let batches = if self.has_batch_consumer(step, Some(consumer)) {
            self.mat_slots[step].borrow().clone()
        } else {
            self.mat_slots[step].borrow_mut().take()
        };
        batches.ok_or(VmError::Code(Code::Invalid))
    }

    fn build_downstream(&mut self, step: usize) -> Result<Box<dyn BatchConsumer>, VmError> {
        self.step_done[step] = true;
        let mut branches: Vec<Box<dyn BatchConsumer>> = Vec::new();

        for &si in &self.step_sinks[step] {
            if !self.sink_done[si] {
                self.sink_done[si] = true;
                branches.push(make_sink_consumer(
                    &self.eff_tys[step],
                    &self.p.sinks[si].ty.1,
                    Rc::clone(&self.sink_cells[si].writer),
                )?);
            }
        }

        if self.must_mat[step] {
            branches.push(Box::new(MatCollectConsumer::new(Rc::clone(
                &self.mat_slots[step],
            ))));
        } else {
            for &next_pi in &self.step_consumers[step] {
                if self.step_done[next_pi]
                    || self
                        .sql_plan
                        .is_some_and(|a| a.group_for_root(next_pi).is_some())
                {
                    continue;
                }
                let next_op = &self.p.plans[next_pi].1;
                if is_stream_unary(next_op) {
                    let inner = self.build_downstream(next_pi)?;
                    let c = build_step_consumer(
                        next_op,
                        &self.eff_tys[step],
                        &self.eff_tys[next_pi],
                        self.mac_lookup(),
                        self.batch_size,
                        inner,
                    )?;
                    branches.push(c);
                } else if let Op::Summarize(_, keys, aggs) = next_op {
                    self.step_done[next_pi] = true;
                    let pcols: Vec<usize> = self
                        .needed_people
                        .get(&next_pi)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default();
                    let st = HashAggregateState::new(
                        &self.eff_tys[step],
                        &self.eff_tys[next_pi],
                        keys,
                        aggs,
                        pcols,
                        self.batch_size,
                    )?;
                    let summary_slot = self.summary_slots[next_pi].clone();
                    let next_opt = if summary_slot.is_some() {
                        let has_other_consumer = self.step_consumers[next_pi]
                            .iter()
                            .any(|&c| !matches!(self.p.plans[c].1, Op::Groups(..) | Op::Cells(..)));
                        let mut sink_branches: Vec<Box<dyn BatchConsumer>> = Vec::new();
                        for &si in &self.step_sinks[next_pi] {
                            if !self.sink_done[si] {
                                self.sink_done[si] = true;
                                sink_branches.push(make_sink_consumer(
                                    &self.eff_tys[next_pi],
                                    &self.p.sinks[si].ty.1,
                                    Rc::clone(&self.sink_cells[si].writer),
                                )?);
                            }
                        }
                        if has_other_consumer {
                            sink_branches.push(Box::new(MatCollectConsumer::new(Rc::clone(
                                &self.mat_slots[next_pi],
                            ))));
                        }
                        match sink_branches.len() {
                            0 => None,
                            1 => Some(sink_branches.remove(0)),
                            _ => Some(Box::new(TeeConsumer {
                                branches: sink_branches,
                            }) as Box<dyn BatchConsumer>),
                        }
                    } else {
                        Some(self.build_downstream(next_pi)?)
                    };
                    branches.push(Box::new(SummarizeConsumer::new(st, summary_slot, next_opt)));
                } else {
                    branches.push(Box::new(MatCollectConsumer::new(Rc::clone(
                        &self.mat_slots[step],
                    ))));
                    break;
                }
            }
        }

        match branches.len() {
            0 => Ok(Box::new(DiscardConsumer)),
            1 => Ok(branches.remove(0)),
            _ => Ok(Box::new(TeeConsumer { branches })),
        }
    }
}

fn collect_downstream(start: usize, consumers: &[Vec<usize>], out: &mut BTreeSet<usize>) {
    let mut stack = vec![start];
    while let Some(cur) = stack.pop() {
        for &next in &consumers[cur] {
            if out.insert(next) {
                stack.push(next);
            }
        }
    }
}

fn collect_needed_people(
    p: &Program,
    eff_tys: &[TableTy],
    active: &BTreeSet<usize>,
) -> Result<BTreeMap<usize, BTreeSet<usize>>, VmError> {
    let mut out: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &step in active {
        match &p.plans[step].1 {
            Op::Groups(j, _, person, _) | Op::Cells(j, _, person, _) => {
                if let Some(Op::Summarize(base, _, _)) = p.plans.get(*j).map(|pl| &pl.1) {
                    let ci = col_pos(&eff_tys[*base], person)?;
                    out.entry(*j).or_default().insert(ci);
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

fn refresh_from_plan(mut t: TableTy, plan_ty: &TableTy) -> TableTy {
    for f in &mut t.fields {
        if let Some(pf) = plan_ty.fields.iter().find(|pf| pf.name == f.name) {
            *f = pf.clone();
        }
    }
    t.membership = plan_ty.membership.clone();
    t.order = plan_ty.order.clone();
    t.grain = plan_ty.grain.clone();
    t.outcome = plan_ty.outcome.clone();
    t
}

fn compute_effective_tys(p: &Program, opts: &[ParquetScanOpt]) -> Vec<TableTy> {
    let mut out: Vec<TableTy> = Vec::with_capacity(p.plans.len());
    for plan in &p.plans {
        let ty = match &plan.1 {
            Op::Read(src_idx, Arm::Ok) => {
                let mut t = plan.0.clone();
                if let Some(proj) = &opts[*src_idx].projected_source_cols {
                    t.fields = proj.iter().map(|&ci| t.fields[ci].clone()).collect();
                }
                t
            }
            Op::Where(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Dedupe(j, _)
            | Op::Sort(j, _)
            | Op::Shuffle(j)
            | Op::Redact(j, _)
            | Op::Pseudonymize(j, ..)
            | Op::Declassify(j, _, _) => refresh_from_plan(out[*j].clone(), &plan.0),
            Op::Rename(j, pairs) => {
                let mut t = out[*j].clone();
                for f in &mut t.fields {
                    if let Some((new, _)) = pairs.iter().find(|(_, old)| *old == f.name) {
                        f.name = new.clone();
                    }
                }
                refresh_from_plan(t, &plan.0)
            }
            Op::Drop(j, dropped) => {
                let mut t = out[*j].clone();
                t.fields.retain(|f| !dropped.contains(&f.name));
                refresh_from_plan(t, &plan.0)
            }
            Op::Derive(j, assigns) => {
                let mut t = out[*j].clone();
                for (name, _) in assigns {
                    if let Some(f) = plan.0.fields.iter().find(|f| f.name == *name) {
                        if let Some(pos) = t.fields.iter().position(|x| x.name == *name) {
                            t.fields[pos] = f.clone();
                        } else {
                            t.fields.push(f.clone());
                        }
                    }
                }
                refresh_from_plan(t, &plan.0)
            }
            _ => plan.0.clone(),
        };
        out.push(ty);
    }
    out
}
