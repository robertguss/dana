#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::plan::PlanAnalysis;
use crate::vm::agg::{HashAggregateState, SummaryResult, eval_suppress};
use crate::vm::batch::ColumnBatch;
use crate::vm::optimize::{ParquetScanOpt, optimize_parquet_read};
use crate::vm::plan_exec::{
    BatchSlot, DiscardConsumer, LiveHost, LiveSinkWriter, MatCollectConsumer, SourceCallbacks,
    build_unary_stage, collect_downstream, collect_needed_people, compute_effective_tys,
    make_sink_consumer,
};
use crate::vm::rel::{RightJoinIndex, col_indices, eval_sort, eval_wider, eval_window};
use crate::vm::stream::{
    BatchConsumer, ChainConsumer, MacLookup, SummarizeConsumer, TeeConsumer, UnaryStage, VmError,
    push_batches_through,
};
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{Adapter, Arm, Code, MacEntry, Op, Program, TableTy};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

const MAX_CONSUMER_DEPTH: usize = 32;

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
                (active.contains(&pi)
                    && !sql_plan.as_ref().is_some_and(|a| a.is_absorbed(pi))
                    && pl.1 == Op::Read(si, Arm::Ok))
                .then_some(pi)
            })
            .collect();
        let bad_steps: Vec<usize> = p
            .plans
            .iter()
            .enumerate()
            .filter_map(|(pi, pl)| {
                (active.contains(&pi)
                    && !sql_plan.as_ref().is_some_and(|a| a.is_absorbed(pi))
                    && pl.1 == Op::Read(si, Arm::Bad))
                .then_some(pi)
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
            let mut downstream = ctx.build_downstream(i, 0)?;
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
                        (active.contains(&pi)
                            && !ctx.step_done[pi]
                            && pl.1 == Op::Read(*src_idx, Arm::Ok))
                        .then_some(pi)
                    })
                    .collect();
                let bad_steps: Vec<usize> = p
                    .plans
                    .iter()
                    .enumerate()
                    .filter_map(|(pi, pl)| {
                        (active.contains(&pi)
                            && !ctx.step_done[pi]
                            && pl.1 == Op::Read(*src_idx, Arm::Bad))
                        .then_some(pi)
                    })
                    .collect();

                let ok_slot_collect = Rc::new(RefCell::new(None));
                let bad_slot_collect = Rc::new(RefCell::new(None));

                let mut ok_consumer: Option<Box<dyn BatchConsumer>> = if ok_steps.is_empty() {
                    None
                } else if ok_steps.len() == 1 {
                    Some(ctx.build_downstream(ok_steps[0], 0)?)
                } else {
                    Some(Box::new(MatCollectConsumer::new(Rc::clone(
                        &ok_slot_collect,
                    ))))
                };

                let mut bad_consumer: Option<Box<dyn BatchConsumer>> = if bad_steps.is_empty() {
                    None
                } else if bad_steps.len() == 1 {
                    Some(ctx.build_downstream(bad_steps[0], 0)?)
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
                drop(up);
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
                let more_suppress = ctx.step_consumers[*j].iter().any(|&c| {
                    c != i
                        && !ctx.step_done[c]
                        && matches!(p.plans[c].1, Op::Groups(..) | Op::Cells(..))
                });
                if !more_suppress && let Some(slot) = &summary_slots[*j] {
                    *slot.borrow_mut() = None;
                }
                dispatch_batches(i, batches, &mut ctx)?;
            }
            Op::Sort(j, order) => {
                let up = ctx.input_batches(*j, i)?;
                let out = eval_sort(&up, &eff_tys[*j], order, batch_size)?;
                drop(up);
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Shuffle(j) => {
                let up = ctx.input_batches(*j, i)?;
                let out = host.shuffle(i, &up, &eff_tys[*j], batch_size)?;
                drop(up);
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
                drop(up);
                dispatch_batches(i, out, &mut ctx)?;
            }
            Op::Wider(j, name, val, cols) => {
                let up = ctx.input_batches(*j, i)?;
                let out = eval_wider(&up, &eff_tys[*j], &eff_tys[i], name, val, cols, batch_size)?;
                drop(up);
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
                drop(idx);
                drop(left);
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
                let stage = build_unary_stage(
                    op,
                    &eff_tys[parent],
                    &eff_tys[i],
                    ctx.mac_lookup(),
                    batch_size,
                )?;
                let next = ctx.build_downstream(i, 0)?;
                let consumer = ChainConsumer::wrap(stage.into_iter().collect(), next);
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

fn dispatch_batches(
    step: usize,
    batches: impl Into<Rc<Vec<ColumnBatch>>>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    ctx.step_done[step] = true;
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

    fn build_downstream(
        &mut self,
        step: usize,
        depth: usize,
    ) -> Result<Box<dyn BatchConsumer>, VmError> {
        let mut stages: Vec<UnaryStage> = Vec::new();
        let mut cur = step;
        loop {
            self.step_done[cur] = true;
            if self.must_mat[cur] || !self.step_sinks[cur].is_empty() {
                break;
            }
            let mut single_next: Option<usize> = None;
            let mut count = 0usize;
            for &next_pi in &self.step_consumers[cur] {
                if self.step_done[next_pi]
                    || self
                        .sql_plan
                        .is_some_and(|a| a.group_for_root(next_pi).is_some())
                {
                    continue;
                }
                count += 1;
                if count == 1 {
                    single_next = Some(next_pi);
                } else {
                    break;
                }
            }
            if count == 1
                && let Some(next_pi) = single_next
                && is_stream_unary(&self.p.plans[next_pi].1)
            {
                if let Some(stage) = build_unary_stage(
                    &self.p.plans[next_pi].1,
                    &self.eff_tys[cur],
                    &self.eff_tys[next_pi],
                    self.mac_lookup(),
                    self.batch_size,
                )? {
                    stages.push(stage);
                }
                cur = next_pi;
                continue;
            }
            break;
        }

        let mut branches: Vec<Box<dyn BatchConsumer>> = Vec::new();

        for &si in &self.step_sinks[cur] {
            if !self.sink_done[si] {
                self.sink_done[si] = true;
                branches.push(make_sink_consumer(
                    &self.eff_tys[cur],
                    &self.p.sinks[si].ty.1,
                    Rc::clone(&self.sink_cells[si].writer),
                )?);
            }
        }

        if self.must_mat[cur] || (depth >= MAX_CONSUMER_DEPTH && self.has_batch_consumer(cur, None))
        {
            branches.push(Box::new(MatCollectConsumer::new(Rc::clone(
                &self.mat_slots[cur],
            ))));
        } else {
            for &next_pi in &self.step_consumers[cur] {
                if self.step_done[next_pi]
                    || self
                        .sql_plan
                        .is_some_and(|a| a.group_for_root(next_pi).is_some())
                {
                    continue;
                }
                let next_op = &self.p.plans[next_pi].1;
                if is_stream_unary(next_op) {
                    let stage = build_unary_stage(
                        next_op,
                        &self.eff_tys[cur],
                        &self.eff_tys[next_pi],
                        self.mac_lookup(),
                        self.batch_size,
                    )?;
                    let inner = self.build_downstream(next_pi, depth + 1)?;
                    branches.push(ChainConsumer::wrap(stage.into_iter().collect(), inner));
                } else if let Op::Summarize(_, keys, aggs) = next_op {
                    self.step_done[next_pi] = true;
                    let pcols: Vec<usize> = self
                        .needed_people
                        .get(&next_pi)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default();
                    let st = HashAggregateState::new(
                        &self.eff_tys[cur],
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
                        Some(self.build_downstream(next_pi, depth + 1)?)
                    };
                    branches.push(Box::new(SummarizeConsumer::new(st, summary_slot, next_opt)));
                } else {
                    branches.push(Box::new(MatCollectConsumer::new(Rc::clone(
                        &self.mat_slots[cur],
                    ))));
                    break;
                }
            }
        }

        let tail: Box<dyn BatchConsumer> = match branches.len() {
            0 => Box::new(DiscardConsumer),
            1 => branches.remove(0),
            _ => Box::new(TeeConsumer { branches }),
        };
        Ok(ChainConsumer::wrap(stages, tail))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dana_core::ir::{Grain, Label, Order, Plan, Trust};

    fn dummy_table_ty() -> TableTy {
        let lbl = Label {
            tags: vec![],
            trust: Trust::Trusted,
        };
        TableTy {
            fields: vec![],
            membership: lbl.clone(),
            order: lbl.clone(),
            grain: Grain {
                keys: vec![],
                singleton: false,
            },
            outcome: lbl,
        }
    }

    #[test]
    fn dispatch_batches_marks_step_done_and_releases_parent_mat_slot_for_final_consumer() {
        let ty = dummy_table_ty();
        let prog = Program {
            tags: vec![],
            sources: vec![],
            plans: vec![
                Plan(ty.clone(), Op::Read(0, Arm::Ok)),
                Plan(ty.clone(), Op::Sort(0, vec![Order::Asc("id".to_owned())])),
                Plan(ty.clone(), Op::Union(0, 1)),
            ],
            sinks: vec![],
            tests: vec![],
        };
        let eff_tys = vec![ty.clone(), ty.clone(), ty];
        let secrets = BTreeMap::new();
        let step_consumers = vec![vec![1, 2], vec![2], vec![]];
        let step_sinks = vec![vec![], vec![], vec![]];
        let sink_cells = vec![];
        let must_mat = vec![true, true, false];
        let needed_people = BTreeMap::new();
        let summary_slots = vec![None, None, None];
        let mat_slots: Vec<BatchSlot> = (0..3).map(|_| Rc::new(RefCell::new(None))).collect();
        *mat_slots[0].borrow_mut() = Some(Rc::new(vec![ColumnBatch::from_cols(vec![], 0)]));
        let mut step_done = vec![true, false, false];
        let mut sink_done = vec![];

        let mut ctx = BuildCtx {
            p: &prog,
            eff_tys: &eff_tys,
            secrets: &secrets,
            macs: None,
            sql_plan: None,
            step_consumers: &step_consumers,
            step_sinks: &step_sinks,
            sink_cells: &sink_cells,
            must_mat: &must_mat,
            needed_people: &needed_people,
            summary_slots: &summary_slots,
            mat_slots: &mat_slots,
            step_done: &mut step_done,
            sink_done: &mut sink_done,
            batch_size: 16,
        };

        let first = ctx.input_batches(0, 1).ok();
        assert!(first.is_some());
        assert!(mat_slots[0].borrow().is_some());
        drop(first);

        let res = dispatch_batches(1, vec![ColumnBatch::from_cols(vec![], 0)], &mut ctx);
        assert!(res.is_ok());
        assert!(ctx.step_done[1]);
        assert!(mat_slots[1].borrow().is_some());

        let left = ctx.input_batches(0, 2).ok();
        let right = ctx.input_batches(1, 2).ok();
        assert!(mat_slots[0].borrow().is_none());
        assert!(mat_slots[1].borrow().is_none());
        assert_eq!(left.as_ref().map(Rc::strong_count), Some(1));
        assert_eq!(right.as_ref().map(Rc::strong_count), Some(1));
    }
}
