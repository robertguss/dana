#![forbid(unsafe_code)]

use crate::plan::PlanAnalysis;
use crate::secret::SecretBuf;
use crate::vm::agg::{HashAggregateState, SummaryResult};
use crate::vm::batch::ColumnBatch;
use crate::vm::budget::{BatchLimits, GuardedBatches, VmMemoryBudget, batches_bytes};
use crate::vm::join_stream::{
    ExecItem, JoinIndexSlot, JoinProbeConsumer, MAX_CONSUMER_DEPTH, plan_streaming_joins,
};
use crate::vm::plan_exec::{
    BatchSlot, DiscardConsumer, LiveHost, LiveSinkWriter, MatCollectConsumer, SourceCallbacks,
    build_step_links, build_unary_stage, collect_needed_people, collect_read_steps,
    combine_union_batches, compute_effective_tys, compute_parquet_opts, exec_summarize_batches,
    exec_suppress_batches, is_stream_unary, load_secrets, make_sink_consumer,
    write_batches_to_sink,
};
use crate::vm::rel::{RightJoinIndex, eval_sort, eval_wider, eval_window};
use crate::vm::stream::{
    BatchConsumer, ChainConsumer, MacLookup, PushFlow, SummarizeConsumer, TeeConsumer, UnaryStage,
    VmError, expr_is_total, push_batches_through,
};
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{Adapter, Arm, Code, MacEntry, Op, Program, Source, TableTy};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

struct SinkCell {
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
}

pub fn execute_live_program(
    p: &Program,
    host: &mut dyn LiveHost,
    batch_size: usize,
) -> Result<(), VmError> {
    let n_steps = p.plans.len();
    let active = sink_steps(p);
    let opts = compute_parquet_opts(p);
    let eff_tys = compute_effective_tys(p, &opts);
    let macs = host.macs();
    let secrets = load_secrets(p, &active, host, macs.as_ref())?;

    let mut sink_cells = Vec::with_capacity(p.sinks.len());
    for (si, sink) in p.sinks.iter().enumerate() {
        let w = host.open_sink(si).map_err(|e| e.at_sink(&sink.name))?;
        sink_cells.push(SinkCell {
            writer: Rc::new(RefCell::new(Some(w))),
        });
    }

    let (step_consumers, step_sinks) = build_step_links(p, &active);

    let sql_plan = host.sql_plan().cloned();
    let needed_people = collect_needed_people(p, &eff_tys, &active)?;
    let suppressed_summaries: BTreeSet<usize> = needed_people.keys().copied().collect();
    let join_plan = plan_streaming_joins(
        p,
        &active,
        sql_plan.as_ref(),
        &step_consumers,
        &step_sinks,
        &suppressed_summaries,
    );
    let must_mat = join_plan.must_mat;
    let stream_left_joins = join_plan.stream_left_joins;
    let mat_slots: Vec<BatchSlot> = (0..n_steps).map(|_| Rc::new(RefCell::new(None))).collect();
    let join_index_slots: Vec<JoinIndexSlot> =
        (0..n_steps).map(|_| Rc::new(RefCell::new(None))).collect();
    let summary_slots: Vec<Option<Rc<RefCell<Option<SummaryResult>>>>> = (0..n_steps)
        .map(|i| {
            needed_people
                .contains_key(&i)
                .then(|| Rc::new(RefCell::new(None)))
        })
        .collect();

    let mut read_done: Vec<[bool; 2]> = vec![[false, false]; p.sources.len()];
    let mut step_done = vec![false; n_steps];
    let mut join_built = vec![false; n_steps];
    let mut sink_done = vec![false; p.sinks.len()];
    if let Some(ref analysis) = sql_plan {
        for (i, done) in step_done.iter_mut().enumerate() {
            if analysis.is_absorbed(i) {
                *done = true;
            }
        }
    }

    let budget = host.memory_budget();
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
        stream_left_joins: &stream_left_joins,
        needed_people: &needed_people,
        summary_slots: &summary_slots,
        mat_slots: &mat_slots,
        join_index_slots: &join_index_slots,
        step_done: &mut step_done,
        join_built: &mut join_built,
        sink_done: &mut sink_done,
        batch_size,
        budget: budget.clone(),
    };

    for item in join_plan.schedule {
        let i = match item {
            ExecItem::BuildJoinIndex(join_pi) => {
                let Op::Join(kind, a, b, keys) = &p.plans[join_pi].1 else {
                    return Err(VmError::Code(Code::Invalid).at_step(join_pi));
                };
                let right = ctx
                    .input_batches(*b, join_pi)
                    .map_err(|e| e.at_step(join_pi))?;
                let idx = RightJoinIndex::build(
                    *kind,
                    right,
                    &eff_tys[*a],
                    &eff_tys[*b],
                    &eff_tys[join_pi],
                    keys,
                    BatchLimits::new(batch_size, &budget),
                )
                .map_err(|e| e.at_step(join_pi))?;
                *ctx.join_index_slots[join_pi].borrow_mut() = Some(idx);
                ctx.join_built[join_pi] = true;
                continue;
            }
            ExecItem::Step(step) => step,
        };
        if ctx.step_done[i] {
            continue;
        }
        if let Some(group) = sql_plan.as_ref().and_then(|a| a.group_for_root(i)) {
            let mut downstream = ctx.build_downstream(i, 0).map_err(|e| e.at_step(i))?;
            let can_cancel = !group.has_fallible && group.post_ops.is_empty();
            let mut downstream_done = false;
            let mut push = |batch: ColumnBatch| -> Result<PushFlow, VmError> {
                if downstream_done {
                    return Ok(PushFlow::Continue);
                }
                let flow = downstream.push(batch)?;
                if flow == PushFlow::Done {
                    if can_cancel {
                        return Ok(PushFlow::Done);
                    }
                    downstream_done = true;
                }
                Ok(PushFlow::Continue)
            };
            host.execute_sql_group(group, &mut push)
                .map_err(|e| e.at_step(i))?;
            downstream.finish().map_err(|e| e.at_step(i))?;
            continue;
        }
        let step_res: Result<(), VmError> = (|| {
            match &p.plans[i].1 {
                Op::Read(src_idx, arm) => {
                    let is_bad = *arm == Arm::Bad;
                    if read_done[*src_idx][usize::from(is_bad)] {
                        return Ok(());
                    }
                    let ok_steps = collect_read_steps(p, &active, ctx.step_done, *src_idx, Arm::Ok);
                    let bad_steps =
                        collect_read_steps(p, &active, ctx.step_done, *src_idx, Arm::Bad);

                    let ok_slot_collect = Rc::new(RefCell::new(None));
                    let bad_slot_collect = Rc::new(RefCell::new(None));

                    let mut ok_consumer: Option<Box<dyn BatchConsumer>> = if ok_steps.is_empty() {
                        None
                    } else if ok_steps.len() == 1 {
                        Some(ctx.build_downstream(ok_steps[0], 0)?)
                    } else {
                        Some(Box::new(MatCollectConsumer::new(
                            Rc::clone(&ok_slot_collect),
                            &budget,
                        )))
                    };

                    let mut bad_consumer: Option<Box<dyn BatchConsumer>> = if bad_steps.is_empty() {
                        None
                    } else if bad_steps.len() == 1 {
                        Some(ctx.build_downstream(bad_steps[0], 0)?)
                    } else {
                        Some(Box::new(MatCollectConsumer::new(
                            Rc::clone(&bad_slot_collect),
                            &budget,
                        )))
                    };

                    let allow_source_cancel = bad_steps.is_empty()
                        && ok_steps.len() == 1
                        && source_can_cancel_early(&p.sources[*src_idx]);
                    let mut ok_done = false;
                    let mut push_ok = |batch: ColumnBatch| -> Result<PushFlow, VmError> {
                        if ok_done {
                            return Ok(PushFlow::Continue);
                        }
                        if let Some(c) = ok_consumer.as_mut() {
                            let flow = c.push(batch)?;
                            if flow == PushFlow::Done {
                                if allow_source_cancel {
                                    return Ok(PushFlow::Done);
                                }
                                ok_done = true;
                            }
                        }
                        Ok(PushFlow::Continue)
                    };
                    let mut push_bad = |batch: ColumnBatch| -> Result<(), VmError> {
                        if let Some(c) = bad_consumer.as_mut() {
                            let _ = c.push(batch)?;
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
                        let data = ok_slot_collect
                            .borrow_mut()
                            .take()
                            .unwrap_or_else(|| Rc::new(GuardedBatches::unguarded(Vec::new())));
                        for &pi in &ok_steps {
                            ctx.step_done[pi] = true;
                            dispatch_guarded(pi, Rc::clone(&data), &mut ctx)?;
                        }
                    }
                    if bad_steps.len() > 1 {
                        let data = bad_slot_collect
                            .borrow_mut()
                            .take()
                            .unwrap_or_else(|| Rc::new(GuardedBatches::unguarded(Vec::new())));
                        for &pi in &bad_steps {
                            ctx.step_done[pi] = true;
                            dispatch_guarded(pi, Rc::clone(&data), &mut ctx)?;
                        }
                    }
                }
                Op::Summarize(j, keys, aggs) => {
                    let up = ctx.input_batches(*j, i)?;
                    let pcols: Vec<usize> = needed_people
                        .get(&i)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default();
                    let res = exec_summarize_batches(
                        &up,
                        &eff_tys[*j],
                        &eff_tys[i],
                        keys,
                        aggs,
                        pcols,
                        BatchLimits::new(batch_size, &budget),
                    )?;
                    drop(up);
                    let batches = res.batches.clone();
                    if let Some(slot) = &summary_slots[i] {
                        *slot.borrow_mut() = Some(res);
                    }
                    dispatch_batches(i, batches, &mut ctx)?;
                }
                Op::Groups(j, ..) | Op::Cells(j, ..) => {
                    let batches = exec_suppress_batches(
                        p,
                        &eff_tys,
                        i,
                        *j,
                        summary_slots[*j].as_ref(),
                        batch_size,
                    )?;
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
                    let out = eval_sort(&up, &eff_tys[*j], order, batch_size, &budget)?;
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
                        BatchLimits::new(batch_size, &budget),
                    )?;
                    drop(up);
                    dispatch_batches(i, out, &mut ctx)?;
                }
                Op::Wider(j, name, val, cols) => {
                    let up = ctx.input_batches(*j, i)?;
                    let out = eval_wider(
                        &up,
                        &eff_tys[*j],
                        &eff_tys[i],
                        name,
                        val,
                        cols,
                        BatchLimits::new(batch_size, &budget),
                    )?;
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
                        BatchLimits::new(batch_size, &budget),
                    )?;
                    let out = idx.probe(&left, &budget)?;
                    drop(idx);
                    drop(left);
                    dispatch_guarded(i, Rc::new(out), &mut ctx)?;
                }
                Op::Union(a, b) => {
                    let left = ctx.input_batches(*a, i)?;
                    let right = if a == b {
                        Rc::clone(&left)
                    } else {
                        ctx.input_batches(*b, i)?
                    };
                    let combined = combine_union_batches(left, right, &budget)?;
                    dispatch_guarded(i, Rc::new(combined), &mut ctx)?;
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
                        &budget,
                    )?;
                    let next = ctx.build_downstream(i, 0)?;
                    let consumer = ChainConsumer::wrap_located(
                        stage.into_iter().map(|s| (Some(i), s)).collect(),
                        next,
                    );
                    push_batches_through(&up, consumer)?;
                }
                _ => return Err(VmError::Code(Code::Invalid)),
            }
            Ok(())
        })();
        step_res.map_err(|e| e.at_step(i))?;
    }

    for (si, cell) in sink_cells.into_iter().enumerate() {
        let _ = sink_done[si];
        if let Some(w) = cell.writer.borrow_mut().take() {
            w.finish().map_err(|e| e.at_sink(&p.sinks[si].name))?;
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
    stream_left_joins: &'a BTreeSet<usize>,
    needed_people: &'a BTreeMap<usize, BTreeSet<usize>>,
    summary_slots: &'a [Option<Rc<RefCell<Option<SummaryResult>>>>],
    mat_slots: &'a [BatchSlot],
    join_index_slots: &'a [JoinIndexSlot],
    step_done: &'a mut [bool],
    join_built: &'a mut [bool],
    sink_done: &'a mut [bool],
    batch_size: usize,
    budget: VmMemoryBudget,
}

fn dispatch_guarded(
    step: usize,
    batches: Rc<GuardedBatches>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    ctx.step_done[step] = true;
    for &si in &ctx.step_sinks[step] {
        if !ctx.sink_done[si] {
            ctx.sink_done[si] = true;
            write_batches_to_sink(
                &ctx.eff_tys[step],
                &ctx.p.sinks[si].ty.1,
                &ctx.sink_cells[si].writer,
                &batches,
            )
            .map_err(|e| e.at_sink(&ctx.p.sinks[si].name))?;
        }
    }
    if ctx.has_batch_consumer(step, None) {
        *ctx.mat_slots[step].borrow_mut() = Some(batches);
    }
    Ok(())
}

fn dispatch_batches(
    step: usize,
    batches: Vec<ColumnBatch>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let mut mem = ctx.budget.reservation();
    if ctx.has_batch_consumer(step, None) {
        mem.reserve(batches_bytes(&batches))?;
    }
    dispatch_guarded(step, Rc::new(GuardedBatches::new(batches, mem)), ctx)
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
                && !(self.join_built[next]
                    && matches!(self.p.plans[next].1, Op::Join(_, _, b, _) if b == step))
                && !matches!(self.p.plans[next].1, Op::Groups(..) | Op::Cells(..))
                && !self
                    .sql_plan
                    .is_some_and(|plan| plan.group_for_root(next).is_some())
        })
    }

    fn input_batches(&self, step: usize, consumer: usize) -> Result<Rc<GuardedBatches>, VmError> {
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
        let mut stages: Vec<(Option<usize>, UnaryStage)> = Vec::new();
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
                    &self.budget,
                )? {
                    stages.push((Some(next_pi), stage));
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
                    self.p.sinks[si].name.clone(),
                    &self.eff_tys[cur],
                    &self.p.sinks[si].ty.1,
                    Rc::clone(&self.sink_cells[si].writer),
                )?);
            }
        }

        if self.must_mat[cur] || (depth >= MAX_CONSUMER_DEPTH && self.has_batch_consumer(cur, None))
        {
            branches.push(Box::new(MatCollectConsumer::new(
                Rc::clone(&self.mat_slots[cur]),
                &self.budget,
            )));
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
                        &self.budget,
                    )?;
                    let inner = self.build_downstream(next_pi, depth + 1)?;
                    branches.push(ChainConsumer::wrap_located(
                        stage.into_iter().map(|s| (Some(next_pi), s)).collect(),
                        inner,
                    ));
                } else if let Op::Summarize(_, keys, aggs) = next_op {
                    self.step_done[next_pi] = true;
                    let pcols: Vec<usize> = self
                        .needed_people
                        .get(&next_pi)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default();
                    let st = HashAggregateState::new_with_budget(
                        &self.eff_tys[cur],
                        &self.eff_tys[next_pi],
                        keys,
                        aggs,
                        pcols,
                        self.batch_size,
                        &self.budget,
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
                                    self.p.sinks[si].name.clone(),
                                    &self.eff_tys[next_pi],
                                    &self.p.sinks[si].ty.1,
                                    Rc::clone(&self.sink_cells[si].writer),
                                )?);
                            }
                        }
                        if has_other_consumer {
                            sink_branches.push(Box::new(MatCollectConsumer::new(
                                Rc::clone(&self.mat_slots[next_pi]),
                                &self.budget,
                            )));
                        }
                        match sink_branches.len() {
                            0 => None,
                            1 => Some(sink_branches.remove(0)),
                            _ => {
                                Some(Box::new(TeeConsumer::new(sink_branches))
                                    as Box<dyn BatchConsumer>)
                            }
                        }
                    } else {
                        Some(self.build_downstream(next_pi, depth + 1)?)
                    };
                    branches.push(Box::new(SummarizeConsumer::new(
                        st,
                        summary_slot,
                        next_opt,
                        Some(next_pi),
                    )));
                } else if let Op::Join(..) = next_op
                    && self.stream_left_joins.contains(&next_pi)
                {
                    self.step_done[next_pi] = true;
                    let index = self.join_index_slots[next_pi]
                        .borrow_mut()
                        .take()
                        .ok_or(VmError::Code(Code::Invalid))?;
                    let inner = self.build_downstream(next_pi, depth + 1)?;
                    branches.push(Box::new(JoinProbeConsumer::new(next_pi, index, inner)));
                } else {
                    branches.push(Box::new(MatCollectConsumer::new(
                        Rc::clone(&self.mat_slots[cur]),
                        &self.budget,
                    )));
                    break;
                }
            }
        }

        let tail: Box<dyn BatchConsumer> = match branches.len() {
            0 => Box::new(DiscardConsumer),
            1 => branches.remove(0),
            _ => Box::new(TeeConsumer::new(branches)),
        };
        Ok(ChainConsumer::wrap_located(stages, tail))
    }
}

fn source_can_cancel_early(source: &Source) -> bool {
    let preds_total = source
        .columns
        .iter()
        .all(|c| c.predicate.as_ref().is_none_or(expr_is_total));
    if !preds_total {
        return false;
    }
    match source.ty.0 {
        Adapter::File(..) => false,
        Adapter::Db(..) => true,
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
        let stream_left_joins = BTreeSet::new();
        let needed_people = BTreeMap::new();
        let summary_slots = vec![None, None, None];
        let mat_slots: Vec<BatchSlot> = (0..3).map(|_| Rc::new(RefCell::new(None))).collect();
        let join_index_slots: Vec<JoinIndexSlot> =
            (0..3).map(|_| Rc::new(RefCell::new(None))).collect();
        *mat_slots[0].borrow_mut() = Some(Rc::new(GuardedBatches::unguarded(vec![
            ColumnBatch::from_cols(vec![], 0),
        ])));
        let mut step_done = vec![true, false, false];
        let mut join_built = vec![false; 3];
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
            stream_left_joins: &stream_left_joins,
            needed_people: &needed_people,
            summary_slots: &summary_slots,
            mat_slots: &mat_slots,
            join_index_slots: &join_index_slots,
            step_done: &mut step_done,
            join_built: &mut join_built,
            sink_done: &mut sink_done,
            batch_size: 16,
            budget: VmMemoryBudget::default(),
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
