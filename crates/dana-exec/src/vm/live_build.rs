#![forbid(unsafe_code)]

use crate::plan::PlanAnalysis;
use crate::secret::SecretBuf;
use crate::vm::agg::{HashAggregateState, SummaryResult};
use crate::vm::batch::ColumnBatch;
use crate::vm::budget::{GuardedBatches, VmMemoryBudget, batches_bytes};
use crate::vm::join_stream::{JoinIndexSlot, JoinProbeConsumer, MAX_CONSUMER_DEPTH};
use crate::vm::plan_exec::{
    BatchSlot, DiscardConsumer, LiveSinkWriter, MatCollectConsumer, build_unary_stage,
    is_stream_unary, make_sink_consumer, write_batches_to_sink,
};
use crate::vm::stream::{
    BatchConsumer, ChainConsumer, MacLookup, SummarizeConsumer, TeeConsumer, UnaryStage, VmError,
};
use dana_core::ir::{Code, MacEntry, NamedAgg, Op, Program, TableTy};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

type LocatedUnaryChain = (usize, Vec<(Option<usize>, UnaryStage)>);

pub(crate) struct SinkCell {
    pub(crate) writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
}

pub(crate) struct BuildCtx<'a> {
    pub(crate) p: &'a Program,
    pub(crate) eff_tys: &'a [TableTy],
    pub(crate) secrets: &'a BTreeMap<String, Rc<SecretBuf>>,
    pub(crate) macs: Option<Rc<[MacEntry]>>,
    pub(crate) sql_plan: Option<&'a PlanAnalysis>,
    pub(crate) step_consumers: &'a [Vec<usize>],
    pub(crate) step_sinks: &'a [Vec<usize>],
    pub(crate) sink_cells: &'a [SinkCell],
    pub(crate) must_mat: &'a [bool],
    pub(crate) stream_left_joins: &'a BTreeSet<usize>,
    pub(crate) needed_people: &'a BTreeMap<usize, BTreeSet<usize>>,
    pub(crate) summary_slots: &'a [Option<Rc<RefCell<Option<SummaryResult>>>>],
    pub(crate) mat_slots: &'a [BatchSlot],
    pub(crate) join_index_slots: &'a [JoinIndexSlot],
    pub(crate) step_done: &'a mut [bool],
    pub(crate) join_built: &'a mut [bool],
    pub(crate) sink_done: &'a mut [bool],
    pub(crate) batch_size: usize,
    pub(crate) budget: VmMemoryBudget,
}

pub(crate) fn dispatch_guarded(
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

pub(crate) fn dispatch_batches(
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
    pub(crate) fn mac_lookup(&self) -> MacLookup<'_> {
        match &self.macs {
            Some(macs) => MacLookup::Table(Rc::clone(macs)),
            None => MacLookup::Secrets(self.secrets),
        }
    }

    pub(crate) fn has_batch_consumer(&self, step: usize, except: Option<usize>) -> bool {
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

    pub(crate) fn input_batches(
        &self,
        step: usize,
        consumer: usize,
    ) -> Result<Rc<GuardedBatches>, VmError> {
        let batches = if self.has_batch_consumer(step, Some(consumer)) {
            self.mat_slots[step].borrow().clone()
        } else {
            self.mat_slots[step].borrow_mut().take()
        };
        batches.ok_or(VmError::Code(Code::Invalid))
    }

    pub(crate) fn build_downstream(
        &mut self,
        step: usize,
        depth: usize,
    ) -> Result<Box<dyn BatchConsumer>, VmError> {
        let (cur, stages) = self.collect_unary_chain(step)?;
        let mut branches: Vec<Box<dyn BatchConsumer>> = Vec::new();
        self.attach_sink_branches(cur, &mut branches)?;

        if self.must_mat[cur] || (depth >= MAX_CONSUMER_DEPTH && self.has_batch_consumer(cur, None))
        {
            branches.push(Box::new(MatCollectConsumer::new(
                Rc::clone(&self.mat_slots[cur]),
                &self.budget,
            )));
        } else {
            self.attach_consumer_branches(cur, depth, &mut branches)?;
        }

        let tail: Box<dyn BatchConsumer> = match branches.len() {
            0 => Box::new(DiscardConsumer),
            1 => branches.remove(0),
            _ => Box::new(TeeConsumer::new(branches)),
        };
        Ok(ChainConsumer::wrap_located(stages, tail))
    }

    fn collect_unary_chain(&mut self, step: usize) -> Result<LocatedUnaryChain, VmError> {
        let mut stages: Vec<(Option<usize>, UnaryStage)> = Vec::new();
        let mut cur = step;
        for _ in 0..self.p.plans.len() {
            assert!(cur < self.p.plans.len());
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
        Ok((cur, stages))
    }

    fn attach_sink_branches(
        &mut self,
        step: usize,
        branches: &mut Vec<Box<dyn BatchConsumer>>,
    ) -> Result<(), VmError> {
        for &si in &self.step_sinks[step] {
            if !self.sink_done[si] {
                self.sink_done[si] = true;
                branches.push(make_sink_consumer(
                    self.p.sinks[si].name.clone(),
                    &self.eff_tys[step],
                    &self.p.sinks[si].ty.1,
                    Rc::clone(&self.sink_cells[si].writer),
                )?);
            }
        }
        Ok(())
    }

    fn attach_consumer_branches(
        &mut self,
        cur: usize,
        depth: usize,
        branches: &mut Vec<Box<dyn BatchConsumer>>,
    ) -> Result<(), VmError> {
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
                let consumer = self.build_summarize_consumer(cur, next_pi, depth, keys, aggs)?;
                branches.push(consumer);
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
        Ok(())
    }

    fn build_summarize_consumer(
        &mut self,
        cur: usize,
        next_pi: usize,
        depth: usize,
        keys: &[String],
        aggs: &[NamedAgg],
    ) -> Result<Box<dyn BatchConsumer>, VmError> {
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
            self.build_suppressed_summary_next(next_pi)?
        } else {
            Some(self.build_downstream(next_pi, depth + 1)?)
        };
        Ok(Box::new(SummarizeConsumer::new(
            st,
            summary_slot,
            next_opt,
            Some(next_pi),
        )))
    }

    fn build_suppressed_summary_next(
        &mut self,
        next_pi: usize,
    ) -> Result<Option<Box<dyn BatchConsumer>>, VmError> {
        let has_other_consumer = self.step_consumers[next_pi]
            .iter()
            .any(|&c| !matches!(self.p.plans[c].1, Op::Groups(..) | Op::Cells(..)));
        let mut sink_branches: Vec<Box<dyn BatchConsumer>> = Vec::new();
        self.attach_sink_branches(next_pi, &mut sink_branches)?;
        if has_other_consumer {
            sink_branches.push(Box::new(MatCollectConsumer::new(
                Rc::clone(&self.mat_slots[next_pi]),
                &self.budget,
            )));
        }
        Ok(match sink_branches.len() {
            0 => None,
            1 => Some(sink_branches.remove(0)),
            _ => Some(Box::new(TeeConsumer::new(sink_branches)) as Box<dyn BatchConsumer>),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dana_core::ir::{Arm, Grain, Label, Order, Plan, Trust};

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
