#![forbid(unsafe_code)]

use crate::plan::SqlGroup;
use crate::vm::agg::SummaryResult;
use crate::vm::batch::ColumnBatch;
use crate::vm::budget::{BatchLimits, GuardedBatches};
use crate::vm::join_stream::{ExecItem, JoinIndexSlot, plan_streaming_joins};
use crate::vm::live_build::{BuildCtx, SinkCell, dispatch_batches, dispatch_guarded};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::plan_exec::{
    BatchSlot, LiveHost, MatCollectConsumer, SourceCallbacks, build_step_links, build_unary_stage,
    collect_needed_people, collect_read_steps, combine_union_batches, compute_effective_tys,
    compute_parquet_opts, exec_summarize_batches, exec_suppress_batches, is_stream_unary,
    load_secrets,
};
use crate::vm::rel::{RightJoinIndex, eval_sort, eval_wider, eval_window};
use crate::vm::stream::{
    BatchConsumer, ChainConsumer, PushFlow, VmError, expr_is_total, push_batches_through,
};
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{Adapter, Arm, Code, Kind, NamedAgg, Op, Program, Source};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

struct ReadExecState<'a> {
    active: &'a BTreeSet<usize>,
    opts: &'a [ParquetScanOpt],
    read_done: &'a mut [[bool; 2]],
}

pub fn execute_live_program(
    p: &Program,
    host: &mut dyn LiveHost,
    batch_size: usize,
) -> Result<(), VmError> {
    assert!(batch_size > 0);
    let n_steps = p.plans.len();
    for sink in &p.sinks {
        assert!(sink.plan < n_steps);
    }
    let active = sink_steps(p);
    let opts = compute_parquet_opts(p);
    let eff_tys = compute_effective_tys(p, &opts);
    let macs = host.macs();
    let secrets = load_secrets(p, &active, host, macs.as_ref())?;
    let sink_cells = open_sink_cells(p, host)?;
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
        must_mat: &join_plan.must_mat,
        stream_left_joins: &join_plan.stream_left_joins,
        needed_people: &needed_people,
        summary_slots: &summary_slots,
        mat_slots: &mat_slots,
        join_index_slots: &join_index_slots,
        step_done: &mut step_done,
        join_built: &mut join_built,
        sink_done: &mut sink_done,
        batch_size,
        budget,
    };
    let mut read_state = ReadExecState {
        active: &active,
        opts: &opts,
        read_done: &mut read_done,
    };

    for item in join_plan.schedule {
        let i = match item {
            ExecItem::BuildJoinIndex(join_pi) => {
                exec_build_join_index(join_pi, &mut ctx).map_err(|e| e.at_step(join_pi))?;
                continue;
            }
            ExecItem::Step(step) => step,
        };
        if ctx.step_done[i] {
            continue;
        }
        if let Some(group) = sql_plan.as_ref().and_then(|a| a.group_for_root(i)) {
            exec_sql_group_step(i, group, host, &mut ctx).map_err(|e| e.at_step(i))?;
            continue;
        }
        exec_step_op(i, host, &mut read_state, &mut ctx).map_err(|e| e.at_step(i))?;
    }

    finish_sinks(p, sink_cells, &sink_done)
}

fn open_sink_cells(p: &Program, host: &mut dyn LiveHost) -> Result<Vec<SinkCell>, VmError> {
    let mut sink_cells = Vec::with_capacity(p.sinks.len());
    for (si, sink) in p.sinks.iter().enumerate() {
        let w = host.open_sink(si).map_err(|e| e.at_sink(&sink.name))?;
        sink_cells.push(SinkCell {
            writer: Rc::new(RefCell::new(Some(w))),
        });
    }
    Ok(sink_cells)
}

fn finish_sinks(p: &Program, sink_cells: Vec<SinkCell>, sink_done: &[bool]) -> Result<(), VmError> {
    for (si, cell) in sink_cells.into_iter().enumerate() {
        let _ = sink_done[si];
        if let Some(w) = cell.writer.borrow_mut().take() {
            w.finish().map_err(|e| e.at_sink(&p.sinks[si].name))?;
        }
    }
    Ok(())
}

fn exec_build_join_index(join_pi: usize, ctx: &mut BuildCtx<'_>) -> Result<(), VmError> {
    let Op::Join(kind, a, b, keys) = &ctx.p.plans[join_pi].1 else {
        return Err(VmError::Code(Code::Invalid));
    };
    let right = ctx.input_batches(*b, join_pi)?;
    let idx = RightJoinIndex::build(
        *kind,
        right,
        &ctx.eff_tys[*a],
        &ctx.eff_tys[*b],
        &ctx.eff_tys[join_pi],
        keys,
        BatchLimits::new(ctx.batch_size, &ctx.budget),
    )?;
    *ctx.join_index_slots[join_pi].borrow_mut() = Some(idx);
    ctx.join_built[join_pi] = true;
    Ok(())
}

fn exec_sql_group_step(
    i: usize,
    group: &SqlGroup,
    host: &mut dyn LiveHost,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let mut downstream = ctx.build_downstream(i, 0)?;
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
    host.execute_sql_group(group, &mut push)?;
    downstream.finish()
}

fn build_read_arm_consumer(
    steps: &[usize],
    slot: &BatchSlot,
    ctx: &mut BuildCtx<'_>,
) -> Result<Option<Box<dyn BatchConsumer>>, VmError> {
    if steps.is_empty() {
        Ok(None)
    } else if steps.len() == 1 {
        Ok(Some(ctx.build_downstream(steps[0], 0)?))
    } else {
        Ok(Some(Box::new(MatCollectConsumer::new(
            Rc::clone(slot),
            &ctx.budget,
        ))))
    }
}

fn dispatch_duplicate_read_steps(
    steps: &[usize],
    slot: &BatchSlot,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    if steps.len() > 1 {
        let data = slot
            .borrow_mut()
            .take()
            .unwrap_or_else(|| Rc::new(GuardedBatches::unguarded(Vec::new())));
        for &pi in steps {
            ctx.step_done[pi] = true;
            dispatch_guarded(pi, Rc::clone(&data), ctx)?;
        }
    }
    Ok(())
}

fn exec_read_step(
    src_idx: usize,
    arm: Arm,
    host: &dyn LiveHost,
    state: &mut ReadExecState<'_>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let is_bad = arm == Arm::Bad;
    if state.read_done[src_idx][usize::from(is_bad)] {
        return Ok(());
    }
    let ok_steps = collect_read_steps(ctx.p, state.active, ctx.step_done, src_idx, Arm::Ok);
    let bad_steps = collect_read_steps(ctx.p, state.active, ctx.step_done, src_idx, Arm::Bad);

    let ok_slot_collect = Rc::new(RefCell::new(None));
    let bad_slot_collect = Rc::new(RefCell::new(None));
    let mut ok_consumer = build_read_arm_consumer(&ok_steps, &ok_slot_collect, ctx)?;
    let mut bad_consumer = build_read_arm_consumer(&bad_steps, &bad_slot_collect, ctx)?;

    let allow_source_cancel = bad_steps.is_empty()
        && ok_steps.len() == 1
        && source_can_cancel_early(&ctx.p.sources[src_idx]);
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
        src_idx,
        &ctx.p.sources[src_idx],
        &state.opts[src_idx],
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

    state.read_done[src_idx] = [true, true];
    dispatch_duplicate_read_steps(&ok_steps, &ok_slot_collect, ctx)?;
    dispatch_duplicate_read_steps(&bad_steps, &bad_slot_collect, ctx)
}

fn exec_summarize_step(
    i: usize,
    j: usize,
    keys: &[String],
    aggs: &[NamedAgg],
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let up = ctx.input_batches(j, i)?;
    let pcols: Vec<usize> = ctx
        .needed_people
        .get(&i)
        .map(|s| s.iter().copied().collect())
        .unwrap_or_default();
    let res = exec_summarize_batches(
        &up,
        &ctx.eff_tys[j],
        &ctx.eff_tys[i],
        keys,
        aggs,
        pcols,
        BatchLimits::new(ctx.batch_size, &ctx.budget),
    )?;
    drop(up);
    let batches = res.batches.clone();
    if let Some(slot) = &ctx.summary_slots[i] {
        *slot.borrow_mut() = Some(res);
    }
    dispatch_batches(i, batches, ctx)
}

fn exec_suppress_step(i: usize, j: usize, ctx: &mut BuildCtx<'_>) -> Result<(), VmError> {
    let batches = exec_suppress_batches(
        ctx.p,
        ctx.eff_tys,
        i,
        j,
        ctx.summary_slots[j].as_ref(),
        ctx.batch_size,
    )?;
    let more_suppress = ctx.step_consumers[j].iter().any(|&c| {
        c != i && !ctx.step_done[c] && matches!(ctx.p.plans[c].1, Op::Groups(..) | Op::Cells(..))
    });
    if !more_suppress && let Some(slot) = &ctx.summary_slots[j] {
        *slot.borrow_mut() = None;
    }
    dispatch_batches(i, batches, ctx)
}

fn exec_join_step(
    i: usize,
    kind: Kind,
    a: usize,
    b: usize,
    keys: &[String],
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    let left = ctx.input_batches(a, i)?;
    let right = if a == b {
        Rc::clone(&left)
    } else {
        ctx.input_batches(b, i)?
    };
    let idx = RightJoinIndex::build(
        kind,
        right,
        &ctx.eff_tys[a],
        &ctx.eff_tys[b],
        &ctx.eff_tys[i],
        keys,
        BatchLimits::new(ctx.batch_size, &ctx.budget),
    )?;
    let out = idx.probe(&left, &ctx.budget)?;
    drop(idx);
    drop(left);
    dispatch_guarded(i, Rc::new(out), ctx)
}

fn exec_step_op(
    i: usize,
    host: &dyn LiveHost,
    state: &mut ReadExecState<'_>,
    ctx: &mut BuildCtx<'_>,
) -> Result<(), VmError> {
    match &ctx.p.plans[i].1 {
        Op::Read(src_idx, arm) => exec_read_step(*src_idx, *arm, host, state, ctx),
        Op::Summarize(j, keys, aggs) => exec_summarize_step(i, *j, keys, aggs, ctx),
        Op::Groups(j, ..) | Op::Cells(j, ..) => exec_suppress_step(i, *j, ctx),
        Op::Sort(j, order) => {
            let up = ctx.input_batches(*j, i)?;
            let out = eval_sort(&up, &ctx.eff_tys[*j], order, ctx.batch_size, &ctx.budget)?;
            drop(up);
            dispatch_batches(i, out, ctx)
        }
        Op::Shuffle(j) => {
            let up = ctx.input_batches(*j, i)?;
            let out = host.shuffle(i, &up, &ctx.eff_tys[*j], ctx.batch_size)?;
            drop(up);
            dispatch_batches(i, out, ctx)
        }
        Op::Window(j, names, orders, wins) => {
            let up = ctx.input_batches(*j, i)?;
            let out = eval_window(
                &up,
                &ctx.eff_tys[*j],
                &ctx.eff_tys[i],
                names,
                orders,
                wins,
                BatchLimits::new(ctx.batch_size, &ctx.budget),
            )?;
            drop(up);
            dispatch_batches(i, out, ctx)
        }
        Op::Wider(j, name, val, cols) => {
            let up = ctx.input_batches(*j, i)?;
            let out = eval_wider(
                &up,
                &ctx.eff_tys[*j],
                &ctx.eff_tys[i],
                name,
                val,
                cols,
                BatchLimits::new(ctx.batch_size, &ctx.budget),
            )?;
            drop(up);
            dispatch_batches(i, out, ctx)
        }
        Op::Join(kind, a, b, keys) => exec_join_step(i, *kind, *a, *b, keys, ctx),
        Op::Union(a, b) => {
            let left = ctx.input_batches(*a, i)?;
            let right = if a == b {
                Rc::clone(&left)
            } else {
                ctx.input_batches(*b, i)?
            };
            let combined = combine_union_batches(left, right, &ctx.budget)?;
            dispatch_guarded(i, Rc::new(combined), ctx)
        }
        op if is_stream_unary(op) => {
            let parent = op.parents()[0];
            let up = ctx.input_batches(parent, i)?;
            let stage = build_unary_stage(
                op,
                &ctx.eff_tys[parent],
                &ctx.eff_tys[i],
                ctx.mac_lookup(),
                ctx.batch_size,
                &ctx.budget,
            )?;
            let next = ctx.build_downstream(i, 0)?;
            let consumer = ChainConsumer::wrap_located(
                stage.into_iter().map(|s| (Some(i), s)).collect(),
                next,
            );
            push_batches_through(&up, consumer)
        }
        _ => Err(VmError::Code(Code::Invalid)),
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
