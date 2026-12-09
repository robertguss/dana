#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::plan::{PlanAnalysis, SqlGroup};
use crate::vm::agg::{HashAggregateState, SummaryResult, eval_suppress};
use crate::vm::batch::ColumnBatch;
use crate::vm::optimize::{ParquetScanOpt, optimize_parquet_read};
use crate::vm::rel::{col_indices, col_pos, eval_shuffle_live};
use crate::vm::stream::{BatchConsumer, ChainConsumer, MacLookup, UnaryStage, VmError};
use dana_core::ir::{Adapter, Agg, Arm, Code, MacEntry, Op, Program, Source, TableTy};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub(crate) type BatchSlot = Rc<RefCell<Option<Rc<Vec<ColumnBatch>>>>>;

pub(crate) struct LiveSinkConsumer {
    pub(crate) sink_name: String,
    pub(crate) writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
}

impl BatchConsumer for LiveSinkConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let mut guard = self.writer.borrow_mut();
        let w = guard
            .as_mut()
            .ok_or_else(|| VmError::Host("sink writer already finished".to_owned()))?;
        w.write_batch(&batch)
            .map_err(|e| e.at_sink(&self.sink_name))
    }

    fn finish(&mut self) -> Result<(), VmError> {
        Ok(())
    }
}

pub(crate) struct MatCollectConsumer {
    slot: BatchSlot,
    buf: Vec<ColumnBatch>,
}

impl MatCollectConsumer {
    pub(crate) fn new(slot: BatchSlot) -> Self {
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

pub(crate) struct DiscardConsumer;

impl BatchConsumer for DiscardConsumer {
    fn push(&mut self, _: ColumnBatch) -> Result<(), VmError> {
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        Ok(())
    }
}

pub(crate) fn make_sink_consumer(
    sink_name: String,
    step_ty: &TableTy,
    sink_ty: &TableTy,
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
) -> Result<Box<dyn BatchConsumer>, VmError> {
    let base: Box<dyn BatchConsumer> = Box::new(LiveSinkConsumer { sink_name, writer });
    if step_ty.names() == sink_ty.names() {
        Ok(base)
    } else {
        Ok(ChainConsumer::wrap(
            vec![UnaryStage::project(step_ty, sink_ty)?],
            base,
        ))
    }
}

pub(crate) fn collect_downstream(
    start: usize,
    consumers: &[Vec<usize>],
    out: &mut BTreeSet<usize>,
) {
    let mut stack = vec![start];
    while let Some(cur) = stack.pop() {
        for &next in &consumers[cur] {
            if out.insert(next) {
                stack.push(next);
            }
        }
    }
}

pub(crate) fn collect_needed_people(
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

pub trait LiveSinkWriter {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError>;
    fn finish(self: Box<Self>) -> Result<(), VmError>;
}

pub struct SourceCallbacks<'a> {
    pub on_ok: Option<&'a mut dyn FnMut(ColumnBatch) -> Result<(), VmError>>,
    pub on_bad: Option<&'a mut dyn FnMut(ColumnBatch) -> Result<(), VmError>>,
}

pub trait LiveHost {
    fn read_source(
        &self,
        source_idx: usize,
        source: &Source,
        opt: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError>;

    fn open_sink(&mut self, sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError>;
    fn secret(&self, key_name: &str) -> Option<Rc<SecretBuf>>;

    fn macs(&self) -> Option<Rc<[MacEntry]>> {
        None
    }

    fn shuffle(
        &self,
        _step: usize,
        batches: &[ColumnBatch],
        ty: &TableTy,
        batch_size: usize,
    ) -> Result<Vec<ColumnBatch>, VmError> {
        eval_shuffle_live(batches, ty, batch_size).map_err(VmError::Host)
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        None
    }

    fn execute_sql_group(
        &self,
        group: &SqlGroup,
        on_batch: &mut dyn FnMut(ColumnBatch) -> Result<(), VmError>,
    ) -> Result<(), VmError> {
        let _ = (group, on_batch);
        Err(VmError::Host(
            "SQL pushdown is not enabled on this LiveHost".to_owned(),
        ))
    }
}

pub(crate) fn build_unary_stage<'a>(
    op: &Op,
    in_ty: &TableTy,
    out_ty: &TableTy,
    macs: MacLookup<'a>,
    batch_size: usize,
) -> Result<Option<UnaryStage>, VmError> {
    match op {
        Op::Where(_, pred) => Ok(Some(UnaryStage::filter(in_ty.fields.clone(), pred.clone()))),
        Op::Select(..) | Op::Drop(..) => Ok(Some(UnaryStage::project(in_ty, out_ty)?)),
        Op::Rename(..) | Op::Declassify(..) => Ok(None),
        Op::Derive(_, assign) => Ok(Some(UnaryStage::derive(in_ty, out_ty, assign)?)),
        Op::Limit(_, n) => Ok(Some(UnaryStage::limit(*n))),
        Op::Redact(_, cols) => Ok(Some(UnaryStage::redact(in_ty, out_ty, cols)?)),
        Op::Pseudonymize(_, col, key, version) => match macs {
            MacLookup::Table(list) => Ok(Some(UnaryStage::pseudonymize_table(
                in_ty,
                out_ty,
                col,
                key.clone(),
                *version,
                list,
            )?)),
            MacLookup::Secrets(map) => {
                let secret = Rc::clone(map.get(key).ok_or_else(|| {
                    VmError::Host(format!(
                        "missing runtime secret key '{key}' for pseudonymize"
                    ))
                })?);
                Ok(Some(UnaryStage::pseudonymize_secret(
                    in_ty,
                    out_ty,
                    col,
                    key.clone(),
                    *version,
                    secret,
                )?))
            }
        },
        Op::Longer(_, cols, _, _) => Ok(Some(UnaryStage::longer(
            in_ty.clone(),
            out_ty.clone(),
            cols.clone(),
        ))),
        Op::Distinct(_) => Ok(Some(UnaryStage::dedupe(in_ty, None, batch_size)?)),
        Op::Dedupe(_, cols) => Ok(Some(UnaryStage::dedupe(in_ty, Some(cols), batch_size)?)),
        _ => Err(VmError::Code(Code::Invalid)),
    }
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

pub(crate) fn compute_effective_tys(p: &Program, opts: &[ParquetScanOpt]) -> Vec<TableTy> {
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

pub(crate) fn is_stream_unary(op: &Op) -> bool {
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

pub(crate) fn compute_parquet_opts(p: &Program) -> Vec<ParquetScanOpt> {
    (0..p.sources.len())
        .map(|si| {
            if matches!(p.sources[si].ty.0, Adapter::File(ref path, _) if path.to_ascii_lowercase().ends_with(".parquet"))
            {
                optimize_parquet_read(p, si)
            } else {
                ParquetScanOpt::default()
            }
        })
        .collect()
}

pub(crate) fn load_secrets(
    p: &Program,
    active: &BTreeSet<usize>,
    host: &dyn LiveHost,
    macs: Option<&Rc<[MacEntry]>>,
) -> Result<BTreeMap<String, Rc<SecretBuf>>, VmError> {
    let mut secrets: BTreeMap<String, Rc<SecretBuf>> = BTreeMap::new();
    if macs.is_some() {
        return Ok(secrets);
    }
    for &step in active {
        if let Op::Pseudonymize(_, _, key, _) = &p.plans[step].1
            && !secrets.contains_key(key)
        {
            let s = host
                .secret(key)
                .ok_or_else(|| VmError::Host(format!("missing runtime secret key '{key}'")))?;
            secrets.insert(key.clone(), s);
        }
    }
    Ok(secrets)
}

pub(crate) fn compute_must_mat(
    p: &Program,
    active: &BTreeSet<usize>,
    sql_plan: Option<&PlanAnalysis>,
    step_consumers: &[Vec<usize>],
) -> Vec<bool> {
    let mut must_mat = vec![false; p.plans.len()];
    for &pi in active {
        let plan = &p.plans[pi];
        if sql_plan.is_some_and(|a| a.is_absorbed(pi) || a.group_for_root(pi).is_some()) {
            continue;
        }
        match &plan.1 {
            Op::Sort(j, _)
            | Op::Window(j, ..)
            | Op::Wider(j, ..)
            | Op::Shuffle(j)
            | Op::Groups(j, ..)
            | Op::Cells(j, ..) => {
                must_mat[*j] = true;
            }
            Op::Join(_, a, b, _) | Op::Union(a, b) => {
                must_mat[*a] = true;
                must_mat[*b] = true;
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
                    && !sql_plan.is_some_and(|a| a.is_absorbed(pi))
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
                    && !sql_plan.is_some_and(|a| a.is_absorbed(pi))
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
            collect_downstream(ok_i, step_consumers, &mut ok_reach);
            collect_downstream(bad_i, step_consumers, &mut bad_reach);
            if ok_reach.intersection(&bad_reach).next().is_some() {
                must_mat[bad_i] = true;
            }
        }
    }
    must_mat
}

pub(crate) fn collect_read_steps(
    p: &Program,
    active: &BTreeSet<usize>,
    step_done: &[bool],
    src_idx: usize,
    arm: Arm,
) -> Vec<usize> {
    p.plans
        .iter()
        .enumerate()
        .filter_map(|(pi, pl)| {
            (active.contains(&pi) && !step_done[pi] && pl.1 == Op::Read(src_idx, arm)).then_some(pi)
        })
        .collect()
}

pub(crate) fn write_batches_to_sink(
    step_ty: &TableTy,
    sink_ty: &TableTy,
    writer_cell: &Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
    batches: &[ColumnBatch],
) -> Result<(), VmError> {
    let proj = if step_ty.names() == sink_ty.names() {
        None
    } else {
        Some(col_indices(step_ty, &sink_ty.names())?)
    };
    let mut guard = writer_cell.borrow_mut();
    let w = guard
        .as_mut()
        .ok_or_else(|| VmError::Host("sink writer missing".to_owned()))?;
    for b in batches {
        if let Some(ref idxs) = proj {
            let cols = idxs.iter().map(|&ci| b.cols[ci].clone()).collect();
            let aligned = ColumnBatch::from_cols(cols, b.len);
            w.write_batch(&aligned)?;
        } else {
            w.write_batch(b)?;
        }
    }
    Ok(())
}

pub(crate) fn build_step_links(
    p: &Program,
    active: &BTreeSet<usize>,
) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let n_steps = p.plans.len();
    let mut step_consumers: Vec<Vec<usize>> = vec![Vec::new(); n_steps];
    for &pi in active {
        for dep in p.plans[pi].1.parents() {
            step_consumers[dep].push(pi);
        }
    }
    let mut step_sinks: Vec<Vec<usize>> = vec![Vec::new(); n_steps];
    for (si, sink) in p.sinks.iter().enumerate() {
        step_sinks[sink.plan].push(si);
    }
    (step_consumers, step_sinks)
}

pub(crate) fn exec_summarize_batches(
    up: &[ColumnBatch],
    in_ty: &TableTy,
    out_ty: &TableTy,
    keys: &[String],
    aggs: &[(String, Agg)],
    pcols: Vec<usize>,
    batch_size: usize,
) -> Result<SummaryResult, VmError> {
    let mut st = HashAggregateState::new(in_ty, out_ty, keys, aggs, pcols, batch_size)?;
    for b in up {
        st.push_batch(b)?;
    }
    st.finish().map_err(VmError::from)
}

pub(crate) fn exec_suppress_batches(
    p: &Program,
    eff_tys: &[TableTy],
    step: usize,
    summary_step: usize,
    summary_slot: Option<&Rc<RefCell<Option<SummaryResult>>>>,
    batch_size: usize,
) -> Result<Vec<ColumnBatch>, VmError> {
    let Op::Summarize(base, keys, aggs) = &p.plans[summary_step].1 else {
        return Err(VmError::Code(Code::Invalid));
    };
    let summary_ref = summary_slot.ok_or(VmError::Code(Code::Invalid))?.borrow();
    let summary = summary_ref.as_ref().ok_or(VmError::Code(Code::Invalid))?;
    eval_suppress(
        &p.plans[step].1,
        &eff_tys[*base],
        keys.len(),
        aggs,
        &eff_tys[step],
        summary,
        batch_size,
    )
    .map_err(VmError::from)
}

pub(crate) fn combine_union_batches(
    left: Rc<Vec<ColumnBatch>>,
    right: Rc<Vec<ColumnBatch>>,
) -> Vec<ColumnBatch> {
    let mut combined = Rc::unwrap_or_clone(left);
    match Rc::try_unwrap(right) {
        Ok(rhs) => combined.extend(rhs),
        Err(rhs) => combined.extend(rhs.iter().cloned()),
    }
    combined
}
