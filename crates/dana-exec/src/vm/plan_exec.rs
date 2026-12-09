#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::plan::{PlanAnalysis, SqlGroup};
use crate::vm::batch::ColumnBatch;
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::rel::{col_pos, eval_shuffle_live};
use crate::vm::stream::{BatchConsumer, ChainConsumer, MacLookup, UnaryStage, VmError};
use dana_core::ir::{Arm, Code, MacEntry, Op, Program, Source, TableTy};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub(crate) type BatchSlot = Rc<RefCell<Option<Rc<Vec<ColumnBatch>>>>>;

pub(crate) struct LiveSinkConsumer {
    pub(crate) writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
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
    step_ty: &TableTy,
    sink_ty: &TableTy,
    writer: Rc<RefCell<Option<Box<dyn LiveSinkWriter>>>>,
) -> Result<Box<dyn BatchConsumer>, VmError> {
    let base: Box<dyn BatchConsumer> = Box::new(LiveSinkConsumer { writer });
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
