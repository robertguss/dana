#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::ir::{Code, MacEntry, Op, Source, TableTy};
use crate::plan::{PlanAnalysis, SqlGroup};
use crate::vm::batch::ColumnBatch;
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::rel::eval_shuffle_live;
use crate::vm::stream::{
    BatchConsumer, DedupeConsumer, DeriveConsumer, LimitConsumer, LongerConsumer, MacLookup,
    ProjectConsumer, PseudonymizeConsumer, RedactConsumer, VmError, WhereConsumer,
};
use std::rc::Rc;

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

pub(crate) fn build_step_consumer<'a>(
    op: &Op,
    in_ty: &TableTy,
    out_ty: &TableTy,
    macs: MacLookup<'a>,
    batch_size: usize,
    next: Box<dyn BatchConsumer>,
) -> Result<Box<dyn BatchConsumer>, VmError> {
    match op {
        Op::Where(_, pred) => Ok(Box::new(WhereConsumer::new(
            in_ty.fields.clone(),
            pred.clone(),
            next,
        ))),
        Op::Select(..) | Op::Drop(..) => Ok(Box::new(ProjectConsumer::new(in_ty, out_ty, next)?)),
        Op::Rename(..) | Op::Declassify(..) => Ok(next),
        Op::Derive(_, assign) => Ok(Box::new(DeriveConsumer::new(in_ty, out_ty, assign, next)?)),
        Op::Limit(_, n) => Ok(Box::new(LimitConsumer::new(*n, next))),
        Op::Redact(_, cols) => Ok(Box::new(RedactConsumer::new(in_ty, out_ty, cols, next)?)),
        Op::Pseudonymize(_, col, key, version) => match macs {
            MacLookup::Table(list) => Ok(Box::new(PseudonymizeConsumer::new_table(
                in_ty,
                out_ty,
                col,
                key.clone(),
                *version,
                list,
                next,
            )?)),
            MacLookup::Secrets(map) => {
                let secret = Rc::clone(map.get(key).ok_or_else(|| {
                    VmError::Host(format!(
                        "missing runtime secret key '{key}' for pseudonymize"
                    ))
                })?);
                Ok(Box::new(PseudonymizeConsumer::new_secret(
                    in_ty,
                    out_ty,
                    col,
                    key.clone(),
                    *version,
                    secret,
                    next,
                )?))
            }
        },
        Op::Longer(_, cols, _, _) => Ok(Box::new(LongerConsumer::new(
            in_ty.clone(),
            out_ty.clone(),
            cols.clone(),
            next,
        ))),
        Op::Distinct(_) => Ok(Box::new(DedupeConsumer::new(
            in_ty, None, batch_size, next,
        )?)),
        Op::Dedupe(_, cols) => Ok(Box::new(DedupeConsumer::new(
            in_ty,
            Some(cols),
            batch_size,
            next,
        )?)),
        _ => Err(VmError::Code(Code::Invalid)),
    }
}
