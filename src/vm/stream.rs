#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::formats::ExactKeySet;
use crate::ir::sha256::hmac_sha256;
use crate::ir::{Base, Code, Field, MacEntry, ScalarTy, TableTy, Value, Wire, hex, quote};
use crate::vm::agg::{HashAggregateState, SummaryResult};
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch, ColumnBuilder};
use crate::vm::expr::{CompiledExpr, compile_expr, eval_expr_row, eval_filter_mask};
use crate::vm::rel::{RightJoinIndex, col_indices, col_pos, eval_longer_batch};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum VmError {
    Code(Code),
    Host(String),
}

impl VmError {
    #[must_use]
    pub fn into_code(self) -> Code {
        match self {
            Self::Code(c) => c,
            Self::Host(_) => Code::Invalid,
        }
    }

    #[must_use]
    pub fn into_message(self) -> String {
        match self {
            Self::Code(c) => format!("execution error: {}", Wire::render(&c)),
            Self::Host(s) => s,
        }
    }
}

impl From<Code> for VmError {
    fn from(c: Code) -> Self {
        Self::Code(c)
    }
}

impl From<String> for VmError {
    fn from(s: String) -> Self {
        Self::Host(s)
    }
}

pub enum MacLookup<'a> {
    Table(&'a [MacEntry]),
    Secrets(&'a BTreeMap<String, Rc<SecretBuf>>),
}

pub trait BatchConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError>;
    fn finish(&mut self) -> Result<(), VmError>;
}

pub struct SharedConsumer {
    inner: Rc<RefCell<Box<dyn BatchConsumer>>>,
}

impl SharedConsumer {
    #[must_use]
    pub fn new(consumer: Box<dyn BatchConsumer>) -> Self {
        Self {
            inner: Rc::new(RefCell::new(consumer)),
        }
    }

    #[must_use]
    pub fn clone_handle(&self) -> Self {
        Self {
            inner: Rc::clone(&self.inner),
        }
    }
}

pub struct SharedConsumerRef {
    pub handle: SharedConsumer,
    pub finish_on_drop: bool,
}

impl BatchConsumer for SharedConsumerRef {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        self.handle.inner.borrow_mut().push(batch)
    }

    fn finish(&mut self) -> Result<(), VmError> {
        if self.finish_on_drop {
            self.handle.inner.borrow_mut().finish()?;
        }
        Ok(())
    }
}

pub struct CollectConsumer {
    pub batches: Rc<RefCell<Vec<ColumnBatch>>>,
}

impl CollectConsumer {
    #[must_use]
    pub fn new(batches: Rc<RefCell<Vec<ColumnBatch>>>) -> Self {
        Self { batches }
    }
}

impl BatchConsumer for CollectConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        if !batch.is_empty() {
            self.batches.borrow_mut().push(batch);
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        Ok(())
    }
}

pub struct TeeConsumer {
    pub branches: Vec<Box<dyn BatchConsumer>>,
}

impl BatchConsumer for TeeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        if let Some((last, rest)) = self.branches.split_last_mut() {
            for b in rest {
                b.push(batch.clone())?;
            }
            last.push(batch)?;
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        for b in &mut self.branches {
            b.finish()?;
        }
        Ok(())
    }
}

pub struct WhereConsumer {
    fields: Vec<Field>,
    pred: crate::ir::Expr,
    next: Box<dyn BatchConsumer>,
}

impl WhereConsumer {
    #[must_use]
    pub fn new(fields: Vec<Field>, pred: crate::ir::Expr, next: Box<dyn BatchConsumer>) -> Self {
        Self { fields, pred, next }
    }
}

impl BatchConsumer for WhereConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let mask = eval_filter_mask(&self.pred, &self.fields, &batch)?;
        if mask.iter().all(|&m| m) {
            return self.next.push(batch);
        }
        if mask.iter().any(|&m| m) {
            let filtered = batch.filter_mask(&mask);
            self.next.push(filtered)?;
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct ProjectConsumer {
    indices: Vec<usize>,
    next: Box<dyn BatchConsumer>,
}

impl ProjectConsumer {
    pub fn new(
        in_ty: &TableTy,
        out_ty: &TableTy,
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let indices = col_indices(in_ty, &out_ty.names())?;
        Ok(Self { indices, next })
    }
}

impl BatchConsumer for ProjectConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let cols: Vec<Column> = self
            .indices
            .iter()
            .map(|&i| batch.cols[i].clone())
            .collect();
        self.next.push(ColumnBatch::from_cols(cols, batch.len))
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct DeriveConsumer {
    slots: Vec<(usize, CompiledExpr)>,
    out_tys: Vec<ScalarTy>,
    base_len: usize,
    next: Box<dyn BatchConsumer>,
}

impl DeriveConsumer {
    pub fn new(
        in_ty: &TableTy,
        out_ty: &TableTy,
        assign: &[(String, crate::ir::Expr)],
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let mut slots = Vec::with_capacity(assign.len());
        for (name, e) in assign {
            let ce = compile_expr(e, &in_ty.0)?;
            let pos = col_pos(out_ty, name)?;
            slots.push((pos, ce));
        }
        let out_tys = out_ty.0.iter().map(|f| f.1).collect();
        Ok(Self {
            slots,
            out_tys,
            base_len: in_ty.0.len(),
            next,
        })
    }
}

impl BatchConsumer for DeriveConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let mut derived_builders: Vec<ColumnBuilder> = self
            .slots
            .iter()
            .map(|(pos, _)| ColumnBuilder::new(self.out_tys[*pos], batch.len))
            .collect();

        for r in 0..batch.len {
            for (slot_idx, (_, ce)) in self.slots.iter().enumerate() {
                let val = eval_expr_row(ce, &batch, r)?;
                derived_builders[slot_idx].push_payload(&val);
            }
        }

        let mut cols = batch.cols;
        cols.resize_with(self.out_tys.len(), || {
            Column::empty(ScalarTy(crate::ir::Base::Int, false))
        });
        let _ = self.base_len;
        for ((pos, _), builder) in self.slots.iter().zip(derived_builders) {
            cols[*pos] = builder.finish();
        }
        self.next.push(ColumnBatch::from_cols(cols, batch.len))
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct LimitConsumer {
    remaining: usize,
    next: Box<dyn BatchConsumer>,
}

impl LimitConsumer {
    #[must_use]
    pub fn new(limit: usize, next: Box<dyn BatchConsumer>) -> Self {
        Self {
            remaining: limit,
            next,
        }
    }
}

impl BatchConsumer for LimitConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        if self.remaining == 0 || batch.is_empty() {
            return Ok(());
        }
        if batch.len <= self.remaining {
            self.remaining -= batch.len;
            self.next.push(batch)
        } else {
            let idx: Vec<usize> = (0..self.remaining).collect();
            self.remaining = 0;
            let sliced = batch.take_indices(&idx);
            self.next.push(sliced)
        }
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct RedactConsumer {
    indices: Vec<usize>,
    tys: Vec<ScalarTy>,
    next: Box<dyn BatchConsumer>,
}

impl RedactConsumer {
    pub fn new(
        in_ty: &TableTy,
        out_ty: &TableTy,
        cols: &[String],
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let indices = col_indices(in_ty, cols)?;
        let mut tys = Vec::with_capacity(indices.len());
        for &k in &indices {
            let ty = out_ty.0.get(k).ok_or(Code::Invalid)?.1;
            if ty != ScalarTy(Base::Text, false) {
                return Err(VmError::Code(Code::Invalid));
            }
            tys.push(ty);
        }
        Ok(Self { indices, tys, next })
    }
}

impl BatchConsumer for RedactConsumer {
    fn push(&mut self, mut batch: ColumnBatch) -> Result<(), VmError> {
        for (&ci, &ty) in self.indices.iter().zip(&self.tys) {
            let mut b = ColumnBuilder::new(ty, batch.len);
            for _ in 0..batch.len {
                b.push_text("[REDACTED]");
            }
            batch.cols[ci] = b.finish();
        }
        self.next.push(batch)
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct PseudonymizeConsumer {
    col_idx: usize,
    col_name: String,
    in_ty: ScalarTy,
    out_ty: ScalarTy,
    key_name: String,
    version: usize,
    macs: Option<Vec<MacEntry>>,
    secret: Option<Rc<SecretBuf>>,
    next: Box<dyn BatchConsumer>,
}

impl PseudonymizeConsumer {
    pub fn new_table(
        in_ty: &TableTy,
        out_ty: &TableTy,
        col_name: &str,
        key_name: String,
        version: usize,
        macs: Vec<MacEntry>,
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let col_idx = col_pos(in_ty, col_name)?;
        let out_col_ty = out_ty.0.get(col_idx).ok_or(Code::Invalid)?.1;
        if out_col_ty != ScalarTy(Base::Text, false) {
            return Err(VmError::Code(Code::Invalid));
        }
        Ok(Self {
            col_idx,
            col_name: col_name.to_owned(),
            in_ty: in_ty.0[col_idx].1,
            out_ty: out_col_ty,
            key_name,
            version,
            macs: Some(macs),
            secret: None,
            next,
        })
    }

    pub fn new_secret(
        in_ty: &TableTy,
        out_ty: &TableTy,
        col_name: &str,
        key_name: String,
        version: usize,
        secret: Rc<SecretBuf>,
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let col_idx = col_pos(in_ty, col_name)?;
        let out_col_ty = out_ty.0.get(col_idx).ok_or(Code::Invalid)?.1;
        if out_col_ty != ScalarTy(Base::Text, false) {
            return Err(VmError::Code(Code::Invalid));
        }
        Ok(Self {
            col_idx,
            col_name: col_name.to_owned(),
            in_ty: in_ty.0[col_idx].1,
            out_ty: out_col_ty,
            key_name,
            version,
            macs: None,
            secret: Some(secret),
            next,
        })
    }
}

impl BatchConsumer for PseudonymizeConsumer {
    fn push(&mut self, mut batch: ColumnBatch) -> Result<(), VmError> {
        let src_col = &batch.cols[self.col_idx];
        let mut b = ColumnBuilder::new(self.out_ty, batch.len);
        for r in 0..batch.len {
            let v = Value(self.in_ty, src_col.get_payload(r));
            let digest = if let Some(macs) = &self.macs {
                let mut found = macs.iter().filter(|m| {
                    m.0 == self.key_name && m.1 == self.version && m.2 == self.col_name && m.3 == v
                });
                let d = found.next().ok_or(Code::Invalid)?.4;
                if found.next().is_some() {
                    return Err(VmError::Code(Code::Invalid));
                }
                d
            } else if let Some(key_bytes) = &self.secret {
                let preimage = format!(
                    "(pseudonym {} {} {})\n",
                    self.version,
                    quote(&self.col_name),
                    v.render()
                );
                hmac_sha256(key_bytes.as_bytes(), preimage.as_bytes())
            } else {
                return Err(VmError::Code(Code::Denied));
            };
            b.push_text(&format!("{}-{}", self.version, hex(&digest)));
        }
        batch.cols[self.col_idx] = b.finish();
        self.next.push(batch)
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct LongerConsumer {
    in_ty: TableTy,
    out_ty: TableTy,
    melt_cols: Vec<String>,
    next: Box<dyn BatchConsumer>,
}

impl LongerConsumer {
    #[must_use]
    pub fn new(
        in_ty: TableTy,
        out_ty: TableTy,
        melt_cols: Vec<String>,
        next: Box<dyn BatchConsumer>,
    ) -> Self {
        Self {
            in_ty,
            out_ty,
            melt_cols,
            next,
        }
    }
}

impl BatchConsumer for LongerConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        for out_b in eval_longer_batch(&batch, &self.in_ty, &self.out_ty, &self.melt_cols)? {
            self.next.push(out_b)?;
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct DedupeConsumer {
    key_indices: Vec<usize>,
    tys: Vec<ScalarTy>,
    seen: ExactKeySet,
    builder: BatchBuilder,
    next: Box<dyn BatchConsumer>,
}

impl DedupeConsumer {
    pub fn new(
        in_ty: &TableTy,
        keys: Option<&[String]>,
        batch_size: usize,
        next: Box<dyn BatchConsumer>,
    ) -> Result<Self, VmError> {
        let key_indices = match keys {
            Some(ns) => col_indices(in_ty, ns)?,
            None => (0..in_ty.0.len()).collect(),
        };
        let tys: Vec<ScalarTy> = in_ty.0.iter().map(|f| f.1).collect();
        Ok(Self {
            key_indices,
            tys: tys.clone(),
            seen: ExactKeySet::new(),
            builder: BatchBuilder::new(tys, batch_size.max(1)),
            next,
        })
    }
}

impl BatchConsumer for DedupeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        let _ = &self.tys;
        for r in 0..batch.len {
            if self
                .seen
                .insert_batch_row(&batch.cols, &self.key_indices, r)
            {
                self.builder.push_batch_row(&batch, r);
                if self.builder.is_full()
                    && let Some(full) = self.builder.flush()
                {
                    self.next.push(full)?;
                }
            }
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        if let Some(rem) = self.builder.flush() {
            self.next.push(rem)?;
        }
        self.next.finish()
    }
}

pub struct JoinLeftStreamConsumer {
    index: RightJoinIndex,
    next: Box<dyn BatchConsumer>,
}

impl JoinLeftStreamConsumer {
    #[must_use]
    pub fn new(index: RightJoinIndex, next: Box<dyn BatchConsumer>) -> Self {
        Self { index, next }
    }
}

impl BatchConsumer for JoinLeftStreamConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        for b in self.index.probe(&[batch])? {
            self.next.push(b)?;
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        self.next.finish()
    }
}

pub struct SummarizeConsumer {
    state: Option<HashAggregateState>,
    slot: Option<Rc<RefCell<Option<SummaryResult>>>>,
    next: Option<Box<dyn BatchConsumer>>,
}

impl SummarizeConsumer {
    #[must_use]
    pub fn new(
        state: HashAggregateState,
        slot: Option<Rc<RefCell<Option<SummaryResult>>>>,
        next: Option<Box<dyn BatchConsumer>>,
    ) -> Self {
        Self {
            state: Some(state),
            slot,
            next,
        }
    }
}

impl BatchConsumer for SummarizeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<(), VmError> {
        if let Some(st) = self.state.as_mut() {
            st.push_batch(&batch)?;
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), VmError> {
        let Some(st) = self.state.take() else {
            return Ok(());
        };
        let summary = st.finish()?;
        let batches_opt = if self.next.is_some() {
            Some(summary.batches.clone())
        } else {
            None
        };
        if let Some(slot) = &self.slot {
            *slot.borrow_mut() = Some(summary);
        }
        if let (Some(batches), Some(mut next)) = (batches_opt, self.next.take()) {
            for b in batches {
                next.push(b)?;
            }
            next.finish()?;
        }
        Ok(())
    }
}

pub fn push_batches_through(
    batches: &[ColumnBatch],
    mut consumer: Box<dyn BatchConsumer>,
) -> Result<(), VmError> {
    for b in batches {
        consumer.push(b.clone())?;
    }
    consumer.finish()
}
