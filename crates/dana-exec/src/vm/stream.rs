#![forbid(unsafe_code)]

use crate::formats::ExactKeySet;
use crate::secret::SecretBuf;
use crate::vm::agg::{HashAggregateState, SummaryResult};
use crate::vm::batch::{BatchBuilder, Column, ColumnBatch, ColumnBuilder};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget};
use crate::vm::expr::{CompiledExpr, compile_expr, eval_expr_row, eval_filter_mask};
use crate::vm::rel::{col_indices, col_pos, eval_longer_batch};
use dana_core::ir::sha256::hmac_sha256;
use dana_core::ir::{
    Base, Binary, Code, Expr, Field, MacEntry, ScalarTy, TableTy, Term, Unary, Value, Wire, hex,
    quote,
};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum VmError {
    Code(Code),
    Host(String),
    Located {
        location: String,
        source: Box<VmError>,
    },
}

impl VmError {
    #[must_use]
    pub fn at_step(self, step: usize) -> Self {
        match self {
            Self::Located { .. } => self,
            other => Self::Located {
                location: format!("step=p{step}"),
                source: Box::new(other),
            },
        }
    }

    #[must_use]
    pub fn at_sink(self, sink: &str) -> Self {
        match self {
            Self::Located { .. } => self,
            other => Self::Located {
                location: format!("sink={sink}"),
                source: Box::new(other),
            },
        }
    }

    #[must_use]
    pub fn unwrap_location(self) -> (Option<String>, Self) {
        match self {
            Self::Located { location, source } => (Some(location), *source),
            other => (None, other),
        }
    }

    #[must_use]
    pub fn into_code(self) -> Code {
        match self {
            Self::Code(c) => c,
            Self::Host(_) => Code::Invalid,
            Self::Located { source, .. } => source.into_code(),
        }
    }

    #[must_use]
    pub fn into_message(self) -> String {
        match self {
            Self::Code(c) => format!("execution error: {}", Wire::render(&c)),
            Self::Host(s) => s,
            Self::Located { source, .. } => source.into_message(),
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
    Table(Rc<[MacEntry]>),
    Secrets(&'a BTreeMap<String, Rc<SecretBuf>>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushFlow {
    Continue,
    Done,
}

pub trait IntoPushFlow {
    fn into_push_flow(self) -> PushFlow;
}

impl IntoPushFlow for () {
    fn into_push_flow(self) -> PushFlow {
        PushFlow::Continue
    }
}

impl IntoPushFlow for PushFlow {
    fn into_push_flow(self) -> PushFlow {
        self
    }
}

pub(crate) fn expr_is_total(expr: &Expr) -> bool {
    match &expr.term {
        Term::Lit(_) | Term::Field(_) => true,
        Term::If(c, a, b) => expr_is_total(c) && expr_is_total(a) && expr_is_total(b),
        Term::Un(op, a) => {
            if !expr_is_total(a) {
                return false;
            }
            match op {
                Unary::Not
                | Unary::Trim
                | Unary::Lower
                | Unary::Upper
                | Unary::Len
                | Unary::Empty
                | Unary::Coarsen
                | Unary::Year
                | Unary::Month
                | Unary::Day
                | Unary::Hour
                | Unary::Dow
                | Unary::ToDate
                | Unary::ToDecimal
                | Unary::ToFloat
                | Unary::TryParseInt
                | Unary::TryParseDecimal
                | Unary::TryParseFloat
                | Unary::TryParseBool
                | Unary::TryParseDate
                | Unary::TryParseTimestamp => true,
                Unary::Neg | Unary::Abs => matches!(a.ty.base, Base::Decimal | Base::Float),
                Unary::Floor | Unary::Ceil => a.ty.base == Base::Float,
                Unary::ToInt | Unary::ValidateToken | Unary::ValidatePattern(_) => false,
            }
        }
        Term::Bin(op, a, b) => {
            if !expr_is_total(a) || !expr_is_total(b) {
                return false;
            }
            match op {
                Binary::Eq
                | Binary::Ne
                | Binary::Lt
                | Binary::Le
                | Binary::Gt
                | Binary::Ge
                | Binary::And
                | Binary::Or
                | Binary::Default
                | Binary::Contains
                | Binary::StartsWith
                | Binary::EndsWith => true,
                Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Mod => false,
            }
        }
        Term::Ter(_, a, b, c) => expr_is_total(a) && expr_is_total(b) && expr_is_total(c),
        Term::Interpolate(_, parts) => parts.iter().all(|(e, _)| expr_is_total(e)),
        Term::Bucket(..) | Term::Round(..) => false,
    }
}

pub trait BatchConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<PushFlow, VmError>;
    fn finish(&mut self) -> Result<(), VmError>;
}

pub struct TeeConsumer {
    branches: Vec<Box<dyn BatchConsumer>>,
    done: Vec<bool>,
}

impl TeeConsumer {
    #[must_use]
    pub fn new(branches: Vec<Box<dyn BatchConsumer>>) -> Self {
        let done = vec![false; branches.len()];
        Self { branches, done }
    }
}

impl BatchConsumer for TeeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<PushFlow, VmError> {
        let active: Vec<usize> = self
            .done
            .iter()
            .enumerate()
            .filter_map(|(i, &d)| (!d).then_some(i))
            .collect();
        if let Some((&last, rest)) = active.split_last() {
            for &idx in rest {
                if self.branches[idx].push(batch.clone())? == PushFlow::Done {
                    self.done[idx] = true;
                }
            }
            if self.branches[last].push(batch)? == PushFlow::Done {
                self.done[last] = true;
            }
        }
        if self.done.iter().all(|&d| d) {
            Ok(PushFlow::Done)
        } else {
            Ok(PushFlow::Continue)
        }
    }

    fn finish(&mut self) -> Result<(), VmError> {
        for b in &mut self.branches {
            b.finish()?;
        }
        Ok(())
    }
}

pub enum UnaryStage {
    Where {
        fields: Vec<Field>,
        pred: dana_core::ir::Expr,
    },
    Project {
        indices: Vec<usize>,
    },
    Derive {
        slots: Vec<(usize, CompiledExpr)>,
        out_tys: Vec<ScalarTy>,
        total: bool,
    },
    Limit {
        remaining: usize,
    },
    Redact {
        indices: Vec<usize>,
        tys: Vec<ScalarTy>,
    },
    Pseudonymize {
        col_idx: usize,
        col_name: String,
        in_ty: ScalarTy,
        out_ty: ScalarTy,
        key_name: String,
        version: usize,
        macs: Option<Rc<[MacEntry]>>,
        secret: Option<Rc<SecretBuf>>,
    },
    Longer {
        in_ty: TableTy,
        out_ty: TableTy,
        melt_cols: Vec<String>,
    },
    Dedupe {
        key_indices: Vec<usize>,
        seen: ExactKeySet,
        builder: BatchBuilder,
        mem: MemoryReservation,
    },
}

impl UnaryStage {
    #[must_use]
    pub fn filter(fields: Vec<Field>, pred: dana_core::ir::Expr) -> Self {
        Self::Where { fields, pred }
    }

    pub fn project(in_ty: &TableTy, out_ty: &TableTy) -> Result<Self, VmError> {
        Ok(Self::Project {
            indices: col_indices(in_ty, &out_ty.names())?,
        })
    }

    pub fn derive(
        in_ty: &TableTy,
        out_ty: &TableTy,
        assign: &[(String, dana_core::ir::Expr)],
    ) -> Result<Self, VmError> {
        let mut slots = Vec::with_capacity(assign.len());
        for (name, e) in assign {
            let ce = compile_expr(e, &in_ty.fields)?;
            let pos = col_pos(out_ty, name)?;
            slots.push((pos, ce));
        }
        let out_tys = out_ty.fields.iter().map(|f| f.ty).collect();
        let total = assign.iter().all(|(_, e)| expr_is_total(e));
        Ok(Self::Derive {
            slots,
            out_tys,
            total,
        })
    }

    #[must_use]
    pub fn limit(limit: usize) -> Self {
        Self::Limit { remaining: limit }
    }

    pub fn redact(in_ty: &TableTy, out_ty: &TableTy, cols: &[String]) -> Result<Self, VmError> {
        let indices = col_indices(in_ty, cols)?;
        let mut tys = Vec::with_capacity(indices.len());
        for &k in &indices {
            let ty = out_ty.fields.get(k).ok_or(Code::Invalid)?.ty;
            if ty != ScalarTy::required(Base::Text) {
                return Err(VmError::Code(Code::Invalid));
            }
            tys.push(ty);
        }
        Ok(Self::Redact { indices, tys })
    }

    pub fn pseudonymize_table(
        in_ty: &TableTy,
        out_ty: &TableTy,
        col_name: &str,
        key_name: String,
        version: usize,
        macs: Rc<[MacEntry]>,
    ) -> Result<Self, VmError> {
        let col_idx = col_pos(in_ty, col_name)?;
        let out_col_ty = out_ty.fields.get(col_idx).ok_or(Code::Invalid)?.ty;
        if out_col_ty != ScalarTy::required(Base::Text) {
            return Err(VmError::Code(Code::Invalid));
        }
        Ok(Self::Pseudonymize {
            col_idx,
            col_name: col_name.to_owned(),
            in_ty: in_ty.fields[col_idx].ty,
            out_ty: out_col_ty,
            key_name,
            version,
            macs: Some(macs),
            secret: None,
        })
    }

    pub fn pseudonymize_secret(
        in_ty: &TableTy,
        out_ty: &TableTy,
        col_name: &str,
        key_name: String,
        version: usize,
        secret: Rc<SecretBuf>,
    ) -> Result<Self, VmError> {
        let col_idx = col_pos(in_ty, col_name)?;
        let out_col_ty = out_ty.fields.get(col_idx).ok_or(Code::Invalid)?.ty;
        if out_col_ty != ScalarTy::required(Base::Text) {
            return Err(VmError::Code(Code::Invalid));
        }
        Ok(Self::Pseudonymize {
            col_idx,
            col_name: col_name.to_owned(),
            in_ty: in_ty.fields[col_idx].ty,
            out_ty: out_col_ty,
            key_name,
            version,
            macs: None,
            secret: Some(secret),
        })
    }

    #[must_use]
    pub fn longer(in_ty: TableTy, out_ty: TableTy, melt_cols: Vec<String>) -> Self {
        Self::Longer {
            in_ty,
            out_ty,
            melt_cols,
        }
    }

    pub fn dedupe(
        in_ty: &TableTy,
        keys: Option<&[String]>,
        batch_size: usize,
        budget: &VmMemoryBudget,
    ) -> Result<Self, VmError> {
        let key_indices = match keys {
            Some(ns) => col_indices(in_ty, ns)?,
            None => (0..in_ty.fields.len()).collect(),
        };
        let tys: Vec<ScalarTy> = in_ty.fields.iter().map(|f| f.ty).collect();
        Ok(Self::Dedupe {
            key_indices,
            seen: ExactKeySet::new(),
            builder: BatchBuilder::new(tys, batch_size.max(1)),
            mem: budget.reservation(),
        })
    }

    fn process_batch(
        &mut self,
        batch: ColumnBatch,
        out: &mut Vec<ColumnBatch>,
    ) -> Result<(), VmError> {
        match self {
            Self::Where { fields, pred } => {
                let mask = eval_filter_mask(pred, fields, &batch)?;
                if mask.iter().all(|&m| m) {
                    out.push(batch);
                } else if mask.iter().any(|&m| m) {
                    out.push(batch.filter_mask(&mask));
                }
            }
            Self::Project { indices } => {
                let cols: Vec<Column> = indices.iter().map(|&i| batch.cols[i].clone()).collect();
                out.push(ColumnBatch::from_cols(cols, batch.len));
            }
            Self::Derive { slots, out_tys, .. } => {
                out.push(eval_derive_batch(batch, slots, out_tys)?);
            }
            Self::Limit { remaining } => {
                if *remaining == 0 || batch.is_empty() {
                    return Ok(());
                }
                if batch.len <= *remaining {
                    *remaining -= batch.len;
                    out.push(batch);
                } else {
                    let idx: Vec<usize> = (0..*remaining).collect();
                    *remaining = 0;
                    out.push(batch.take_indices(&idx));
                }
            }
            Self::Redact { indices, tys } => {
                out.push(eval_redact_batch(batch, indices, tys));
            }
            Self::Pseudonymize {
                col_idx,
                col_name,
                in_ty,
                out_ty,
                key_name,
                version,
                macs,
                secret,
            } => {
                out.push(eval_pseudonymize_batch(
                    batch,
                    &PseudonymizeParams {
                        col_idx: *col_idx,
                        col_name,
                        in_ty: *in_ty,
                        out_ty: *out_ty,
                        key_name,
                        version: *version,
                        macs: macs.as_deref(),
                        secret: secret.as_deref(),
                    },
                )?);
            }
            Self::Longer {
                in_ty,
                out_ty,
                melt_cols,
            } => {
                out.extend(eval_longer_batch(&batch, in_ty, out_ty, melt_cols)?);
            }
            Self::Dedupe {
                key_indices,
                seen,
                builder,
                mem,
            } => {
                eval_dedupe_batch(&batch, key_indices, seen, builder, mem, out)?;
            }
        }
        Ok(())
    }

    fn is_total(&self) -> bool {
        match self {
            Self::Where { pred, .. } => expr_is_total(pred),
            Self::Derive { total, .. } => *total,
            Self::Project { .. }
            | Self::Limit { .. }
            | Self::Redact { .. }
            | Self::Longer { .. }
            | Self::Dedupe { .. } => true,
            Self::Pseudonymize { .. } => false,
        }
    }

    fn is_exhausted(&self) -> bool {
        matches!(self, Self::Limit { remaining: 0 })
    }

    fn finish_stage(&mut self, out: &mut Vec<ColumnBatch>) {
        if let Self::Dedupe { builder, .. } = self
            && let Some(rem) = builder.flush()
        {
            out.push(rem);
        }
    }
}

fn eval_derive_batch(
    batch: ColumnBatch,
    slots: &[(usize, CompiledExpr)],
    out_tys: &[ScalarTy],
) -> Result<ColumnBatch, VmError> {
    let mut derived_builders: Vec<ColumnBuilder> = slots
        .iter()
        .map(|(pos, _)| ColumnBuilder::new(out_tys[*pos], batch.len))
        .collect();
    for r in 0..batch.len {
        for (slot_idx, (_, ce)) in slots.iter().enumerate() {
            let val = eval_expr_row(ce, &batch, r)?;
            derived_builders[slot_idx].push_payload(&val);
        }
    }
    let mut cols = batch.cols;
    cols.resize_with(out_tys.len(), || {
        Column::empty(ScalarTy::required(Base::Int))
    });
    for ((pos, _), builder) in slots.iter().zip(derived_builders) {
        cols[*pos] = builder.finish();
    }
    Ok(ColumnBatch::from_cols(cols, batch.len))
}

fn eval_redact_batch(mut batch: ColumnBatch, indices: &[usize], tys: &[ScalarTy]) -> ColumnBatch {
    for (&ci, &ty) in indices.iter().zip(tys.iter()) {
        let mut b = ColumnBuilder::new(ty, batch.len);
        for _ in 0..batch.len {
            b.push_text("[REDACTED]");
        }
        batch.cols[ci] = b.finish();
    }
    batch
}

struct PseudonymizeParams<'a> {
    col_idx: usize,
    col_name: &'a str,
    in_ty: ScalarTy,
    out_ty: ScalarTy,
    key_name: &'a str,
    version: usize,
    macs: Option<&'a [MacEntry]>,
    secret: Option<&'a SecretBuf>,
}

fn eval_pseudonymize_batch(
    mut batch: ColumnBatch,
    params: &PseudonymizeParams<'_>,
) -> Result<ColumnBatch, VmError> {
    let src_col = &batch.cols[params.col_idx];
    let mut b = ColumnBuilder::new(params.out_ty, batch.len);
    for r in 0..batch.len {
        let v = Value(params.in_ty, src_col.get_payload(r));
        let digest = if let Some(macs) = params.macs {
            let mut found = macs.iter().filter(|m| {
                m.0 == params.key_name
                    && m.1 == params.version
                    && m.2 == params.col_name
                    && m.3 == v
            });
            let d = found.next().ok_or(Code::Invalid)?.4;
            if found.next().is_some() {
                return Err(VmError::Code(Code::Invalid));
            }
            d
        } else if let Some(key_bytes) = params.secret {
            let preimage = format!(
                "(pseudonym {} {} {})\n",
                params.version,
                quote(params.col_name),
                v.render()
            );
            hmac_sha256(key_bytes.as_bytes(), preimage.as_bytes())
        } else {
            return Err(VmError::Code(Code::Denied));
        };
        b.push_text(&format!("{}-{}", params.version, hex(&digest)));
    }
    batch.cols[params.col_idx] = b.finish();
    Ok(batch)
}

fn eval_dedupe_batch(
    batch: &ColumnBatch,
    key_indices: &[usize],
    seen: &mut ExactKeySet,
    builder: &mut BatchBuilder,
    mem: &mut MemoryReservation,
    out: &mut Vec<ColumnBatch>,
) -> Result<(), VmError> {
    for r in 0..batch.len {
        if let Some(added) = seen.insert_batch_row_tracked(&batch.cols, key_indices, r) {
            mem.reserve(added)?;
            builder.push_batch_row(batch, r);
            if builder.is_full()
                && let Some(full) = builder.flush()
            {
                out.push(full);
            }
        }
    }
    Ok(())
}

pub struct ChainConsumer {
    stages: Vec<(Option<usize>, UnaryStage)>,
    tail: Box<dyn BatchConsumer>,
}

impl ChainConsumer {
    #[must_use]
    pub fn wrap(stages: Vec<UnaryStage>, tail: Box<dyn BatchConsumer>) -> Box<dyn BatchConsumer> {
        let located = stages.into_iter().map(|s| (None, s)).collect();
        Self::wrap_located(located, tail)
    }

    #[must_use]
    pub fn wrap_located(
        stages: Vec<(Option<usize>, UnaryStage)>,
        tail: Box<dyn BatchConsumer>,
    ) -> Box<dyn BatchConsumer> {
        if stages.is_empty() {
            tail
        } else {
            Box::new(Self { stages, tail })
        }
    }
}

impl BatchConsumer for ChainConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<PushFlow, VmError> {
        let mut cur = vec![batch];
        let mut next = Vec::new();
        let mut all_upstream_total = true;
        let mut stop_upstream = false;
        for (step, stage) in &mut self.stages {
            if !cur.is_empty() {
                next.clear();
                for b in cur.drain(..) {
                    stage.process_batch(b, &mut next).map_err(|e| match *step {
                        Some(st) => e.at_step(st),
                        None => e,
                    })?;
                }
                std::mem::swap(&mut cur, &mut next);
            }
            if all_upstream_total && stage.is_exhausted() {
                stop_upstream = true;
            }
            all_upstream_total &= stage.is_total();
        }
        let mut tail_done = false;
        for b in cur {
            if self.tail.push(b)? == PushFlow::Done {
                tail_done = true;
                break;
            }
        }
        if stop_upstream || (all_upstream_total && tail_done) {
            Ok(PushFlow::Done)
        } else {
            Ok(PushFlow::Continue)
        }
    }

    fn finish(&mut self) -> Result<(), VmError> {
        let mut pending: Vec<ColumnBatch> = Vec::new();
        let mut next: Vec<ColumnBatch> = Vec::new();
        for (step, stage) in &mut self.stages {
            next.clear();
            for b in pending.drain(..) {
                stage.process_batch(b, &mut next).map_err(|e| match *step {
                    Some(st) => e.at_step(st),
                    None => e,
                })?;
            }
            stage.finish_stage(&mut next);
            std::mem::swap(&mut pending, &mut next);
        }
        for b in pending {
            if self.tail.push(b)? == PushFlow::Done {
                break;
            }
        }
        self.tail.finish()
    }
}

pub struct SummarizeConsumer {
    step: Option<usize>,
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
        step: Option<usize>,
    ) -> Self {
        Self {
            step,
            state: Some(state),
            slot,
            next,
        }
    }
}

impl BatchConsumer for SummarizeConsumer {
    fn push(&mut self, batch: ColumnBatch) -> Result<PushFlow, VmError> {
        if let Some(st) = self.state.as_mut() {
            st.push_batch(&batch).map_err(|err| match self.step {
                Some(s) => err.at_step(s),
                None => err,
            })?;
        }
        Ok(PushFlow::Continue)
    }

    fn finish(&mut self) -> Result<(), VmError> {
        let Some(st) = self.state.take() else {
            return Ok(());
        };
        let summary = st.finish().map_err(|e| {
            let err = VmError::from(e);
            match self.step {
                Some(s) => err.at_step(s),
                None => err,
            }
        })?;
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
                if next.push(b)? == PushFlow::Done {
                    break;
                }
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
        if consumer.push(b.clone())? == PushFlow::Done {
            break;
        }
    }
    consumer.finish()
}
