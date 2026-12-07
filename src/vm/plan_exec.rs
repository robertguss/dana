#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::ir::check::require;
use crate::ir::{
    Arm, Code, Destination, Label, MacEntry, Op, Parsed, Payload, Permutation, Program, Source,
    TableTy, Trust, Value,
};
use crate::plan::{PlanAnalysis, SqlGroup};
use crate::vm::agg::{HashAggregateState, SummaryResult, eval_suppress};
use crate::vm::batch::{ColumnBatch, batches_to_rows};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::rel::{
    RightJoinIndex, col_indices, eval_distinct_dedupe, eval_shuffle_checked, eval_sort, eval_wider,
    eval_window,
};
use crate::vm::stream::{
    BatchConsumer, CollectConsumer, DedupeConsumer, DeriveConsumer, LimitConsumer, LongerConsumer,
    MacLookup, ProjectConsumer, PseudonymizeConsumer, RedactConsumer, VmError, WhereConsumer,
    push_batches_through,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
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

pub struct EvalBatchResult {
    pub steps: Vec<Vec<ColumnBatch>>,
    pub intents: Vec<Vec<Vec<Value>>>,
}

pub struct EvalOpts<'a> {
    pub perms: &'a [Permutation],
    pub macs: &'a [MacEntry],
    pub reachable_filter: Option<&'a BTreeSet<usize>>,
    pub is_test_mode: bool,
    pub batch_size: usize,
}

#[must_use]
pub fn sanitize_formula(s: &str, trust: Trust) -> String {
    let hazardous = s.starts_with(['\t', '\r', '\n'])
        || s.trim_start_matches(|c: char| c.is_whitespace() || c.is_control())
            .starts_with(['=', '+', '-', '@']);
    if trust == Trust::Untrusted || hazardous {
        format!("'{s}")
    } else {
        s.to_owned()
    }
}

pub fn eval_program_in_memory(
    p: &Program,
    source_batches: &[[Vec<ColumnBatch>; 2]],
    opts: EvalOpts<'_>,
    outcome: &mut Label,
) -> Parsed<EvalBatchResult> {
    let EvalOpts {
        perms,
        macs,
        reachable_filter,
        is_test_mode,
        batch_size,
    } = opts;
    let mut step_batches: Vec<Vec<ColumnBatch>> = vec![Vec::new(); p.2.len()];
    let mut summaries: Vec<Option<SummaryResult>> = (0..p.2.len()).map(|_| None).collect();

    let mut needed_people: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for plan in &p.2 {
        match &plan.1 {
            Op::Groups(j, _, person, _) | Op::Cells(j, _, person, _) => {
                if let Some(Op::Summarize(base, _, _)) = p.2.get(*j).map(|pl| &pl.1) {
                    let ci = crate::vm::rel::col_pos(&p.2[*base].0, person)?;
                    needed_people.entry(*j).or_default().insert(ci);
                }
            }
            _ => {}
        }
    }

    for (i, plan) in p.2.iter().enumerate() {
        if let Some(filter) = reachable_filter
            && !filter.contains(&i)
        {
            continue;
        }
        *outcome = outcome.join(&plan.0.4);
        let op = &plan.1;
        let out_ty = &plan.0;
        let batches = match op {
            Op::Read(src_idx, arm) => {
                source_batches[*src_idx][usize::from(*arm == Arm::Bad)].clone()
            }
            Op::Summarize(j, keys, aggs) => {
                let pcols: Vec<usize> = needed_people
                    .get(&i)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default();
                let mut st =
                    HashAggregateState::new(&p.2[*j].0, out_ty, keys, aggs, pcols, batch_size)?;
                for b in &step_batches[*j] {
                    st.push_batch(b)?;
                }
                let res = st.finish()?;
                let out_b = res.batches.clone();
                if needed_people.contains_key(&i) {
                    summaries[i] = Some(res);
                }
                out_b
            }
            Op::Groups(j, ..) | Op::Cells(j, ..) => {
                let Op::Summarize(base, keys, aggs) = &p.2[*j].1 else {
                    return Err(Code::Invalid);
                };
                let summary = summaries[*j].as_ref().ok_or(Code::Invalid)?;
                eval_suppress(
                    op,
                    &p.2[*base].0,
                    keys.len(),
                    aggs,
                    out_ty,
                    summary,
                    batch_size,
                )?
            }
            Op::Sort(j, order) => eval_sort(&step_batches[*j], &p.2[*j].0, order, batch_size)?,
            Op::Distinct(j) => {
                eval_distinct_dedupe(&step_batches[*j], &p.2[*j].0, None, batch_size)?
            }
            Op::Dedupe(j, cols) => {
                eval_distinct_dedupe(&step_batches[*j], &p.2[*j].0, Some(cols), batch_size)?
            }
            Op::Join(kind, a, b, keys) => RightJoinIndex::build(
                *kind,
                step_batches[*b].clone(),
                &p.2[*a].0,
                &p.2[*b].0,
                out_ty,
                keys,
                batch_size,
            )?
            .probe(&step_batches[*a])?,
            Op::Window(j, names, orders, wins) => eval_window(
                &step_batches[*j],
                &p.2[*j].0,
                out_ty,
                names,
                orders,
                wins,
                batch_size,
            )?,
            Op::Wider(j, n, v, cols) => eval_wider(
                &step_batches[*j],
                &p.2[*j].0,
                out_ty,
                n,
                v,
                cols,
                batch_size,
            )?,
            Op::Shuffle(j) => {
                if is_test_mode {
                    step_batches[*j].clone()
                } else {
                    let row_count: usize = step_batches[*j].iter().map(|b| b.len).sum();
                    let mut entries = perms.iter().filter(|e| e.0 == i && e.1 == row_count);
                    let perm = &entries.next().ok_or(Code::Invalid)?.2;
                    require(entries.next().is_none())?;
                    eval_shuffle_checked(&step_batches[*j], &p.2[*j].0, perm, batch_size)?
                }
            }
            Op::Union(a, b) => {
                let mut combined = step_batches[*a].clone();
                combined.extend(step_batches[*b].iter().cloned());
                combined
            }
            Op::Where(..)
            | Op::Select(..)
            | Op::Drop(..)
            | Op::Rename(..)
            | Op::Derive(..)
            | Op::Limit(..)
            | Op::Redact(..)
            | Op::Pseudonymize(..)
            | Op::Declassify(..)
            | Op::Longer(..) => {
                let parent = op_deps(op)[0];
                let slot = Rc::new(RefCell::new(Vec::new()));
                let col = Box::new(CollectConsumer::new(Rc::clone(&slot)));
                let consumer = build_step_consumer(
                    op,
                    &p.2[parent].0,
                    out_ty,
                    MacLookup::Table(macs),
                    batch_size,
                    col,
                )
                .map_err(VmError::into_code)?;
                push_batches_through(&step_batches[parent], consumer)
                    .map_err(VmError::into_code)?;
                slot.borrow().clone()
            }
        };
        step_batches[i] = batches;
    }

    let mut intents_rows = Vec::new();
    for s in &p.3 {
        if let Some(filter) = reachable_filter
            && !filter.contains(&s.2)
        {
            intents_rows.push(Vec::new());
            continue;
        }
        if matches!(s.1.0, Destination::DbUpsert(..)) || reachable_filter.is_some() {
            *outcome = outcome.join(&s.1.1.all());
        }
        let rows = batches_to_rows(&step_batches[s.2]);
        match &s.1.0 {
            Destination::DbUpsert(_, _, keys) => {
                let idx = col_indices(&s.1.1, keys)?;
                let mut seen = BTreeSet::new();
                for r in &rows {
                    let k: Vec<Value> = idx.iter().map(|&ci| r[ci].clone()).collect();
                    if !seen.insert(k) {
                        return Err(Code::Duplicate);
                    }
                }
                intents_rows.push(rows);
            }
            Destination::File(_, _, true) => {
                let mut sanitized = rows;
                for r in &mut sanitized {
                    for (f, v) in s.1.1.0.iter().zip(r) {
                        if let Payload::Text(x) = &mut v.1 {
                            *x = sanitize_formula(x, f.2.1);
                        }
                    }
                }
                intents_rows.push(sanitized);
            }
            _ => intents_rows.push(rows),
        }
    }

    Ok(EvalBatchResult {
        steps: step_batches,
        intents: intents_rows,
    })
}

pub(crate) fn op_deps(op: &Op) -> Vec<usize> {
    match op {
        Op::Read(..) => Vec::new(),
        Op::Join(_, a, b, _) | Op::Union(a, b) => vec![*a, *b],
        Op::Where(j, _)
        | Op::Select(j, _)
        | Op::Drop(j, _)
        | Op::Rename(j, _)
        | Op::Derive(j, _)
        | Op::Sort(j, _)
        | Op::Limit(j, _)
        | Op::Distinct(j)
        | Op::Dedupe(j, _)
        | Op::Summarize(j, _, _)
        | Op::Window(j, _, _, _)
        | Op::Wider(j, _, _, _)
        | Op::Longer(j, _, _, _)
        | Op::Redact(j, _)
        | Op::Pseudonymize(j, _, _, _)
        | Op::Groups(j, _, _, _)
        | Op::Cells(j, _, _, _)
        | Op::Shuffle(j)
        | Op::Declassify(j, _, _) => vec![*j],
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
            in_ty.0.clone(),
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
                list.to_vec(),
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
