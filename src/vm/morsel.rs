#![forbid(unsafe_code)]

use std::collections::{HashMap, VecDeque};
use std::io::{self, Read};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, JoinHandle};

use crate::core::bigint::BigInt;
use crate::core::syntax::{AggKind, AggOp, ColSpec, ScalarTy, TableTy, TagSet};
use crate::formats::csv::{CsvScanOptions, scan_csv_chunks};
use crate::formats::infer::InferredTy;
use crate::oracle::value::{GroupMeta, TableRow, TableVal, Val, val_list_cmp};
use crate::runtime::ir::{ExecAggOp, ExecExpr, ExecPlan};
use crate::vm::VmTable;
use crate::vm::batch::ColumnData;
use crate::vm::key::KeyTuple;

type Job = Box<dyn FnOnce() + Send>;
type TaskResult<T> = Result<T, Box<dyn std::any::Any + Send>>;

#[derive(Debug)]
pub struct MorselPool {
    sender: Option<mpsc::SyncSender<Job>>,
    workers: Vec<JoinHandle<()>>,
    capacity: usize,
}

impl MorselPool {
    pub fn new(threads: Option<usize>) -> io::Result<Self> {
        let count = super::parallel::resolve_thread_count(threads);
        let (sender, receiver) = mpsc::sync_channel::<Job>(count);
        let receiver = Arc::new(Mutex::new(receiver));
        let mut pool = Self {
            sender: Some(sender),
            workers: Vec::new(),
            capacity: count,
        };
        for i in 0..count {
            let receiver = Arc::clone(&receiver);
            pool.workers.push(
                thread::Builder::new()
                    .name(format!("dana-morsel-{i}"))
                    .spawn(move || {
                        loop {
                            let job = receiver
                                .lock()
                                .unwrap_or_else(std::sync::PoisonError::into_inner)
                                .recv();
                            match job {
                                Ok(job) => job(),
                                Err(_) => break,
                            }
                        }
                    })?,
            );
        }
        Ok(pool)
    }

    pub fn ordered<T>(&self) -> OrderedMorsels<'_, T> {
        OrderedMorsels {
            pool: self,
            pending: VecDeque::new(),
        }
    }
}

impl Drop for MorselPool {
    fn drop(&mut self) {
        self.sender.take();
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }
}

#[derive(Debug)]
pub struct OrderedMorsels<'a, T> {
    pool: &'a MorselPool,
    pending: VecDeque<mpsc::Receiver<TaskResult<T>>>,
}

impl<T: Send + 'static> OrderedMorsels<'_, T> {
    pub fn submit(&mut self, job: impl FnOnce() -> T + Send + 'static) -> io::Result<Option<T>> {
        let completed = if self.pending.len() >= self.pool.capacity {
            self.receive()?
        } else {
            None
        };
        let (sender, receiver) = mpsc::sync_channel(1);
        self.pool
            .sender
            .as_ref()
            .ok_or_else(closed)?
            .send(Box::new(move || {
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(job));
                let _ = sender.send(result);
            }))
            .map_err(|_| closed())?;
        self.pending.push_back(receiver);
        Ok(completed)
    }

    pub fn receive(&mut self) -> io::Result<Option<T>> {
        let Some(receiver) = self.pending.pop_front() else {
            return Ok(None);
        };
        match receiver.recv().map_err(|_| closed())? {
            Ok(value) => Ok(Some(value)),
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }
}

fn closed() -> io::Error {
    io::Error::other("morsel pool closed")
}

type GroupCounts = HashMap<KeyTuple, usize>;

#[derive(Clone, Debug)]
pub(crate) struct CountPlan {
    pub(crate) keys: Vec<String>,
    names: Vec<String>,
}

impl CountPlan {
    pub(crate) fn scalar() -> Self {
        Self {
            keys: Vec::new(),
            names: vec!["count".to_string()],
        }
    }

    pub(crate) fn reads_from(mut plan: &ExecPlan, source: &str) -> bool {
        while let ExecPlan::Filter { input, .. }
        | ExecPlan::Select { input, .. }
        | ExecPlan::Drop { input, .. }
        | ExecPlan::Derive { input, .. }
        | ExecPlan::Rename { input, .. } = plan
        {
            plan = input;
        }
        matches!(plan, ExecPlan::SourceExpr(expr) if matches!(expr.as_ref(), ExecExpr::Var(name) if name == source))
    }

    pub(crate) fn from_plan<'a>(plan: &'a ExecPlan, source: &str) -> Option<(Self, &'a ExecPlan)> {
        let ExecPlan::Summarize {
            input,
            aggs,
            distinct_key: None,
        } = plan
        else {
            return None;
        };
        let (keys, leaf) = if let ExecPlan::GroupBy { keys, input } = input.as_ref() {
            (keys.clone(), input.as_ref())
        } else {
            (Vec::new(), input.as_ref())
        };
        if aggs.is_empty()
            || !aggs
                .iter()
                .all(|agg| agg.op == ExecAggOp::Core(AggOp::Count) && agg.arg.is_none())
        {
            return None;
        }
        if !Self::reads_from(leaf, source) {
            return None;
        }
        Some((
            Self {
                keys,
                names: aggs.iter().map(|agg| agg.name.clone()).collect(),
            },
            leaf,
        ))
    }

    fn finish(
        &self,
        schema: &TableTy,
        groups: GroupCounts,
        batch_size: usize,
    ) -> Result<VmTable, String> {
        let mut cols: Vec<_> = self
            .keys
            .iter()
            .filter_map(|key| schema.cols.iter().find(|c| &c.name == key))
            .cloned()
            .map(|mut col| {
                col.agg_kind = AggKind::GroupKey;
                col
            })
            .collect();
        cols.extend(self.names.iter().map(|name| ColSpec {
            name: name.clone(),
            ty: ScalarTy::Int,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Blending,
        }));
        let mut entries: Vec<_> = groups.into_iter().collect();
        if entries.is_empty() && self.keys.is_empty() {
            entries.push((KeyTuple::new(Vec::new()), 0));
        }
        entries.sort_unstable_by(|(a, _), (b, _)| val_list_cmp(&a.vals, &b.vals));
        let rows = entries
            .into_iter()
            .map(|(key, count)| {
                let n =
                    i64::try_from(count).map_err(|_| "Int64 arithmetic overflow".to_string())?;
                let mut cells = key.vals;
                cells.extend(self.names.iter().map(|_| Val::Int(BigInt::from(n))));
                Ok(TableRow {
                    cells,
                    group_meta: Some(GroupMeta {
                        row_count: count,
                        distinct_count: None,
                    }),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(VmTable::from_table_val(
            &TableVal { cols, rows },
            batch_size,
        ))
    }
}

fn count_groups(table: &VmTable, keys: &[String]) -> GroupCounts {
    if keys.is_empty() {
        return HashMap::from([(KeyTuple::new(Vec::new()), table.total_rows())]);
    }
    let indices: Vec<_> = keys
        .iter()
        .filter_map(|key| table.find_col_idx(key))
        .collect();
    let mut groups = HashMap::new();
    for batch in &table.batches {
        if let &[idx] = indices.as_slice()
            && let ColumnData::Text { offsets, data } = &batch.cols[idx].data
            && batch.cols[idx].validity.is_none()
        {
            let mut text_counts = HashMap::new();
            let mut add = |row: usize| {
                let bytes = &data[offsets[row]..offsets[row + 1]];
                *text_counts.entry(bytes).or_insert(0) += 1;
            };
            if let Some(selection) = &batch.selection {
                for &row in selection {
                    add(usize::from(row));
                }
            } else {
                for row in 0..batch.len {
                    add(row);
                }
            }
            for (bytes, count) in text_counts {
                let text = String::from_utf8_lossy(bytes).into_owned();
                *groups
                    .entry(KeyTuple::new(vec![Val::Text(text)]))
                    .or_insert(0) += count;
            }
        } else {
            for row in batch.active_indices() {
                let vals = indices
                    .iter()
                    .map(|&i| batch.cols[i].get_val(usize::from(row)))
                    .collect();
                *groups.entry(KeyTuple::new(vals)).or_insert(0) += 1;
            }
        }
    }
    groups
}

#[derive(Debug)]
pub(crate) struct CountScan<'a> {
    pub(crate) input: crate::formats::InputSchema<'a>,
    pub(crate) projection: &'a [String],
    pub(crate) options: CsvScanOptions,
    pub(crate) pool: &'a MorselPool,
    pub(crate) inferred: Option<Vec<(InferredTy, bool)>>,
    pub(crate) memory_limit: Option<usize>,
    pub(crate) output_schema: &'a TableTy,
}

#[derive(Debug)]
pub(crate) struct CountOutput {
    pub(crate) table: VmTable,
    pub(crate) inferred: Option<Vec<(InferredTy, bool)>>,
    pub(crate) stage_rows: Vec<usize>,
}

pub(crate) fn scan_plain_counts(
    path: &std::path::Path,
    scan: &CountScan<'_>,
    plan: &CountPlan,
) -> Result<Option<CountOutput>, String> {
    if crate::formats::compress::strip_compression_ext(&path.to_string_lossy())
        != path.to_string_lossy()
    {
        return Ok(None);
    }
    let mut groups =
        crate::vm::spill::PartitionedCounts::new(scan.output_schema, &plan.keys, scan.memory_limit);
    let mut total = 0;
    let used = crate::formats::csv::scan_plain_file(
        path,
        scan.options.delimiter,
        scan.pool,
        |header| crate::formats::csv::plain_count_worker(scan, &plan.keys, header),
        |(rows, counts)| {
            total += rows;
            for (key, count) in counts {
                groups
                    .insert(KeyTuple::new(vec![Val::Text(key)]), count)
                    .map_err(|e| e.to_string())?;
            }
            Ok(())
        },
    )?;
    if !used {
        return Ok(None);
    }
    if plan.keys.is_empty() {
        groups
            .insert(KeyTuple::new(Vec::new()), total)
            .map_err(|e| e.to_string())?;
    }
    let table = plan.finish(
        scan.output_schema,
        groups.finish().map_err(|e| e.to_string())?,
        scan.options.batch_size,
    )?;
    Ok(Some(CountOutput {
        table,
        inferred: scan.inferred.clone(),
        stage_rows: vec![total],
    }))
}

pub(crate) fn scan_counts<R: Read>(
    reader: R,
    scan: CountScan<'_>,
    plan: &CountPlan,
    apply: impl Fn(VmTable, &mut Vec<usize>) -> Result<VmTable, String> + Send + Sync + 'static,
) -> Result<CountOutput, String> {
    let keys = plan.keys.clone();
    let mut inferred = scan.inferred.clone();
    let mut groups =
        crate::vm::spill::PartitionedCounts::new(scan.output_schema, &plan.keys, scan.memory_limit);
    let mut stage_rows = Vec::new();
    scan_csv_chunks(
        reader,
        scan.input,
        scan.projection,
        scan.options,
        scan.pool,
        scan.inferred,
        move |table, _, types| {
            let mut rows = vec![table.total_rows()];
            let result = apply(table, &mut rows).map(|table| count_groups(&table, &keys));
            (result, types, rows)
        },
        |(part, types, rows)| {
            stage_rows.resize(stage_rows.len().max(rows.len()), 0);
            for (total, n) in stage_rows.iter_mut().zip(rows) {
                *total += n;
            }
            if let (Some(global), Some(types)) = (inferred.as_mut(), types) {
                for ((ty, nullable), (worker_ty, worker_nullable)) in global.iter_mut().zip(types) {
                    *ty = ty.join(worker_ty);
                    *nullable |= worker_nullable;
                }
            }
            for (key, count) in part? {
                groups
                    .insert(key, count)
                    .map_err(|e| format!("aggregate spill: {e}"))?;
            }
            Ok(())
        },
    )?;
    let table = plan.finish(
        scan.output_schema,
        groups
            .finish()
            .map_err(|e| format!("aggregate spill: {e}"))?,
        scan.options.batch_size,
    )?;
    Ok(CountOutput {
        table,
        inferred,
        stage_rows,
    })
}
