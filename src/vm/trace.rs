//! Pipeline X-Ray execution waterfall, row-level `--why-dropped` / `--blame-null` tracing,
//! and content-hashed `Arc<VmTable>` stage caching for sub-50ms `--watch` hot-reload.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use crate::core::syntax::{LTy, Policy, TableTy, TagSet, Ty};
use crate::formats::crypto::{sha256, to_hex_lower};
use crate::formats::glob::LoadedSource;
use crate::formats::json::{JsonValue, to_json_compact};
use crate::oracle::value::{Val, render_public_val};
use crate::repl::format_public_cell;
use crate::runtime::{EvalProgramResult, RunConfig};
use crate::vm::VmTable;
use crate::vm::batch::{BATCH_SIZE, Column};
use crate::vm::instant::{InstantSource, ROWS, compile_instant, eval_instant};

#[derive(Clone, Debug)]
pub struct StageTrace {
    pub stage: usize,
    pub operator: String,
    pub rows_in: usize,
    pub rows_out: usize,
    pub delta_rows: isize,
    pub elapsed_us: u64,
    pub cache_hit: bool,
    pub engine: String,
    pub privacy_state: String,
    pub stage_hash: String,
}

#[derive(Clone, Debug)]
pub struct DropReason {
    pub stage: usize,
    pub operator: String,
    pub matched_before: usize,
    pub matched_after: usize,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct NullBlame {
    pub stage: usize,
    pub operator: String,
    pub column: String,
    pub nulls_before: usize,
    pub nulls_after: usize,
    pub newly_null: usize,
}

#[derive(Clone, Debug)]
pub struct TraceReport {
    pub source: String,
    pub stages: Vec<StageTrace>,
    pub total_elapsed_us: u64,
    pub why_dropped: Vec<DropReason>,
    pub null_blame: Vec<NullBlame>,
    pub final_rows: usize,
    pub final_cols: usize,
}

#[derive(Clone, Debug, Default)]
pub struct TraceOpts {
    pub why_dropped: Option<(String, String)>,
    pub blame_null: Option<String>,
}

#[derive(Clone, Debug)]
struct CachedStage {
    table: Arc<VmTable>,
    lty: LTy,
    privacy_state: String,
}

/// Content-hashed stage cache preserving pure pipeline intermediate tables across `--watch` edits.
#[derive(Clone, Debug, Default)]
pub struct StageCache {
    entries: HashMap<String, CachedStage>,
}

impl StageCache {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Split a Dana pipeline string into the byte ranges of its top-level `|>` stage expressions,
/// respecting nested parentheses, brackets, braces, and string literals.
#[must_use]
pub fn split_pipeline_stages(pipeline: &str) -> Vec<Range<usize>> {
    let mut stages = Vec::new();
    let mut push_stage = |from: usize, to: usize| {
        let seg = &pipeline[from..to];
        let trimmed = seg.trim();
        if !trimmed.is_empty() && trimmed != ROWS {
            let start = from + seg.len() - seg.trim_start().len();
            stages.push(start..start + trimmed.len());
        }
    };
    let bytes = pipeline.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut paren = 0i32;
    let mut brack = 0i32;
    let mut brace = 0i32;
    let mut in_str = false;
    let mut escaped = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'[' => brack += 1,
            b']' => brack -= 1,
            b'{' => brace += 1,
            b'}' => brace -= 1,
            b'|' if paren == 0 && brack == 0 && brace == 0 && bytes.get(i + 1) == Some(&b'>') => {
                push_stage(start, i);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    push_stage(start, pipeline.len());
    stages
}

/// Execute and trace a Dana pipeline stage-by-stage over `loaded`, reusing cached `Arc<VmTable>`
/// prefix stages from `cache` for sub-50ms incremental hot-reload.
///
/// # Errors
/// Returns an error string on parse, type, privacy, or runtime failure in any stage.
pub fn trace_pipeline_with_cache(
    loaded: &LoadedSource,
    pipeline: &str,
    base_dir: &Path,
    policy: Option<&Policy>,
    cache: &mut StageCache,
    opts: &TraceOpts,
) -> Result<TraceReport, String> {
    let total_start = Instant::now();
    let stage_ranges = split_pipeline_stages(pipeline);
    let source_fp = fingerprint_source(loaded);

    let init_tt = TableTy {
        cols: loaded.table.cols.clone(),
        ..TableTy::default()
    };
    let init_privacy = describe_table_privacy(&init_tt);
    let mut cur_table = Arc::clone(&loaded.table);
    let mut cur_rows = cur_table.total_rows();
    let mut cur_lty = LTy::public(Ty::Table(init_tt));
    let mut cur_hash = source_fp;

    let mut stages = vec![StageTrace {
        stage: 0,
        operator: format!("Source({})", loaded.spec),
        rows_in: cur_rows,
        rows_out: cur_rows,
        delta_rows: 0,
        elapsed_us: 0,
        cache_hit: cache.entries.contains_key(&cur_hash),
        engine: if cache.entries.contains_key(&cur_hash) {
            "CACHE".to_string()
        } else {
            "LOAD".to_string()
        },
        privacy_state: init_privacy.clone(),
        stage_hash: cur_hash.clone(),
    }];
    cache
        .entries
        .entry(cur_hash.clone())
        .or_insert_with(|| CachedStage {
            table: Arc::clone(&cur_table),
            lty: cur_lty.clone(),
            privacy_state: init_privacy,
        });

    let mut why_dropped = Vec::new();
    let mut null_blame = Vec::new();
    let mut group_run: Option<(Arc<VmTable>, LTy, usize)> = None;

    for (idx, stage) in stage_ranges.iter().enumerate() {
        let stage_num = idx + 1;
        let expr_src = &pipeline[stage.start..stage.end];
        let (input, input_lty, from) = group_run
            .take()
            .unwrap_or_else(|| (Arc::clone(&cur_table), cur_lty.clone(), stage.start));
        let prev_table = Arc::clone(&cur_table);
        let prev_rows = cur_rows;
        let next_hash = to_hex_lower(&sha256(
            format!("{cur_hash}|{}", expr_src.trim()).as_bytes(),
        ));

        let stage_start = Instant::now();
        let (next_table, next_lty, privacy_state, cache_hit) =
            if let Some(hit) = cache.entries.get(&next_hash) {
                (
                    Arc::clone(&hit.table),
                    hit.lty.clone(),
                    hit.privacy_state.clone(),
                    true,
                )
            } else {
                let (val, lty) = eval_single_stage(
                    &input,
                    &input_lty,
                    pipeline,
                    &(from..stage.end),
                    stage_num,
                    base_dir,
                    policy,
                )?;
                let table = val.into_vm_table(BATCH_SIZE).ok_or_else(|| {
                    format!(
                        "stage {stage_num}: `{expr_src}` returns a value, not a table, so it has \
                         no rows to trace; run the pipeline with `dana q` to get the value"
                    )
                })?;
                let priv_state = match &lty.ty {
                    Ty::Table(tt) => describe_table_privacy(tt),
                    _ => {
                        if lty.tags.is_empty() {
                            "public".to_string()
                        } else {
                            format!("tags:[{}]", lty.tags.elems().join(","))
                        }
                    }
                };
                let table = Arc::new(table);
                cache.entries.insert(
                    next_hash.clone(),
                    CachedStage {
                        table: Arc::clone(&table),
                        lty: lty.clone(),
                        privacy_state: priv_state.clone(),
                    },
                );
                (table, lty, priv_state, false)
            };
        let elapsed_us = u64::try_from(stage_start.elapsed().as_micros()).unwrap_or(u64::MAX);
        let rows_out = next_table.total_rows();

        if let Some((ref target_col, ref target_val)) = opts.why_dropped {
            let before = count_matching_rows(&prev_table, target_col, target_val);
            let after = count_matching_rows(&next_table, target_col, target_val);
            if before > after {
                let col_sensitive = prev_table
                    .cols
                    .iter()
                    .find(|c| c.name == *target_col)
                    .is_some_and(|c| !c.tags.is_empty());
                let safe_target = if col_sensitive {
                    format!("{target_col}=[REDACTED]")
                } else {
                    format!("{target_col}={target_val}")
                };
                why_dropped.push(DropReason {
                    stage: stage_num,
                    operator: expr_src.to_string(),
                    matched_before: before,
                    matched_after: after,
                    detail: format!(
                        "{} row(s) matching `{safe_target}` dropped by `{expr_src}` ({before} -> {after})",
                        before - after
                    ),
                });
            }
        }

        if let Some(ref blame_col) = opts.blame_null {
            let before_nulls = count_col_nulls(&prev_table, blame_col);
            let after_nulls = count_col_nulls(&next_table, blame_col);
            if let Some(an) = after_nulls {
                let bn = before_nulls.unwrap_or(0);
                if an > bn {
                    null_blame.push(NullBlame {
                        stage: stage_num,
                        operator: expr_src.to_string(),
                        column: blame_col.clone(),
                        nulls_before: bn,
                        nulls_after: an,
                        newly_null: an - bn,
                    });
                }
            }
        }

        stages.push(StageTrace {
            stage: stage_num,
            operator: expr_src.to_string(),
            rows_in: prev_rows,
            rows_out,
            delta_rows: rows_out as isize - prev_rows as isize,
            elapsed_us,
            cache_hit,
            engine: if cache_hit {
                "CACHE".to_string()
            } else {
                "VM".to_string()
            },
            privacy_state,
            stage_hash: next_hash.clone(),
        });

        if matches!(&next_lty.ty, Ty::Table(tt) if tt.grouped_by.is_some() && !tt.summarized) {
            group_run = Some((input, input_lty, from));
        }
        cur_table = next_table;
        cur_rows = rows_out;
        cur_lty = next_lty;
        cur_hash = next_hash;
    }

    let total_elapsed_us = u64::try_from(total_start.elapsed().as_micros()).unwrap_or(u64::MAX);
    Ok(TraceReport {
        source: loaded.spec.clone(),
        stages,
        total_elapsed_us,
        why_dropped,
        null_blame,
        final_rows: cur_rows,
        final_cols: cur_table.cols.len(),
    })
}

fn fingerprint_source(loaded: &LoadedSource) -> String {
    let mut acc = format!("{}|{}|", loaded.spec, loaded.table.total_rows());
    for c in &loaded.table.cols {
        let _ = write!(acc, "{}:{:?}:[{}];", c.name, c.ty, c.tags.elems().join(","));
    }
    for cells in loaded.table.collect_rows_limited(64) {
        for cell in &cells {
            acc.push_str(&render_public_val(cell));
            acc.push(',');
        }
        acc.push('\n');
    }
    to_hex_lower(&sha256(acc.as_bytes()))
}

fn eval_single_stage(
    prev: &Arc<VmTable>,
    prev_lty: &LTy,
    pipeline: &str,
    stage: &Range<usize>,
    stage_num: usize,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Result<(Val, LTy), String> {
    let ty = match &prev_lty.ty {
        Ty::Table(tt) => tt.clone(),
        _ => TableTy {
            cols: prev.cols.clone(),
            ..TableTy::default()
        },
    };
    let schema_name = format!("TraceStage_{stage_num}");
    let sources = [InstantSource {
        name: ROWS,
        schema_name: &schema_name,
        ty,
        table: Arc::clone(prev),
    }];
    let lowered = compile_instant(&sources, pipeline, stage.clone(), base_dir, policy, None)
        .map_err(|e| format!("stage {stage_num}: {e}"))?;
    let run_cfg = RunConfig {
        work_dir: Some(base_dir.to_path_buf()),
        dry_run: true,
        ..RunConfig::default()
    };
    match eval_instant(&lowered, &sources, &run_cfg) {
        EvalProgramResult::Ok { val, ret_lty, .. } => Ok((*val, *ret_lty)),
        EvalProgramResult::Stopped { bug, .. } => Err(format!(
            "stage {stage_num} stopped ({:?}): {}",
            bug.kind, bug.message
        )),
        EvalProgramResult::Failed { message, .. } => {
            Err(format!("stage {stage_num} failed: {message}"))
        }
    }
}

fn describe_table_privacy(tt: &TableTy) -> String {
    let mut parts = Vec::new();
    if !tt.row_tags.is_empty() {
        parts.push(format!("row:[{}]", tt.row_tags.elems().join(",")));
    }
    if !tt.order_tags.is_empty() {
        parts.push(format!("order:[{}]", tt.order_tags.elems().join(",")));
    }
    let mut col_tags = TagSet::empty();
    for c in &tt.cols {
        col_tags = col_tags.union(&c.tags);
    }
    if !col_tags.is_empty() {
        parts.push(format!("cols:[{}]", col_tags.elems().join(",")));
    }
    if parts.is_empty() {
        "public".to_string()
    } else {
        parts.join(" ")
    }
}

fn count_cells(
    table: &VmTable,
    col_name: &str,
    hit: impl Fn(&Column, usize) -> bool,
) -> Option<usize> {
    let ci = table.find_col_idx(col_name)?;
    let per_batch = table.batches.iter().map(|b| {
        b.cols.get(ci).map_or(0, |col| {
            b.active_indices()
                .into_iter()
                .filter(|&r| hit(col, usize::from(r)))
                .count()
        })
    });
    Some(per_batch.sum())
}

fn count_matching_rows(table: &VmTable, col_name: &str, needle: &str) -> usize {
    count_cells(table, col_name, |col, r| {
        format_public_cell(&col.get_val(r)) == needle
    })
    .unwrap_or(0)
}

fn count_col_nulls(table: &VmTable, col_name: &str) -> Option<usize> {
    count_cells(table, col_name, Column::is_null)
}

/// Render a [`TraceReport`] as an aligned terminal execution waterfall (with optional `--watch`
/// before/after row deltas against `prev`).
#[must_use]
pub fn render_trace_terminal(report: &TraceReport, prev: Option<&TraceReport>) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "dana trace | {} | {:.2} ms total ({} rows x {} cols)",
        report.source,
        (report.total_elapsed_us as f64) / 1000.0,
        report.final_rows,
        report.final_cols
    );
    out.push_str("| Stage | Operator | Rows | Δ Rows | Time (ms) | Engine | Privacy |\n");
    out.push_str("| ---: | --- | ---: | ---: | ---: | --- | --- |\n");
    for s in &report.stages {
        let prev_note = prev
            .and_then(|p| p.stages.get(s.stage))
            .filter(|ps| ps.rows_out != s.rows_out)
            .map_or_else(String::new, |ps| format!(" (was {})", ps.rows_out));
        let _ = writeln!(
            out,
            "| {} | {} | {}{} | {:+} | {:.2} | {} | {} |",
            s.stage,
            s.operator,
            s.rows_out,
            prev_note,
            s.delta_rows,
            (s.elapsed_us as f64) / 1000.0,
            s.engine,
            s.privacy_state
        );
    }
    if !report.why_dropped.is_empty() {
        out.push_str("\nWhy Dropped:\n");
        for d in &report.why_dropped {
            let _ = writeln!(out, "  stage {}: {}", d.stage, d.detail);
        }
    }
    if !report.null_blame.is_empty() {
        out.push_str("\nNull Blame:\n");
        for b in &report.null_blame {
            let _ = writeln!(
                out,
                "  stage {} `{}`: column `{}` gained {} null(s) ({} -> {})",
                b.stage, b.operator, b.column, b.newly_null, b.nulls_before, b.nulls_after
            );
        }
    }
    out
}

/// Render a [`TraceReport`] as structured JSON.
#[must_use]
pub fn render_trace_json(report: &TraceReport) -> String {
    let stages: Vec<JsonValue> = report
        .stages
        .iter()
        .map(|s| {
            JsonValue::Object(vec![
                ("stage".to_string(), JsonValue::Number(s.stage.to_string())),
                ("operator".to_string(), JsonValue::Str(s.operator.clone())),
                (
                    "rows_in".to_string(),
                    JsonValue::Number(s.rows_in.to_string()),
                ),
                (
                    "rows_out".to_string(),
                    JsonValue::Number(s.rows_out.to_string()),
                ),
                (
                    "delta_rows".to_string(),
                    JsonValue::Number(s.delta_rows.to_string()),
                ),
                (
                    "elapsed_us".to_string(),
                    JsonValue::Number(s.elapsed_us.to_string()),
                ),
                ("cache_hit".to_string(), JsonValue::Bool(s.cache_hit)),
                ("engine".to_string(), JsonValue::Str(s.engine.clone())),
                (
                    "privacy_state".to_string(),
                    JsonValue::Str(s.privacy_state.clone()),
                ),
            ])
        })
        .collect();
    let dropped: Vec<JsonValue> = report
        .why_dropped
        .iter()
        .map(|d| {
            JsonValue::Object(vec![
                ("stage".to_string(), JsonValue::Number(d.stage.to_string())),
                ("operator".to_string(), JsonValue::Str(d.operator.clone())),
                (
                    "matched_before".to_string(),
                    JsonValue::Number(d.matched_before.to_string()),
                ),
                (
                    "matched_after".to_string(),
                    JsonValue::Number(d.matched_after.to_string()),
                ),
                ("detail".to_string(), JsonValue::Str(d.detail.clone())),
            ])
        })
        .collect();
    let nulls: Vec<JsonValue> = report
        .null_blame
        .iter()
        .map(|b| {
            JsonValue::Object(vec![
                ("stage".to_string(), JsonValue::Number(b.stage.to_string())),
                ("operator".to_string(), JsonValue::Str(b.operator.clone())),
                ("column".to_string(), JsonValue::Str(b.column.clone())),
                (
                    "newly_null".to_string(),
                    JsonValue::Number(b.newly_null.to_string()),
                ),
            ])
        })
        .collect();
    let obj = JsonValue::Object(vec![
        ("source".to_string(), JsonValue::Str(report.source.clone())),
        (
            "total_elapsed_us".to_string(),
            JsonValue::Number(report.total_elapsed_us.to_string()),
        ),
        (
            "final_rows".to_string(),
            JsonValue::Number(report.final_rows.to_string()),
        ),
        (
            "final_cols".to_string(),
            JsonValue::Number(report.final_cols.to_string()),
        ),
        ("stages".to_string(), JsonValue::Array(stages)),
        ("why_dropped".to_string(), JsonValue::Array(dropped)),
        ("null_blame".to_string(), JsonValue::Array(nulls)),
    ]);
    format!("{}\n", to_json_compact(&obj))
}

pub(crate) fn trace_csv_counts(
    spec: &str,
    pipeline: &str,
    base_dir: &Path,
    policy: Option<&Policy>,
    opts: &TraceOpts,
) -> Option<Result<TraceReport, String>> {
    use crate::formats::glob::InstantLoadOpts;
    use crate::vm::instant::stream_csv_counts;

    if opts.why_dropped.is_some() || opts.blame_null.is_some() {
        return None;
    }
    let started = Instant::now();
    let load_opts = InstantLoadOpts::default();
    let result = match stream_csv_counts(spec, pipeline, &load_opts, base_dir, policy)? {
        Ok(result) => result,
        Err(e) => return Some(Err(e)),
    };
    let table = result.value.into_vm_table(BATCH_SIZE)?;
    let (path, _) = crate::formats::glob::instant_csv_file(spec, base_dir, &load_opts)?;
    let schema_name = crate::formats::infer::default_schema_name_from_path(&path);
    let ranges = split_pipeline_stages(pipeline);
    let mut rows = result.stage_rows;
    rows.resize(rows.len().max(1), 0);
    if rows.len() == ranges.len().saturating_sub(1) {
        rows.push(rows.last().copied().unwrap_or(0));
    }
    if rows.len() != ranges.len() {
        return None;
    }
    rows.push(table.total_rows());
    let mut hash = to_hex_lower(&sha256(
        format!("{spec}|{}|{:?}", rows[0], result.source).as_bytes(),
    ));
    let mut stages = vec![StageTrace {
        stage: 0,
        operator: format!("Source({spec})"),
        rows_in: rows[0],
        rows_out: rows[0],
        delta_rows: 0,
        elapsed_us: 0,
        cache_hit: false,
        engine: "LOAD".to_string(),
        privacy_state: describe_table_privacy(&result.source),
        stage_hash: hash.clone(),
    }];
    for (index, span) in ranges.iter().enumerate() {
        let source = InstantSource {
            name: ROWS,
            schema_name: &schema_name,
            ty: result.source.clone(),
            table: Arc::new(VmTable::empty()),
        };
        let lowered =
            compile_instant(&[source], pipeline, 0..span.end, base_dir, policy, None).ok()?;
        let Ty::Table(schema) = &lowered
            .exec
            .find_fun(crate::vm::instant::INSTANT_ENTRY)?
            .ret
            .ty
        else {
            return None;
        };
        let operator = pipeline[span.clone()].trim();
        hash = to_hex_lower(&sha256(format!("{hash}|{operator}").as_bytes()));
        stages.push(StageTrace {
            stage: index + 1,
            operator: operator.to_string(),
            rows_in: rows[index],
            rows_out: rows[index + 1],
            delta_rows: rows[index + 1] as isize - rows[index] as isize,
            elapsed_us: 0,
            cache_hit: false,
            engine: "VM".to_string(),
            privacy_state: describe_table_privacy(schema),
            stage_hash: hash.clone(),
        });
    }
    Some(Ok(TraceReport {
        source: spec.to_string(),
        stages,
        total_elapsed_us: u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX),
        why_dropped: Vec::new(),
        null_blame: Vec::new(),
        final_rows: table.total_rows(),
        final_cols: table.cols.len(),
    }))
}
