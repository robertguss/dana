use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

use crate::base::{Diagnostic, FileId, Severity, SourceMap, Span, render_diagnostic};
use crate::check::resolve::STDLIB_MODULES;
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::{BUILT_IN_TAGS, Policy, TableTy};
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::glob::{InstantLoadOpts, LoadedSource, load_instant_source_with_lock};
use crate::lower::{LoweredProgram, lower_program};
use crate::oracle::value::Val;
use crate::repl::render_table_ty_as_schema;
use crate::runtime::{EvalProgramResult, ExecExpr, ExecPlan, RunConfig};
use crate::syntax::{TokenKind, lex, parse_module};
use crate::vm::trace::split_pipeline_stages;
use crate::vm::{VmConfig, VmTable, eval_exec_entry_vm};

pub(crate) const INSTANT_ENTRY: &str = "__query_entry";

pub(crate) const ROWS: &str = "rows";

const TABLE_METHODS: [&str; 6] = ["count", "empty?", "profile", "sum", "mean", "stddev"];

pub(crate) struct InstantSource<'a> {
    pub(crate) name: &'a str,
    pub(crate) schema_name: &'a str,
    pub(crate) ty: TableTy,
    pub(crate) table: Arc<VmTable>,
}

impl<'a> InstantSource<'a> {
    pub(crate) fn rows(loaded: &'a LoadedSource) -> Self {
        Self::named(ROWS, loaded)
    }

    pub(crate) fn named(name: &'a str, loaded: &'a LoadedSource) -> Self {
        Self {
            name,
            schema_name: &loaded.schema_name,
            ty: TableTy {
                cols: loaded.table.cols.clone(),
                ..TableTy::default()
            },
            table: Arc::clone(&loaded.table),
        }
    }
}

fn build_module(sources: &[InstantSource<'_>], pipeline: &str) -> (String, Range<usize>) {
    let mut text = String::from("module DanaQuery\n");
    text.push_str(&instant_stdlib_uses(pipeline));
    text.push('\n');
    let mut custom_tags = Vec::new();
    for src in sources {
        let col_tags = src.ty.cols.iter().flat_map(|c| c.tags.elems());
        for t in src.ty.row_tags.elems().iter().chain(col_tags) {
            if !BUILT_IN_TAGS.contains(&t.as_str()) && !custom_tags.contains(&t) {
                custom_tags.push(t);
            }
        }
    }
    for t in custom_tags {
        let _ = writeln!(text, "tag {t}");
    }
    let mut schema_names: Vec<String> = Vec::new();
    for src in sources {
        let mut name = src.schema_name.to_string();
        let mut n = 1;
        while schema_names.contains(&name) {
            n += 1;
            name = format!("{}{n}", src.schema_name);
        }
        text.push_str(&render_table_ty_as_schema(&name, &src.ty));
        text.push('\n');
        schema_names.push(name);
    }
    let params: Vec<String> = sources
        .iter()
        .zip(&schema_names)
        .map(|(s, schema)| format!("{}: Table({schema})", s.name))
        .collect();
    let _ = write!(text, "fn {INSTANT_ENTRY}({})\n  ", params.join(", "));

    let trimmed = pipeline.trim();
    let (prefix, at) = instant_expr_prefix(trimmed);
    text.push_str(&prefix);
    let start = text.len() - at;
    text.push_str(&trimmed[at..]);
    let end = text.len();
    text.push_str("\nend\n");
    (text, start..end)
}

pub(crate) fn instant_stdlib_uses(pipeline: &str) -> String {
    let Ok(lexed) = lex(FileId(0), pipeline) else {
        return String::new();
    };
    let mut uses = String::new();
    for module in STDLIB_MODULES {
        if lexed.tokens.windows(2).any(|pair| {
            matches!(&pair[0].kind, TokenKind::CapName(name) if name == module)
                && pair[1].kind == TokenKind::Dot
        }) {
            let _ = writeln!(uses, "use {module}");
        }
    }
    uses
}

pub(crate) fn instant_expr_prefix(trimmed: &str) -> (String, usize) {
    if let Some(at) = trailing_method(trimmed) {
        let before = trimmed[..at].trim_end();
        let head = before.strip_suffix("|>").unwrap_or(before).trim_end();
        let gap = trimmed[head.len()..at].replacen("|>", "", 1);
        (format!("({}{head}{gap}).", subject(head)), at)
    } else {
        (subject(trimmed).to_string(), 0)
    }
}

fn subject(pipeline: &str) -> &'static str {
    if pipeline.is_empty() {
        "rows"
    } else if pipeline.starts_with("|>") {
        "rows "
    } else if pipeline.starts_with("rows") || pipeline.starts_with("(rows") {
        ""
    } else {
        "rows |> "
    }
}

fn trailing_method(pipeline: &str) -> Option<usize> {
    let last = split_pipeline_stages(pipeline).pop()?;
    let name = pipeline[last.start..last.end].split('(').next()?.trim_end();
    TABLE_METHODS.contains(&name).then_some(last.start)
}

struct PipelineSpans {
    wrapper: FileId,
    generated: Range<usize>,
    user: FileId,
    user_start: usize,
}

impl PipelineSpans {
    fn relocate_span(&self, span: Span) -> Option<Span> {
        if span.file != self.wrapper {
            return Some(span);
        }
        let (span_start, span_end) = (span.start as usize, span.end as usize);
        let start = span_start.max(self.generated.start);
        let end = span_end.min(self.generated.end);
        if start > end || (start == end && span_start != span_end) {
            return None;
        }
        let in_user = |at: usize| {
            u32::try_from(at - self.generated.start + self.user_start).unwrap_or(u32::MAX)
        };
        Some(Span::new(self.user, in_user(start), in_user(end)))
    }

    fn relocate(&self, diag: &Diagnostic) -> Diagnostic {
        let mut out = match diag.severity() {
            Severity::Error => Diagnostic::error(diag.code(), diag.message()),
            Severity::Warning => Diagnostic::warning(diag.code(), diag.message()),
        };
        if let Some(label) = diag.primary()
            && let Some(span) = self.relocate_span(label.span)
        {
            out = out.with_primary(span, label.message.clone());
        }
        for label in diag.secondary() {
            if let Some(span) = self.relocate_span(label.span) {
                out = out.with_secondary(span, label.message.clone());
            }
        }
        for note in diag.notes() {
            out = out.with_note(note.clone());
        }
        for hint in diag.hints() {
            out = out.with_hint(hint.clone());
        }
        out
    }
}

pub(crate) fn lower_module(
    wrapper: FileId,
    module_src: &str,
    base_dir: &Path,
    policy: Option<&Policy>,
    schema_lock: Option<&SchemaLockFile>,
    sm: &mut SourceMap,
) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let parsed = parse_module(wrapper, module_src).map_err(|d| vec![d])?;
    let resolved = resolve_module_in_dir(wrapper, parsed, Some(base_dir), policy.cloned(), sm)?;
    let checked = check_resolved_with_lock(&resolved, sm, schema_lock)?;
    lower_program(checked).map_err(|d| vec![d])
}

pub(crate) fn compile_instant(
    sources: &[InstantSource<'_>],
    text: &str,
    stage: Range<usize>,
    base_dir: &Path,
    policy: Option<&Policy>,
    schema_lock: Option<&SchemaLockFile>,
) -> Result<LoweredProgram, String> {
    let pipeline = &text[stage.start..stage.end];
    let (module_src, generated) = build_module(sources, pipeline);
    let mut sm = SourceMap::new();
    let spans = PipelineSpans {
        wrapper: sm.add_file("<instant>", module_src.as_str()),
        generated,
        user: sm.add_file("<pipeline>", text),
        user_start: stage.start + pipeline.len() - pipeline.trim_start().len(),
    };
    lower_module(
        spans.wrapper,
        &module_src,
        base_dir,
        policy,
        schema_lock,
        &mut sm,
    )
    .map_err(|diags| {
        diags
            .iter()
            .map(|d| render_diagnostic(&spans.relocate(d), &sm))
            .collect::<Vec<_>>()
            .join("\n")
    })
}

fn limit_row_cap(lowered: &LoweredProgram) -> Option<usize> {
    let ExecExpr::Rel(root) = &lowered.exec.find_fun(INSTANT_ENTRY)?.body else {
        return None;
    };
    let ExecPlan::Limit { input, n } = root.as_ref() else {
        return None;
    };
    let mut plan = input.as_ref();
    loop {
        match plan {
            ExecPlan::Select { input, .. }
            | ExecPlan::Drop { input, .. }
            | ExecPlan::Rename { input, .. } => plan = input,
            ExecPlan::SourceExpr(source) if matches!(source.as_ref(), ExecExpr::Var(name) if name == ROWS) =>
            {
                return n.to_usize();
            }
            _ => return None,
        }
    }
}

pub(crate) fn load_rows_for(
    pipeline: &str,
    spec: &str,
    opts: &InstantLoadOpts,
    base_dir: &Path,
    policy: Option<&Policy>,
    schema_lock: Option<&SchemaLockFile>,
) -> Result<LoadedSource, String> {
    load_instant_source_with_lock(
        spec,
        base_dir,
        opts,
        &|sample| {
            let rows = InstantSource {
                name: ROWS,
                schema_name: &sample.name,
                ty: sample.to_tagged_table_ty(),
                table: Arc::new(VmTable::empty()),
            };
            let stage = 0..pipeline.len();
            compile_instant(&[rows], pipeline, stage, base_dir, policy, schema_lock)
                .ok()
                .as_ref()
                .and_then(limit_row_cap)
        },
        schema_lock,
    )
}

pub(crate) fn eval_instant(
    lowered: &LoweredProgram,
    sources: &[InstantSource<'_>],
    run_cfg: &RunConfig,
) -> EvalProgramResult {
    eval_instant_with_threads(lowered, sources, run_cfg, None)
}

pub(crate) fn eval_instant_with_threads(
    lowered: &LoweredProgram,
    sources: &[InstantSource<'_>],
    run_cfg: &RunConfig,
    max_threads: Option<usize>,
) -> EvalProgramResult {
    let prebound: Vec<(String, Val)> = sources
        .iter()
        .map(|s| (s.name.to_string(), Val::Columnar(Arc::clone(&s.table))))
        .collect();
    eval_exec_entry_vm(
        &lowered.exec,
        INSTANT_ENTRY,
        &prebound,
        run_cfg,
        &VmConfig {
            max_threads,
            ..VmConfig::default()
        },
    )
}

pub(crate) struct StreamedQuery {
    pub(crate) value: Val,
    pub(crate) ty: crate::core::syntax::LTy,
    pub(crate) source: TableTy,
    pub(crate) stage_rows: Vec<usize>,
}

pub(crate) fn stream_csv_counts(
    spec: &str,
    pipeline: &str,
    opts: &InstantLoadOpts,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Option<Result<StreamedQuery, String>> {
    use crate::formats::compress::open_auto_decoded_file;
    use crate::formats::csv::CsvScanOptions;
    use crate::formats::glob::instant_csv_file;
    use crate::formats::infer::{
        INSTANT_SAMPLE_ROWS, TAG_SCAN_VALUES, default_schema_name_from_path, infer_csv_sample,
    };
    use crate::vm::morsel::{
        CountOutput, CountPlan, CountScan, MorselPool, scan_counts, scan_plain_counts,
    };

    let (path, delimiter) = instant_csv_file(spec, base_dir, opts)?;
    let open = || open_auto_decoded_file(&path).map_err(|e| format!("{}: {e}", path.display()));
    let mut inferred = infer_csv_sample(
        open().ok()?,
        &default_schema_name_from_path(&path),
        delimiter,
        INSTANT_SAMPLE_ROWS,
        TAG_SCAN_VALUES,
    )
    .ok()??;
    let mut pool = None;
    for _ in 0..2 {
        let schema = inferred.to_tagged_table_ty();
        let source = InstantSource {
            name: ROWS,
            schema_name: &inferred.name,
            ty: schema.clone(),
            table: Arc::new(VmTable::empty()),
        };
        let lowered = compile_instant(
            &[source],
            pipeline,
            0..pipeline.len(),
            base_dir,
            policy,
            None,
        )
        .ok()?;
        let fun = lowered.exec.find_fun(INSTANT_ENTRY)?;
        let raw_source;
        let (count, leaf, scalar) = match &fun.body {
            ExecExpr::Rel(plan) => {
                let (count, leaf) = CountPlan::from_plan(plan, ROWS)?;
                (count, leaf, false)
            }
            ExecExpr::Prim {
                op: crate::runtime::ir::ExecPrimOp::Core(crate::core::syntax::PrimOp::TableCount),
                args,
            } => {
                let [source] = args.as_slice() else {
                    return None;
                };
                let leaf = match source {
                    ExecExpr::Rel(plan) => plan.as_ref(),
                    ExecExpr::Var(name) if name == ROWS => {
                        raw_source = ExecPlan::SourceExpr(Box::new(ExecExpr::Var(name.clone())));
                        &raw_source
                    }
                    _ => return None,
                };
                if !CountPlan::reads_from(leaf, ROWS) {
                    return None;
                }
                (CountPlan::scalar(), leaf, true)
            }
            _ => return None,
        };
        let steps = Arc::new(super::exec::MorselPipeline::compile(
            leaf,
            &count.keys,
            &schema,
            &lowered.exec,
        )?);
        let pool = match &mut pool {
            Some(pool) => pool,
            slot => match MorselPool::new(opts.max_threads) {
                Ok(pool) => slot.insert(pool),
                Err(e) => return Some(Err(e.to_string())),
            },
        };
        let types: Vec<_> = inferred.cols.iter().map(|c| (c.ty, c.nullable)).collect();
        let scan = CountScan {
            input: (&schema).into(),
            projection: &steps.projection,
            options: CsvScanOptions {
                delimiter,
                batch_size: super::BATCH_SIZE,
                read: Default::default(),
                collect_bad: false,
            },
            pool,
            inferred: Some(types.clone()),
            memory_limit: opts.memory_limit,
            output_schema: &steps.schema,
        };
        let worker = Arc::clone(&steps);
        let scan_result = (|| {
            if matches!(leaf, ExecPlan::SourceExpr(_))
                && let Some(out) = scan_plain_counts(&path, &scan, &count)?
            {
                return Ok(out);
            }
            let reader = open()?;
            scan_counts(reader, scan, &count, move |table, rows| {
                worker.apply(table, rows).map_err(|e| format!("{e:?}"))
            })
        })();
        match scan_result {
            Ok(CountOutput {
                table,
                inferred: Some(new_types),
                stage_rows,
            }) if new_types == types => {
                return Some(Ok(StreamedQuery {
                    value: if scalar {
                        table.first_row_cells()?.into_iter().next()?
                    } else {
                        Val::Columnar(Arc::new(table))
                    },
                    ty: fun.ret.clone(),
                    source: schema,
                    stage_rows,
                }));
            }
            Ok(CountOutput {
                inferred: Some(new_types),
                ..
            }) => {
                for (col, (ty, nullable)) in inferred.cols.iter_mut().zip(new_types) {
                    col.ty = ty;
                    col.nullable = nullable;
                }
            }
            Err(e) if opts.memory_limit.is_some() => return Some(Err(e)),
            _ => return None,
        }
    }
    None
}

pub(crate) fn stream_csv_sort(
    spec: &str,
    pipeline: &str,
    opts: &InstantLoadOpts,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Option<Result<StreamedQuery, String>> {
    use crate::core::syntax::Ty;
    use crate::formats::compress::open_auto_decoded_file;
    use crate::formats::csv::{CsvScanOptions, scan_csv_chunks};
    use crate::formats::glob::instant_csv_file;
    use crate::formats::infer::{
        INSTANT_SAMPLE_ROWS, TAG_SCAN_VALUES, default_schema_name_from_path, infer_csv_sample,
    };
    use crate::vm::morsel::{CountPlan, MorselPool};
    use crate::vm::ops::{OpExecConfig, VmMode};
    use crate::vm::spill::ExternalSorter;

    let budget = opts.memory_limit?;
    let (path, delimiter) = instant_csv_file(spec, base_dir, opts)?;
    let open = || open_auto_decoded_file(&path).map_err(|e| format!("{}: {e}", path.display()));
    let mut inferred = infer_csv_sample(
        open().ok()?,
        &default_schema_name_from_path(&path),
        delimiter,
        INSTANT_SAMPLE_ROWS,
        TAG_SCAN_VALUES,
    )
    .ok()??;
    let mut pool = None;
    for _ in 0..2 {
        let schema = inferred.to_tagged_table_ty();
        let source = InstantSource {
            name: ROWS,
            schema_name: &inferred.name,
            ty: schema.clone(),
            table: Arc::new(VmTable::empty()),
        };
        let lowered = compile_instant(
            &[source],
            pipeline,
            0..pipeline.len(),
            base_dir,
            policy,
            None,
        )
        .ok()?;
        let fun = lowered.exec.find_fun(INSTANT_ENTRY)?;
        let (ExecExpr::Rel(plan), Ty::Table(output)) = (&fun.body, &fun.ret.ty) else {
            return None;
        };
        let (sort, limit) = match plan.as_ref() {
            ExecPlan::Limit { input, n } => (input.as_ref(), n.to_usize()),
            other => (other, None),
        };
        let ExecPlan::Sort { input, keys } = sort else {
            return None;
        };
        if !CountPlan::reads_from(input, ROWS) {
            return None;
        }
        let used: Vec<_> = output.cols.iter().map(|col| col.name.clone()).collect();
        let steps = Arc::new(super::exec::MorselPipeline::compile(
            input,
            &used,
            &schema,
            &lowered.exec,
        )?);
        let pool = match &mut pool {
            Some(pool) => pool,
            slot => match MorselPool::new(opts.max_threads) {
                Ok(pool) => slot.insert(pool),
                Err(e) => return Some(Err(e.to_string())),
            },
        };

        let cfg = OpExecConfig {
            batch_size: super::BATCH_SIZE,
            parallel_threshold_rows: usize::MAX,
            max_threads: Some(1),
            mode: VmMode::ExecSurface,
            pseudonymize_mode: VmConfig::default().pseudonymize_mode,
        };
        let mut sort = ExternalSorter::new(steps.schema.cols.clone(), keys, limit, cfg, budget);
        let types: Vec<_> = inferred
            .cols
            .iter()
            .map(|col| (col.ty, col.nullable))
            .collect();
        let mut widened = types.clone();
        let worker = Arc::clone(&steps);
        let mut op_failed = false;
        let reader = open().ok()?;
        let scanned = scan_csv_chunks(
            reader,
            (&schema).into(),
            &steps.projection,
            CsvScanOptions {
                delimiter,
                batch_size: super::BATCH_SIZE,
                read: Default::default(),
                collect_bad: false,
            },
            pool,
            Some(types.clone()),
            move |table, _, inferred| (worker.apply(table, &mut Vec::new()), inferred),
            |(result, change)| {
                if let Some(change) = change {
                    for ((ty, nullable), (worker_ty, worker_nullable)) in
                        widened.iter_mut().zip(change)
                    {
                        *ty = ty.join(worker_ty);
                        *nullable |= worker_nullable;
                    }
                }
                match result {
                    Ok(table) if widened == types && !op_failed => {
                        sort.push(table.batches)
                            .map_err(|e| format!("sort spill: {e}"))?;
                    }
                    Ok(_) => {}
                    Err(_) => op_failed = true,
                }
                Ok(())
            },
        );
        if let Err(e) = scanned {
            return Some(Err(e));
        }
        if widened == types {
            if op_failed {
                return None;
            }
            return Some(
                sort.finish()
                    .map(|table| StreamedQuery {
                        value: Val::Columnar(Arc::new(table)),
                        ty: fun.ret.clone(),
                        source: schema,
                        stage_rows: Vec::new(),
                    })
                    .map_err(|e| format!("sort spill: {e}")),
            );
        }
        for (col, (ty, nullable)) in inferred.cols.iter_mut().zip(widened) {
            col.ty = ty;
            col.nullable = nullable;
        }
    }
    None
}
