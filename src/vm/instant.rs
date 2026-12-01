use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

use crate::base::{Diagnostic, FileId, Severity, SourceMap, Span, render_diagnostic};
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::{BUILT_IN_TAGS, Policy, TableTy};
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::glob::LoadedSource;
use crate::lower::{LoweredProgram, lower_program};
use crate::oracle::value::{TableVal, Val};
use crate::repl::render_table_ty_as_schema;
use crate::runtime::{EvalProgramResult, RunConfig};
use crate::syntax::parse_module;
use crate::vm::{VmConfig, VmTable, eval_exec_entry_vm};

pub(crate) const INSTANT_ENTRY: &str = "__query_entry";

pub(crate) struct InstantSource<'a> {
    pub(crate) name: &'a str,
    pub(crate) schema_name: &'a str,
    pub(crate) ty: TableTy,
    pub(crate) table: &'a TableVal,
}

impl<'a> InstantSource<'a> {
    pub(crate) fn rows(loaded: &'a LoadedSource) -> Self {
        Self {
            name: "rows",
            schema_name: &loaded.schema_name,
            ty: TableTy {
                cols: loaded.table.cols.clone(),
                ..TableTy::default()
            },
            table: &loaded.table,
        }
    }
}

fn build_module(sources: &[InstantSource<'_>], pipeline: &str) -> (String, Range<usize>) {
    let mut text = String::from("module DanaQuery\nuse Stats\n\n");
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
    for src in sources {
        text.push_str(&render_table_ty_as_schema(src.schema_name, &src.ty));
        text.push('\n');
    }
    let params: Vec<String> = sources
        .iter()
        .map(|s| format!("{}: Table({})", s.name, s.schema_name))
        .collect();

    let trimmed = pipeline.trim();
    let subject = if trimmed.is_empty() {
        "rows"
    } else if trimmed.starts_with("|>") {
        "rows "
    } else if trimmed.starts_with("rows") || trimmed.starts_with("(rows") {
        ""
    } else {
        "rows |> "
    };
    let _ = write!(
        text,
        "fn {INSTANT_ENTRY}({})\n  {subject}",
        params.join(", ")
    );
    let start = text.len();
    text.push_str(trimmed);
    let end = text.len();
    text.push_str("\nend\n");
    (text, start..end)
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

fn lower_module(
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

pub(crate) fn eval_instant(
    lowered: &LoweredProgram,
    sources: &[InstantSource<'_>],
    run_cfg: &RunConfig,
) -> EvalProgramResult {
    let vm_cfg = VmConfig::default();
    let prebound: Vec<(String, Val)> = sources
        .iter()
        .map(|s| {
            let columns = VmTable::from_table_val(s.table, vm_cfg.batch_size);
            (s.name.to_string(), Val::Columnar(Arc::new(columns)))
        })
        .collect();
    eval_exec_entry_vm(&lowered.exec, INSTANT_ENTRY, &prebound, run_cfg, &vm_cfg)
}
