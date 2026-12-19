#![forbid(unsafe_code)]
use super::{
    Diagnostic, Span,
    privacy::{CheckedProgram, plan_diagnostic},
};
use crate::ir::{
    Adapter, Context, Destination, Grant, Label, Wire,
    check::{CheckErr, NodeId},
    hex,
};
use std::collections::BTreeSet;

fn visible_excess_tags(ctx: &Context, required: &[String], allowed: &[String]) -> Vec<String> {
    let mut visible: BTreeSet<&str> = BTreeSet::new();
    for g in &ctx.grants {
        if let Grant::AllowRead(_, tags)
        | Grant::AllowWrite(_, tags)
        | Grant::AllowExport(_, tags) = g
        {
            for t in tags {
                visible.insert(t.as_str());
            }
        }
    }
    for t in allowed {
        visible.insert(t.as_str());
    }
    required
        .iter()
        .filter(|t| !allowed.contains(t) && visible.contains(t.as_str()))
        .cloned()
        .collect()
}

pub(super) fn format_sink_allows_diag(
    ctx: &Context,
    sink: &crate::ir::Sink,
    outcome: &Label,
    span: Option<Span>,
    digest_hex: Option<String>,
) -> Diagnostic {
    let sink_all = sink.ty.1.all();
    let total = sink_all.join(outcome);
    let excess = visible_excess_tags(ctx, &total.tags, &sink.ty.2);
    let msg = if excess.is_empty() {
        format!("sink '{}' output tags exceed its allows list", sink.name)
    } else {
        format!(
            "sink '{}' output tags exceed its allows list (missing: [{}])",
            sink.name,
            excess.join(", ")
        )
    };
    let outcome_only: Vec<&str> = excess
        .iter()
        .filter(|t| !sink_all.tags.contains(t))
        .map(String::as_str)
        .collect();
    let mut diag = Diagnostic::new("E0201", span, msg);
    let hint = match (!outcome_only.is_empty(), digest_hex) {
        (true, Some(d)) => Some(format!(
            "tags [{}] come from job-wide outcome (another source/pipeline in this job); current plan digest is {d}",
            outcome_only.join(", ")
        )),
        (true, None) => Some(format!(
            "tags [{}] come from job-wide outcome (another source/pipeline in this job)",
            outcome_only.join(", ")
        )),
        (false, Some(d)) => Some(format!("current plan digest is {d}")),
        (false, None) => None,
    };
    if let Some(h) = hint {
        diag = diag.with_hint(h);
    }
    diag
}

fn core_reject_diag(err: &CheckErr, span: Option<Span>) -> Diagnostic {
    Diagnostic::new(
        "E0203",
        span,
        format!(
            "Core IR verification rejected program ({})",
            err.clone().code().render()
        ),
    )
}

fn sink_check_diagnostic(checked: &CheckedProgram, i: usize, err: CheckErr) -> Diagnostic {
    let sink = &checked.program.sinks[i];
    let meta = &checked.meta;
    let span = meta
        .sink_dest_spans
        .get(i)
        .or_else(|| meta.sink_spans.get(i))
        .copied();
    match (err.clone(), &sink.ty.0) {
        (CheckErr::FormulaFormat, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("sanitize_formulas: true is only valid on delimited CSV/TSV files, got '{path}'"),
        ),
        (CheckErr::UntrustedText, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("unsanitized delimited sink '{path}' cannot write untrusted Text values"),
        )
        .with_hint("set sanitize_formulas: true on the sink or discharge scalar tokens with validate_token(...)"),
        (CheckErr::UntrustedControl, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("unsanitized delimited sink '{path}' depends on untrusted control flow or unvalidated failures"),
        )
        .with_hint("add sanitize_formulas: true on the delimited file sink"),
        (CheckErr::PrivateRequired, Destination::File(path, ..)) => Diagnostic::new(
            "E0201",
            span,
            format!("protected file sink '{path}' requires private: true"),
        ),
        (CheckErr::SinkAllows, _) => {
            let residual = crate::ir::integrity::sink_residual_outcome(
                &checked.program,
                Some(&checked.context),
                sink.plan,
            );
            format_sink_allows_diag(
                &checked.context,
                sink,
                &residual,
                span,
                Some(hex(&checked.digest)),
            )
        }
        (CheckErr::WriteDenied, _) => Diagnostic::new(
            "E0203",
            span,
            format!("missing or insufficient allow write grant for sink '{}'", sink.name),
        ),
        (CheckErr::ExportDenied, _) => {
            if !checked.context.export_enabled {
                Diagnostic::new(
                    "E0203",
                    span,
                    "export denied: regulated job requires --allow-export",
                )
            } else {
                Diagnostic::new(
                    "E0203",
                    span,
                    format!("missing allow export grant for sink '{}'", sink.name),
                )
            }
        }
        (CheckErr::UpsertGrain, Destination::DbUpsert(conn, table, keys)) => {
            let key_str = keys
                .iter()
                .map(|k| format!(".{k}"))
                .collect::<Vec<_>>()
                .join(", ");
            Diagnostic::new(
                "E0204",
                meta.sink_spans.get(i).copied(),
                format!("db_upsert into {conn}.\"{table}\" requires input grain covering key({key_str})"),
            )
            .with_hint(format!(
                "ensure upstream keys survive or apply dedupe_by({key_str}) before db_upsert"
            ))
        }
        _ => core_reject_diag(&err, span),
    }
}

pub(super) fn check_diagnostic(
    checked: &CheckedProgram,
    node: NodeId,
    err: CheckErr,
) -> Diagnostic {
    let p = &checked.program;
    let meta = &checked.meta;
    match node {
        NodeId::Program => core_reject_diag(&err, None),
        NodeId::Source(i) => {
            let span = meta.source_spans.get(i).copied();
            let source = &p.sources[i];
            match err {
                CheckErr::ReadDenied => {
                    let target = match &source.ty.0 {
                        Adapter::File(path, _) => format!("file \"{path}\""),
                        Adapter::Db(conn, table) => format!("db {conn} \"{table}\""),
                    };
                    Diagnostic::new(
                        "E0203",
                        span,
                        format!("missing or insufficient allow read grant for {target}"),
                    )
                }
                CheckErr::UndeclaredSourceTag(ref tag) => Diagnostic::new(
                    "E0203",
                    span,
                    format!(
                        "source '{}' carries schema.lock tag '{tag}' not declared in program",
                        source.name
                    ),
                )
                .with_hint(format!("declare 'tag {tag}' at top level")),
                _ => core_reject_diag(&err, span),
            }
        }
        NodeId::Plan(i) => {
            let consumers: BTreeSet<String> = p
                .sinks
                .iter()
                .filter(|s| crate::ir::fixtures::plan_ancestors(p, s.plan).contains(&i))
                .map(|s| s.name.clone())
                .collect();
            plan_diagnostic(
                &p.plans[i].1,
                i,
                &consumers,
                meta.plan_spans.get(i).copied(),
                &checked.context,
                &hex(&checked.digest),
                &err,
            )
        }
        NodeId::Test(i) => Diagnostic::new(
            "E0301",
            meta.test_spans.get(i).copied(),
            "invalid offline fixture bindings or assertions",
        ),
        NodeId::Sink(i) => sink_check_diagnostic(checked, i, err),
    }
}
