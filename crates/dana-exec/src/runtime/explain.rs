#![forbid(unsafe_code)]

mod json;
mod logic;

pub use logic::ExplainConstants;

use crate::plan::{PlanAnalysis, StepDecision, analyze_program};
use crate::runtime::args::parse_explain_args;
use crate::runtime::loader::load_entry_workspace_no_excerpts;
use dana_core::firewall::FirewallRules;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::Policy;
use dana_core::host::sanitize_display;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use dana_core::ir::{
    Adapter, Context, Destination, Digest, ExtraColumns, Field, Label, Op, Program, Risk, Trust,
    Wire, hex,
};
use json::build_explain_json;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{self, Write};

fn scrub_explain_meta(s: &str) -> String {
    FirewallRules::<Vec<u8>>::default().scrub_text(s, false)
}

fn release_kind_and_detail(op: &Op) -> Option<(&'static str, String)> {
    match op {
        Op::Redact(_, cols) => Some(("redact", cols.join(","))),
        Op::Pseudonymize(_, col, key, ver) => Some((
            "pseudonymize",
            format!("{col} key={} v={ver}", sanitize_display(key)),
        )),
        Op::Groups(_, k, person, mode) => Some((
            "suppression",
            format!("groups min={k} distinct_by={person} mode={mode:?}"),
        )),
        Op::Cells(_, k, person, cols) => Some((
            "suppression",
            format!(
                "cells min={k} distinct_by={person} cols=[{}]",
                cols.join(",")
            ),
        )),
        Op::Shuffle(_) => Some(("shuffle", String::new())),
        Op::Declassify(_, col, reason) => {
            let clean = scrub_explain_meta(reason);
            Some(("declassify", format!("{col} reason=\"{clean}\"")))
        }
        _ => None,
    }
}

pub fn explain_cli(rest: &[String]) -> Result<(), String> {
    let args = parse_explain_args(rest)?;
    let bundle = load_entry_workspace_no_excerpts(&args.source.file)?;
    let out = if args.json {
        let mut s = explain_bundle_json_with_constants(
            &bundle,
            &args.source.params,
            &args.source.policy,
            args.source.lock.as_ref(),
            args.constants,
        )?;
        s.push('\n');
        s
    } else {
        explain_bundle_with_constants(
            &bundle,
            &args.source.params,
            &args.source.policy,
            args.source.lock.as_ref(),
            args.constants,
        )?
    };
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn explain_source(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    explain_source_with_constants(bytes, policy, lock, ExplainConstants::Masked)
}

pub fn explain_source_with_constants(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
    constants: ExplainConstants,
) -> Result<String, String> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    explain_bundle_with_constants(&bundle, &BTreeMap::new(), policy, lock, constants)
}

pub fn explain_source_json(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    explain_source_json_with_constants(bytes, policy, lock, ExplainConstants::Masked)
}

pub fn explain_source_json_with_constants(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
    constants: ExplainConstants,
) -> Result<String, String> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    explain_bundle_json_with_constants(&bundle, &BTreeMap::new(), policy, lock, constants)
}

pub fn explain_bundle(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    explain_bundle_with_constants(bundle, params, policy, lock, ExplainConstants::Masked)
}

pub fn explain_bundle_with_constants(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
    constants: ExplainConstants,
) -> Result<String, String> {
    let unit =
        check_bundle(bundle, params, policy, lock).map_err(|d| d.render_without_excerpt())?;
    let analysis = analyze_program(&unit.program, lock);
    Ok(render_explain(
        &unit.program,
        &unit.context,
        &unit.digest,
        &analysis,
        constants,
    ))
}

pub fn explain_bundle_json(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    explain_bundle_json_with_constants(bundle, params, policy, lock, ExplainConstants::Masked)
}

pub fn explain_bundle_json_with_constants(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
    constants: ExplainConstants,
) -> Result<String, String> {
    let unit =
        check_bundle(bundle, params, policy, lock).map_err(|d| d.render_without_excerpt())?;
    let analysis = analyze_program(&unit.program, lock);
    Ok(build_explain_json(
        &unit.program,
        &unit.context,
        &unit.digest,
        &analysis,
        constants,
    )
    .to_json_string())
}

fn summarize_residual_outcome(
    program: &Program,
    context: &Context,
    outcome: &Label,
) -> (Label, &'static str) {
    let mut residual = if program.sinks.is_empty() {
        outcome.clone()
    } else {
        Label {
            tags: Vec::new(),
            trust: outcome.trust,
        }
    };
    let mut stdout_total = 0usize;
    let mut stdout_visible = 0usize;
    for sink in &program.sinks {
        let sink_res = sink_residual_outcome(program, Some(context), sink.plan);
        residual = residual.join(&sink_res);
        if matches!(sink.ty.0, Destination::Stdout) {
            stdout_total += 1;
            if sink_res.within(&Vec::new()) {
                stdout_visible += 1;
            }
        }
    }
    let visibility = if stdout_total > 0 {
        if stdout_visible == stdout_total {
            "visible"
        } else if stdout_visible == 0 {
            "withheld"
        } else {
            "partial"
        }
    } else if residual.within(&Vec::new()) {
        "visible"
    } else {
        "withheld"
    };
    (residual, visibility)
}

fn render_explain(
    program: &Program,
    context: &Context,
    digest: &Digest,
    analysis: &PlanAnalysis,
    constants: ExplainConstants,
) -> String {
    let mut out = String::new();
    let outcome = job_outcome(program);
    let (residual, stdout_vis) = summarize_residual_outcome(program, context, &outcome);
    let requires_export = !outcome.within(&Vec::new()) || !context.approvals.is_empty();

    let _ = writeln!(out, "digest: {}", hex(digest));
    if constants == ExplainConstants::Concrete {
        let _ = writeln!(out, "constants: {}", constants.as_str());
    }
    let _ = writeln!(
        out,
        "outcome: {} ({})",
        fmt_label(&outcome),
        if requires_export {
            "protected"
        } else {
            "public"
        }
    );
    let _ = writeln!(
        out,
        "residual_outcome: {} ({stdout_vis})",
        fmt_label(&residual),
    );

    render_sources_section(&mut out, program, constants);
    render_plan_section(&mut out, program, analysis, constants);
    render_pushdown_section(&mut out, analysis);
    render_releases_section(&mut out, program, context);
    render_sinks_section(&mut out, program, context, &outcome);
    out
}

fn render_sources_section(out: &mut String, program: &Program, constants: ExplainConstants) {
    out.push_str("\nsources:\n");
    if program.sources.is_empty() {
        out.push_str("  (none)\n");
        return;
    }
    for (si, src) in program.sources.iter().enumerate() {
        let adapter = match &src.ty.0 {
            Adapter::Db(conn, tbl) => format!("db({conn}, \"{}\")", sanitize_display(tbl)),
            Adapter::File(path, extra) => match extra {
                ExtraColumns::Reject => format!("file(\"{}\")", sanitize_display(path)),
                ExtraColumns::Ignore | ExtraColumns::Quarantine => format!(
                    "file(\"{}\", extra_columns: {})",
                    sanitize_display(path),
                    extra.render()
                ),
            },
        };
        let keys = fmt_keys(&src.keys);
        let _ = writeln!(
            out,
            "  s{si} {}: {adapter} row={} order={} outcome={} keys={keys} fields={}",
            sanitize_display(&src.name),
            fmt_label(&src.ty.1.membership),
            fmt_label(&src.ty.1.order),
            fmt_label(&src.ty.1.outcome),
            fmt_fields(&src.ty.1.fields),
        );
        for constraint in logic::constraints(src, constants) {
            let _ = writeln!(out, "    constraint: {constraint}");
        }
    }
}

fn render_plan_section(
    out: &mut String,
    program: &Program,
    analysis: &PlanAnalysis,
    constants: ExplainConstants,
) {
    out.push_str("\nplan:\n");
    if program.plans.is_empty() {
        out.push_str("  (none)\n");
        return;
    }
    for (pi, plan) in program.plans.iter().enumerate() {
        let op_desc = logic::fmt_op_static(&plan.1, constants);
        let keys = fmt_keys(&plan.0.grain.keys);
        let singleton = if plan.0.grain.singleton {
            " singleton"
        } else {
            ""
        };
        let exec = match analysis.step_decisions.get(pi) {
            Some(StepDecision::Pushed {
                group_root,
                db_conn,
                dialect,
            }) => format!(
                "sql-pushdown(group=p{group_root}, db={db_conn}, dialect={})",
                dialect.as_str()
            ),
            Some(StepDecision::Vm { reason }) => format!("vm({})", sanitize_display(reason)),
            None => "vm".to_owned(),
        };
        let _ = writeln!(
            out,
            "  p{pi}: {op_desc} | row={} order={} outcome={} | fields={} | keys={keys}{singleton} | {exec}",
            fmt_label(&plan.0.membership),
            fmt_label(&plan.0.order),
            fmt_label(&plan.0.outcome),
            fmt_fields(&plan.0.fields),
        );
        if let Some(logic) = logic::describe(&plan.1, constants) {
            let _ = writeln!(out, "    logic: {logic}");
        }
    }
}

fn render_pushdown_section(out: &mut String, analysis: &PlanAnalysis) {
    out.push_str("\nsql_pushdown_groups:\n");
    if analysis.groups.is_empty() {
        out.push_str("  (none)\n");
        return;
    }
    for g in &analysis.groups {
        let steps: Vec<String> = g.pushed_steps.iter().map(|s| format!("p{s}")).collect();
        let _ = writeln!(
            out,
            "  group p{} (db={}, dialect={}, steps=[{}], bound_params={}, post_ops={}):",
            g.root_step,
            g.db_conn,
            g.dialect.as_str(),
            steps.join(", "),
            g.params.len(),
            g.post_ops.len()
        );
        let _ = writeln!(out, "    sql: {}", sanitize_display(&g.sql));
    }
}

fn render_releases_section(out: &mut String, program: &Program, context: &Context) {
    out.push_str("\nreleases:\n");
    let mut any_release = false;
    for (pi, plan) in program.plans.iter().enumerate() {
        if let Some((reason_kind, detail)) = release_kind_and_detail(&plan.1) {
            any_release = true;
            let approved: Vec<String> = context
                .approvals
                .iter()
                .filter(|a| a.0 == pi)
                .map(|a| format!("{} [{}]", scrub_explain_meta(&a.1), a.2.join(", ")))
                .collect();
            let approval_str = if approved.is_empty() {
                "none".to_owned()
            } else {
                approved.join("; ")
            };
            let coarser: Vec<String> = context
                .coarser
                .iter()
                .filter(|c| c.0 == pi)
                .flat_map(|c| c.1.iter().cloned())
                .collect();
            let coarser_str = if coarser.is_empty() {
                String::new()
            } else {
                format!(" | coarser=[{}]", coarser.join(", "))
            };
            let sinks = logic::release_consumers(program, pi);
            let _ = writeln!(
                out,
                "  p{pi} {reason_kind} ({detail}) | sinks=[{}] | approvals: {approval_str}{coarser_str}",
                sinks.join(", ")
            );
        }
    }
    if !any_release {
        out.push_str("  (none)\n");
    }
}

fn render_sinks_section(out: &mut String, program: &Program, context: &Context, outcome: &Label) {
    out.push_str("\nsinks:\n");
    if program.sinks.is_empty() {
        out.push_str("  (none)\n");
        return;
    }
    for (si, sink) in program.sinks.iter().enumerate() {
        let dest = match &sink.ty.0 {
            Destination::Stdout => "stdout".to_owned(),
            Destination::File(path, priv_flag, san_flag) => format!(
                "file(\"{}\", private={priv_flag}, sanitize_formulas={san_flag})",
                sanitize_display(path)
            ),
            Destination::DbUpsert(conn, tbl, keys) => format!(
                "db_upsert({conn}, \"{}\", key=[{}])",
                sanitize_display(tbl),
                keys.join(", ")
            ),
        };
        let allows = sink.ty.2.join(", ");
        let sink_res = sink_residual_outcome(program, Some(context), sink.plan);
        let eff_lbl = sink.ty.1.all().join(&sink_res);
        let needs_export =
            !eff_lbl.tags.is_empty() || !context.approvals.is_empty() || !outcome.tags.is_empty();
        let stdout_suffix = if matches!(sink.ty.0, Destination::Stdout) {
            if sink_res.within(&Vec::new()) {
                " stdout=visible"
            } else {
                " stdout=withheld"
            }
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "  k{si} {}: {dest} from p{} allows=[{allows}] residual_outcome={} effective={} export_gate={}{stdout_suffix}",
            sanitize_display(&sink.name),
            sink.plan,
            fmt_label(&sink_res),
            fmt_label(&eff_lbl),
            if needs_export {
                "required"
            } else {
                "not_required"
            }
        );
    }
}

fn fmt_label(l: &Label) -> String {
    let trust = match l.trust {
        Trust::Trusted => "trusted",
        Trust::Untrusted => "untrusted",
    };
    format!("[{}]:{trust}", l.tags.join(","))
}

fn fmt_fields(fields: &[Field]) -> String {
    let parts: Vec<String> = fields
        .iter()
        .map(|f| {
            let risk = match f.grain.risk {
                Risk::Current => "",
                Risk::FannedOut => "(fanned-out)",
                Risk::NonAdditive => "(non-additive)",
            };
            format!("{}:{}{risk}", f.name, fmt_label(&f.label))
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_keys(keys: &[Vec<String>]) -> String {
    if keys.is_empty() {
        return "[]".to_owned();
    }
    let parts: Vec<String> = keys.iter().map(|k| format!("({})", k.join(","))).collect();
    format!("[{}]", parts.join(", "))
}
