#![forbid(unsafe_code)]

use crate::plan::{StepDecision, analyze_program};
use crate::runtime::args::parse_source_args;
use crate::runtime::loader::load_entry_workspace;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::Policy;
use dana_core::host::sanitize_display;
use dana_core::ir::integrity::{job_outcome, residual_outcome};
use dana_core::ir::{
    Adapter, Destination, ExtraColumns, Field, Label, Op, Program, Risk, Trust, Wire, hex,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{self, Write};

pub fn explain_cli(rest: &[String]) -> Result<(), String> {
    let args = parse_source_args(rest, "explain")?;
    let bundle = load_entry_workspace(&args.file)?;
    let out = explain_bundle(&bundle, &args.params, &args.policy, args.lock.as_ref())?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn explain_source(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    explain_bundle(&bundle, &BTreeMap::new(), policy, lock)
}

pub fn explain_bundle(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let unit = check_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
    let analysis = analyze_program(&unit.program, lock);
    Ok(render_explain(
        &unit.program,
        &unit.context,
        &unit.digest,
        &analysis,
    ))
}

fn render_explain(
    program: &Program,
    context: &dana_core::ir::Context,
    digest: &dana_core::ir::Digest,
    analysis: &crate::plan::PlanAnalysis,
) -> String {
    let mut out = String::new();
    let outcome = job_outcome(program);
    let residual = residual_outcome(program, Some(context));
    let requires_export = !outcome.within(&Vec::new()) || !context.approvals.is_empty();
    let withhold_stdout = !residual.within(&Vec::new());

    let _ = writeln!(out, "digest: {}", hex(digest));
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
        "residual_outcome: {} ({})",
        fmt_label(&residual),
        if withhold_stdout {
            "withheld"
        } else {
            "visible"
        }
    );

    out.push_str("\nsources:\n");
    if program.sources.is_empty() {
        out.push_str("  (none)\n");
    } else {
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
        }
    }

    out.push_str("\nplan:\n");
    if program.plans.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (pi, plan) in program.plans.iter().enumerate() {
            let op_desc = fmt_op_static(&plan.1);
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
                Some(StepDecision::Vm { reason }) => {
                    format!("vm({})", sanitize_display(reason))
                }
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
        }
    }

    out.push_str("\nsql_pushdown_groups:\n");
    if analysis.groups.is_empty() {
        out.push_str("  (none)\n");
    } else {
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

    out.push_str("\nreleases:\n");
    let mut any_release = false;
    for (pi, plan) in program.plans.iter().enumerate() {
        let kind = match &plan.1 {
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
            Op::Declassify(_, col, reason) => Some((
                "declassify",
                format!("{col} reason=\"{}\"", sanitize_display(reason)),
            )),
            _ => None,
        };
        if let Some((reason_kind, detail)) = kind {
            any_release = true;
            let approved: Vec<String> = context
                .approvals
                .iter()
                .filter(|a| a.0 == pi)
                .map(|a| format!("{} [{}]", sanitize_display(&a.1), a.2.join(", ")))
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
            let _ = writeln!(
                out,
                "  p{pi} {reason_kind} ({detail}) | approvals: {approval_str}{coarser_str}"
            );
        }
    }
    if !any_release {
        out.push_str("  (none)\n");
    }

    out.push_str("\nsinks:\n");
    if program.sinks.is_empty() {
        out.push_str("  (none)\n");
    } else {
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
            let eff_lbl = sink.ty.1.all().join(&residual);
            let needs_export = match &sink.ty.0 {
                Destination::Stdout => requires_export,
                Destination::File(..) | Destination::DbUpsert(..) => {
                    !eff_lbl.tags.is_empty()
                        || !context.approvals.is_empty()
                        || !outcome.tags.is_empty()
                }
            };
            let _ = writeln!(
                out,
                "  k{si} {}: {dest} from p{} allows=[{allows}] effective={} export_gate={}",
                sanitize_display(&sink.name),
                sink.plan,
                fmt_label(&eff_lbl),
                if needs_export {
                    "required"
                } else {
                    "not_required"
                }
            );
        }
    }

    out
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

fn fmt_op_static(op: &Op) -> String {
    match op {
        Op::Read(s, arm) => format!("read(s{s}, {arm:?})"),
        Op::Where(j, _) => format!("where(p{j})"),
        Op::Select(j, cols) => format!("select(p{j}, [{}])", cols.join(",")),
        Op::Drop(j, cols) => format!("drop(p{j}, [{}])", cols.join(",")),
        Op::Rename(j, pairs) => {
            let ps: Vec<String> = pairs.iter().map(|(n, o)| format!("{n}<-{o}")).collect();
            format!("rename(p{j}, [{}])", ps.join(","))
        }
        Op::Derive(j, assigns) => {
            let ns: Vec<&str> = assigns.iter().map(|(n, _)| n.as_str()).collect();
            format!("derive(p{j}, [{}])", ns.join(","))
        }
        Op::Sort(j, orders) => format!("sort(p{j}, n={})", orders.len()),
        Op::Limit(j, _) => format!("limit(p{j})"),
        Op::Distinct(j) => format!("distinct(p{j})"),
        Op::Dedupe(j, cols) => format!("dedupe_by(p{j}, [{}])", cols.join(",")),
        Op::Join(kind, a, b, keys) => format!("join({kind:?}, p{a}, p{b}, [{}])", keys.join(",")),
        Op::Union(a, b) => format!("union(p{a}, p{b})"),
        Op::Summarize(j, keys, aggs) => {
            let ns: Vec<&str> = aggs.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "summarize(p{j}, by=[{}], aggs=[{}])",
                keys.join(","),
                ns.join(",")
            )
        }
        Op::Window(j, parts, _, wins) => {
            let ns: Vec<&str> = wins.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "window(p{j}, part=[{}], wins=[{}])",
                parts.join(","),
                ns.join(",")
            )
        }
        Op::Wider(j, n, v, cols) => {
            format!("pivot_wider(p{j}, {n}, {v}, [{}])", cols.join(","))
        }
        Op::Longer(j, cols, n, v) => {
            format!("pivot_longer(p{j}, [{}], {n}, {v})", cols.join(","))
        }
        Op::Redact(j, cols) => format!("redact(p{j}, [{}])", cols.join(",")),
        Op::Pseudonymize(j, col, key, v) => {
            format!(
                "pseudonymize(p{j}, {col}, key={}, v={v})",
                sanitize_display(key)
            )
        }
        Op::Groups(j, k, person, mode) => {
            format!("suppress_small_groups(p{j}, min={k}, distinct_by={person}, mode={mode:?})")
        }
        Op::Cells(j, k, person, cols) => {
            format!(
                "suppress_small_cells(p{j}, min={k}, distinct_by={person}, cols=[{}])",
                cols.join(",")
            )
        }
        Op::Shuffle(j) => format!("shuffle(p{j})"),
        Op::Declassify(j, col, _) => format!("declassify(p{j}, {col})"),
    }
}
