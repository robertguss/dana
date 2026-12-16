#![forbid(unsafe_code)]

mod logic;

use crate::plan::{PlanAnalysis, StepDecision, analyze_program};
use crate::runtime::args::parse_explain_args;
use crate::runtime::loader::load_entry_workspace;
use dana_core::discover::{label_json, risk_name, scalar_ty_name, string_array};
use dana_core::frontend::json::Json;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::Policy;
use dana_core::host::sanitize_display;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use dana_core::ir::{
    Adapter, Destination, ExtraColumns, Field, Label, Op, Program, Risk, Trust, Wire, hex,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{self, Write};

pub fn explain_cli(rest: &[String]) -> Result<(), String> {
    let args = parse_explain_args(rest)?;
    let bundle = load_entry_workspace(&args.source.file)?;
    let out = if args.json {
        let mut s = explain_bundle_json(
            &bundle,
            &args.source.params,
            &args.source.policy,
            args.source.lock.as_ref(),
        )?;
        s.push('\n');
        s
    } else {
        explain_bundle(
            &bundle,
            &args.source.params,
            &args.source.policy,
            args.source.lock.as_ref(),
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
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    explain_bundle(&bundle, &BTreeMap::new(), policy, lock)
}

pub fn explain_source_json(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    explain_bundle_json(&bundle, &BTreeMap::new(), policy, lock)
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

pub fn explain_bundle_json(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let unit = check_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
    let analysis = analyze_program(&unit.program, lock);
    Ok(build_explain_json(&unit.program, &unit.context, &unit.digest, &analysis).to_json_string())
}

fn summarize_residual_outcome(
    program: &Program,
    context: &dana_core::ir::Context,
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
    context: &dana_core::ir::Context,
    digest: &dana_core::ir::Digest,
    analysis: &crate::plan::PlanAnalysis,
) -> String {
    let mut out = String::new();
    let outcome = job_outcome(program);
    let (residual, stdout_vis) = summarize_residual_outcome(program, context, &outcome);
    let requires_export = !outcome.within(&Vec::new()) || !context.approvals.is_empty();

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
        "residual_outcome: {} ({stdout_vis})",
        fmt_label(&residual),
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
            for constraint in logic::constraints(src) {
                let _ = writeln!(out, "    constraint: {constraint}");
            }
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
            if let Some(logic) = logic::describe(&plan.1) {
                let _ = writeln!(out, "    logic: {logic}");
            }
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
            let sink_res = sink_residual_outcome(program, Some(context), sink.plan);
            let eff_lbl = sink.ty.1.all().join(&sink_res);
            let needs_export = !eff_lbl.tags.is_empty()
                || !context.approvals.is_empty()
                || !outcome.tags.is_empty();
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

fn build_explain_json(
    program: &Program,
    context: &dana_core::ir::Context,
    digest: &dana_core::ir::Digest,
    analysis: &PlanAnalysis,
) -> Json {
    let outcome = job_outcome(program);
    let (residual, stdout_vis) = summarize_residual_outcome(program, context, &outcome);
    let requires_export = !outcome.within(&Vec::new()) || !context.approvals.is_empty();

    let sources: Vec<Json> = program
        .sources
        .iter()
        .enumerate()
        .map(|(si, src)| {
            let mut obj = vec![
                ("index".into(), Json::Number(si.to_string())),
                ("name".into(), Json::String(sanitize_display(&src.name))),
            ];
            match &src.ty.0 {
                Adapter::Db(conn, tbl) => {
                    obj.push(("adapter".into(), Json::String("db".into())));
                    obj.push(("database".into(), Json::String(conn.clone())));
                    obj.push(("target".into(), Json::String(sanitize_display(tbl))));
                }
                Adapter::File(path, extra) => {
                    obj.push(("adapter".into(), Json::String("file".into())));
                    obj.push(("target".into(), Json::String(sanitize_display(path))));
                    obj.push((
                        "extra_columns".into(),
                        Json::String(extra.render().to_owned()),
                    ));
                }
            }
            obj.push(("row".into(), label_json(&src.ty.1.membership)));
            obj.push(("order".into(), label_json(&src.ty.1.order)));
            obj.push(("outcome".into(), label_json(&src.ty.1.outcome)));
            obj.push(("keys".into(), keys_json(&src.keys)));
            obj.push(("fields".into(), fields_json(&src.ty.1.fields)));
            obj.push(("constraints".into(), string_array(&logic::constraints(src))));
            Json::Object(obj)
        })
        .collect();

    let plans: Vec<Json> = program
        .plans
        .iter()
        .enumerate()
        .map(|(pi, plan)| {
            let exec = match analysis.step_decisions.get(pi) {
                Some(StepDecision::Pushed {
                    group_root,
                    db_conn,
                    dialect,
                }) => Json::Object(vec![
                    ("mode".into(), Json::String("sql_pushdown".into())),
                    ("group_root".into(), Json::Number(group_root.to_string())),
                    ("database".into(), Json::String(db_conn.clone())),
                    ("dialect".into(), Json::String(dialect.as_str().to_owned())),
                ]),
                Some(StepDecision::Vm { reason }) => Json::Object(vec![
                    ("mode".into(), Json::String("vm".into())),
                    ("reason".into(), Json::String(sanitize_display(reason))),
                ]),
                None => Json::Object(vec![("mode".into(), Json::String("vm".into()))]),
            };
            Json::Object(vec![
                ("step".into(), Json::Number(pi.to_string())),
                ("op".into(), Json::String(fmt_op_static(&plan.1))),
                (
                    "logic".into(),
                    logic::describe(&plan.1).map_or(Json::Null, Json::String),
                ),
                ("row".into(), label_json(&plan.0.membership)),
                ("order".into(), label_json(&plan.0.order)),
                ("outcome".into(), label_json(&plan.0.outcome)),
                ("keys".into(), keys_json(&plan.0.grain.keys)),
                ("singleton".into(), Json::Bool(plan.0.grain.singleton)),
                ("fields".into(), fields_json(&plan.0.fields)),
                ("execution".into(), exec),
            ])
        })
        .collect();

    let pushdown_groups: Vec<Json> = analysis
        .groups
        .iter()
        .map(|g| {
            Json::Object(vec![
                ("root_step".into(), Json::Number(g.root_step.to_string())),
                ("database".into(), Json::String(g.db_conn.clone())),
                (
                    "dialect".into(),
                    Json::String(g.dialect.as_str().to_owned()),
                ),
                (
                    "steps".into(),
                    Json::Array(
                        g.pushed_steps
                            .iter()
                            .map(|s| Json::Number(s.to_string()))
                            .collect(),
                    ),
                ),
                (
                    "bound_params".into(),
                    Json::Number(g.params.len().to_string()),
                ),
                (
                    "post_ops".into(),
                    Json::Number(g.post_ops.len().to_string()),
                ),
                ("sql".into(), Json::String(sanitize_display(&g.sql))),
            ])
        })
        .collect();

    let mut releases = Vec::new();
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
            let approvals: Vec<Json> = context
                .approvals
                .iter()
                .filter(|a| a.0 == pi)
                .map(|a| {
                    Json::Object(vec![
                        ("reason".into(), Json::String(sanitize_display(&a.1))),
                        ("tags".into(), string_array(&a.2)),
                    ])
                })
                .collect();
            let coarser: Vec<String> = context
                .coarser
                .iter()
                .filter(|c| c.0 == pi)
                .flat_map(|c| c.1.iter().cloned())
                .collect();
            let sinks = logic::release_consumers(program, pi);
            releases.push(Json::Object(vec![
                ("step".into(), Json::Number(pi.to_string())),
                ("kind".into(), Json::String(reason_kind.to_owned())),
                ("detail".into(), Json::String(detail)),
                ("sinks".into(), string_array(&sinks)),
                ("approvals".into(), Json::Array(approvals)),
                ("coarser".into(), string_array(&coarser)),
            ]));
        }
    }

    let sinks: Vec<Json> = program
        .sinks
        .iter()
        .enumerate()
        .map(|(si, sink)| {
            let sink_res = sink_residual_outcome(program, Some(context), sink.plan);
            let eff_lbl = sink.ty.1.all().join(&sink_res);
            let needs_export = !eff_lbl.tags.is_empty()
                || !context.approvals.is_empty()
                || !outcome.tags.is_empty();
            let mut obj = vec![
                ("index".into(), Json::Number(si.to_string())),
                ("name".into(), Json::String(sanitize_display(&sink.name))),
                ("plan".into(), Json::Number(sink.plan.to_string())),
            ];
            match &sink.ty.0 {
                Destination::Stdout => {
                    obj.push(("kind".into(), Json::String("stdout".into())));
                }
                Destination::File(path, priv_flag, san_flag) => {
                    obj.push(("kind".into(), Json::String("file".into())));
                    obj.push(("target".into(), Json::String(sanitize_display(path))));
                    obj.push(("private".into(), Json::Bool(*priv_flag)));
                    obj.push(("sanitize_formulas".into(), Json::Bool(*san_flag)));
                }
                Destination::DbUpsert(conn, tbl, keys) => {
                    obj.push(("kind".into(), Json::String("db_upsert".into())));
                    obj.push(("database".into(), Json::String(conn.clone())));
                    obj.push(("target".into(), Json::String(sanitize_display(tbl))));
                    obj.push(("key".into(), string_array(keys)));
                }
            }
            obj.push(("allows".into(), string_array(&sink.ty.2)));
            obj.push(("residual_outcome".into(), label_json(&sink_res)));
            if matches!(sink.ty.0, Destination::Stdout) {
                obj.push((
                    "stdout_visibility".into(),
                    Json::String(
                        if sink_res.within(&Vec::new()) {
                            "visible"
                        } else {
                            "withheld"
                        }
                        .into(),
                    ),
                ));
            }
            obj.push(("effective".into(), label_json(&eff_lbl)));
            obj.push((
                "export_gate".into(),
                Json::String(
                    if needs_export {
                        "required"
                    } else {
                        "not_required"
                    }
                    .into(),
                ),
            ));
            Json::Object(obj)
        })
        .collect();

    Json::Object(vec![
        ("digest".into(), Json::String(hex(digest))),
        (
            "outcome".into(),
            Json::Object(vec![
                ("tags".into(), string_array(&outcome.tags)),
                (
                    "trust".into(),
                    Json::String(
                        match outcome.trust {
                            Trust::Trusted => "trusted",
                            Trust::Untrusted => "untrusted",
                        }
                        .into(),
                    ),
                ),
                ("protected".into(), Json::Bool(requires_export)),
            ]),
        ),
        (
            "residual_outcome".into(),
            Json::Object(vec![
                ("tags".into(), string_array(&residual.tags)),
                (
                    "trust".into(),
                    Json::String(
                        match residual.trust {
                            Trust::Trusted => "trusted",
                            Trust::Untrusted => "untrusted",
                        }
                        .into(),
                    ),
                ),
                ("stdout_visibility".into(), Json::String(stdout_vis.into())),
            ]),
        ),
        ("sources".into(), Json::Array(sources)),
        ("plan".into(), Json::Array(plans)),
        ("sql_pushdown_groups".into(), Json::Array(pushdown_groups)),
        ("releases".into(), Json::Array(releases)),
        ("sinks".into(), Json::Array(sinks)),
    ])
}

fn fields_json(fields: &[Field]) -> Json {
    Json::Array(
        fields
            .iter()
            .map(|f| {
                Json::Object(vec![
                    ("name".into(), Json::String(f.name.clone())),
                    ("type".into(), Json::String(scalar_ty_name(f.ty))),
                    ("tags".into(), string_array(&f.label.tags)),
                    (
                        "trust".into(),
                        Json::String(
                            match f.label.trust {
                                Trust::Trusted => "trusted",
                                Trust::Untrusted => "untrusted",
                            }
                            .into(),
                        ),
                    ),
                    (
                        "grain_risk".into(),
                        Json::String(risk_name(f.grain.risk).into()),
                    ),
                ])
            })
            .collect(),
    )
}

fn keys_json(keys: &[Vec<String>]) -> Json {
    Json::Array(keys.iter().map(|k| string_array(k)).collect())
}
