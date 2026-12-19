#![forbid(unsafe_code)]

use super::{
    ExplainConstants, logic, release_kind_and_detail, scrub_explain_meta,
    summarize_residual_outcome,
};
use crate::plan::{PlanAnalysis, StepDecision};
use dana_core::discover::{label_json, risk_name, scalar_ty_name, string_array};
use dana_core::frontend::json::Json;
use dana_core::host::sanitize_display;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use dana_core::ir::{
    Adapter, Context, Destination, Digest, Field, Label, Program, Trust, Wire, hex,
};

pub(super) fn build_explain_json(
    program: &Program,
    context: &Context,
    digest: &Digest,
    analysis: &PlanAnalysis,
    constants: ExplainConstants,
) -> Json {
    let outcome = job_outcome(program);
    let (residual, stdout_vis) = summarize_residual_outcome(program, context, &outcome);
    let requires_export = !outcome.within(&Vec::new()) || !context.approvals.is_empty();

    let sources = sources_json(program, constants);
    let plans = plans_json(program, analysis, constants);
    let pushdown_groups = pushdown_groups_json(analysis);
    let releases = releases_json(program, context);
    let sinks = sinks_json(program, context, &outcome);

    Json::Object(vec![
        ("digest".into(), Json::String(hex(digest))),
        ("constants".into(), Json::String(constants.as_str().into())),
        (
            "outcome".into(),
            Json::Object(vec![
                ("tags".into(), string_array(&outcome.tags)),
                (
                    "trust".into(),
                    Json::String(trust_str(outcome.trust).into()),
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
                    Json::String(trust_str(residual.trust).into()),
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

fn trust_str(trust: Trust) -> &'static str {
    match trust {
        Trust::Trusted => "trusted",
        Trust::Untrusted => "untrusted",
    }
}

fn sources_json(program: &Program, constants: ExplainConstants) -> Vec<Json> {
    program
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
            obj.push((
                "constraints".into(),
                string_array(&logic::constraints(src, constants)),
            ));
            Json::Object(obj)
        })
        .collect()
}

fn plans_json(
    program: &Program,
    analysis: &PlanAnalysis,
    constants: ExplainConstants,
) -> Vec<Json> {
    program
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
                (
                    "op".into(),
                    Json::String(logic::fmt_op_static(&plan.1, constants)),
                ),
                (
                    "logic".into(),
                    logic::describe(&plan.1, constants).map_or(Json::Null, Json::String),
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
        .collect()
}

fn pushdown_groups_json(analysis: &PlanAnalysis) -> Vec<Json> {
    analysis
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
        .collect()
}

fn releases_json(program: &Program, context: &Context) -> Vec<Json> {
    let mut releases = Vec::new();
    for (pi, plan) in program.plans.iter().enumerate() {
        if let Some((reason_kind, detail)) = release_kind_and_detail(&plan.1) {
            let approvals: Vec<Json> = context
                .approvals
                .iter()
                .filter(|a| a.0 == pi)
                .map(|a| {
                    Json::Object(vec![
                        ("reason".into(), Json::String(scrub_explain_meta(&a.1))),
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
    releases
}

fn sinks_json(program: &Program, context: &Context, outcome: &Label) -> Vec<Json> {
    program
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
                let vis = if sink_res.within(&Vec::new()) {
                    "visible"
                } else {
                    "withheld"
                };
                obj.push(("stdout_visibility".into(), Json::String(vis.into())));
            }
            obj.push(("effective".into(), label_json(&eff_lbl)));
            let gate = if needs_export {
                "required"
            } else {
                "not_required"
            };
            obj.push(("export_gate".into(), Json::String(gate.into())));
            Json::Object(obj)
        })
        .collect()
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
                        Json::String(trust_str(f.label.trust).into()),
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
