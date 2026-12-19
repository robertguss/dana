#![forbid(unsafe_code)]

use super::{gen_name, label_json, risk_name, scalar_ty_name, string_array, trust_name};
use crate::frontend::{
    CheckedUnit, SourceMap,
    grain::{RiskCause, line_hint_in},
    json::Json,
};
use crate::ir::{Arm, Context, Expr, Mode, Op, Order, Origin, Program, Term, Unary, Win, hex};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LineageQuery {
    pub sink: Option<String>,
    pub plan: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SourceColRef {
    source: String,
    arm: &'static str,
    column: String,
    raw_column: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TransformEntry {
    plan: usize,
    kind: &'static str,
    detail: String,
    approved_tags: Vec<String>,
}

pub fn column_lineage(unit: &CheckedUnit, query: &LineageQuery) -> Result<Json, String> {
    if query.sink.is_some() && query.plan.is_some() {
        return Err("specify at most one of 'sink' or 'plan'".into());
    }
    let targets = resolve_targets(&unit.program, query)?;
    let target_objs: Vec<Json> = targets
        .into_iter()
        .map(|(sink_name, plan_idx)| build_target_lineage(unit, sink_name, plan_idx))
        .collect();
    Ok(Json::Object(vec![
        ("digest".into(), Json::String(hex(&unit.digest))),
        ("targets".into(), Json::Array(target_objs)),
    ]))
}

pub fn column_lineage_json(unit: &CheckedUnit, query: &LineageQuery) -> Result<String, String> {
    Ok(column_lineage(unit, query)?.to_json_string())
}

fn resolve_targets<'a>(
    program: &'a Program,
    query: &LineageQuery,
) -> Result<Vec<(Option<&'a str>, usize)>, String> {
    if let Some(sink_name) = &query.sink {
        let Some(sink) = program.sinks.iter().find(|s| s.name == *sink_name) else {
            return Err(format!("unknown sink '{sink_name}'"));
        };
        return Ok(vec![(Some(sink.name.as_str()), sink.plan)]);
    }
    if let Some(plan_idx) = query.plan {
        if plan_idx >= program.plans.len() {
            return Err(format!(
                "plan step p{plan_idx} out of range (program has {} plan steps)",
                program.plans.len()
            ));
        }
        return Ok(vec![(None, plan_idx)]);
    }
    if !program.sinks.is_empty() {
        return Ok(program
            .sinks
            .iter()
            .map(|s| (Some(s.name.as_str()), s.plan))
            .collect());
    }
    if program.plans.is_empty() {
        return Ok(Vec::new());
    }
    let mut has_child = vec![false; program.plans.len()];
    for plan in &program.plans {
        for parent in plan.1.parents() {
            if let Some(slot) = has_child.get_mut(parent) {
                *slot = true;
            }
        }
    }
    let leaves: Vec<(Option<&str>, usize)> = has_child
        .iter()
        .enumerate()
        .filter_map(|(i, &used)| (!used).then_some((None, i)))
        .collect();
    if leaves.is_empty() {
        Ok(vec![(None, program.plans.len() - 1)])
    } else {
        Ok(leaves)
    }
}

fn build_target_lineage(unit: &CheckedUnit, sink_name: Option<&str>, plan_idx: usize) -> Json {
    let table_ty = &unit.program.plans[plan_idx].0;
    let columns: Vec<Json> = table_ty
        .fields
        .iter()
        .map(|field| {
            let (source_cols, transforms) =
                trace_column_ancestry(&unit.program, &unit.context, plan_idx, &field.name);
            let cause_json = unit
                .meta
                .risk_causes
                .get(&(plan_idx, field.name.clone()))
                .map_or(Json::Null, |c| risk_cause_json(c, &unit.sources));
            Json::Object(vec![
                ("name".into(), Json::String(field.name.clone())),
                ("type".into(), Json::String(scalar_ty_name(field.ty))),
                ("tags".into(), string_array(&field.label.tags)),
                (
                    "trust".into(),
                    Json::String(trust_name(field.label.trust).into()),
                ),
                (
                    "generation".into(),
                    Json::String(gen_name(field.generation).into()),
                ),
                (
                    "grain_risk".into(),
                    Json::String(risk_name(field.grain.risk).into()),
                ),
                ("risk_cause".into(), cause_json),
                ("origins".into(), origins_json(&field.grain.origins)),
                ("source_columns".into(), source_cols_json(&source_cols)),
                ("transforms".into(), transforms_json(&transforms)),
            ])
        })
        .collect();

    let mut obj = Vec::new();
    if let Some(name) = sink_name {
        obj.push(("sink".into(), Json::String(name.to_owned())));
    }
    obj.push(("plan".into(), Json::Number(plan_idx.to_string())));
    obj.push(("membership".into(), label_json(&table_ty.membership)));
    obj.push(("order".into(), label_json(&table_ty.order)));
    obj.push(("outcome".into(), label_json(&table_ty.outcome)));
    obj.push((
        "keys".into(),
        Json::Array(
            table_ty
                .grain
                .keys
                .iter()
                .map(|k| string_array(k))
                .collect(),
        ),
    ));
    obj.push(("singleton".into(), Json::Bool(table_ty.grain.singleton)));
    obj.push(("columns".into(), Json::Array(columns)));
    Json::Object(obj)
}

fn record_read_source(
    program: &Program,
    src_idx: usize,
    arm: Arm,
    col: String,
    source_cols: &mut BTreeSet<SourceColRef>,
) {
    let Some(src) = program.sources.get(src_idx) else {
        return;
    };
    let (arm_str, raw_col) = match arm {
        Arm::Ok => {
            let raw = src
                .columns
                .iter()
                .find(|c| c.name == col)
                .map_or_else(|| col.clone(), |c| c.raw.clone());
            ("ok", raw)
        }
        Arm::Bad => ("bad", col.clone()),
    };
    source_cols.insert(SourceColRef {
        source: src.name.clone(),
        arm: arm_str,
        column: col,
        raw_column: raw_col,
    });
}

fn push_expr_ancestors(
    pi: usize,
    parent: usize,
    expr: &Expr,
    transforms: &mut BTreeSet<TransformEntry>,
    stack: &mut Vec<(usize, String)>,
) {
    let mut refs = BTreeSet::new();
    collect_expr_refs_and_transforms(pi, expr, &mut refs, transforms);
    for r in refs {
        stack.push((parent, r));
    }
}

fn trace_window_col(
    pi: usize,
    op: &Op,
    col: String,
    transforms: &mut BTreeSet<TransformEntry>,
    stack: &mut Vec<(usize, String)>,
) {
    let Op::Window(j, parts, orders, wins) = op else {
        return;
    };
    let Some((_, win)) = wins.iter().find(|(n, _)| *n == col) else {
        stack.push((*j, col));
        return;
    };
    let mut refs = BTreeSet::new();
    for p in parts {
        refs.insert(p.clone());
    }
    for o in orders {
        match o {
            Order::Asc(c) | Order::Desc(c) => {
                refs.insert(c.clone());
            }
        }
    }
    let arg = match win {
        Win::Lag(e) | Win::Lead(e) | Win::RunningSum(e) | Win::RollingMean(e, _) => Some(e),
        Win::RowNumber | Win::Rank => None,
    };
    if let Some(expr) = arg {
        collect_expr_refs_and_transforms(pi, expr, &mut refs, transforms);
    }
    for r in refs {
        stack.push((*j, r));
    }
}

fn trace_privacy_step(
    pi: usize,
    op: &Op,
    col: String,
    step_tags: Vec<String>,
    transforms: &mut BTreeSet<TransformEntry>,
    stack: &mut Vec<(usize, String)>,
) {
    match op {
        Op::Shuffle(j) => {
            transforms.insert(TransformEntry {
                plan: pi,
                kind: "shuffle",
                detail: String::new(),
                approved_tags: step_tags,
            });
            stack.push((*j, col));
        }
        Op::Redact(j, cols) => {
            if cols.contains(&col) {
                transforms.insert(TransformEntry {
                    plan: pi,
                    kind: "redact",
                    detail: col,
                    approved_tags: step_tags,
                });
            } else {
                stack.push((*j, col));
            }
        }
        Op::Pseudonymize(j, target, key, ver) => {
            if *target == col {
                transforms.insert(TransformEntry {
                    plan: pi,
                    kind: "pseudonymize",
                    detail: format!("key={key} version={ver}"),
                    approved_tags: step_tags,
                });
            }
            stack.push((*j, col));
        }
        Op::Groups(j, min, person, mode) => {
            let mode_str = match mode {
                Mode::Drop => "drop",
                Mode::Mask => "mask",
            };
            transforms.insert(TransformEntry {
                plan: pi,
                kind: "suppress_small_groups",
                detail: format!("min={min} distinct_by={person} mode={mode_str}"),
                approved_tags: step_tags,
            });
            stack.push((*j, col));
        }
        Op::Cells(j, min, person, cols) => {
            if cols.contains(&col) {
                transforms.insert(TransformEntry {
                    plan: pi,
                    kind: "suppress_small_cells",
                    detail: format!("min={min} distinct_by={person}"),
                    approved_tags: step_tags,
                });
            }
            stack.push((*j, col));
        }
        Op::Declassify(j, target, reason) => {
            if *target == col {
                transforms.insert(TransformEntry {
                    plan: pi,
                    kind: "declassify",
                    detail: format!("reason={reason}"),
                    approved_tags: step_tags,
                });
            }
            stack.push((*j, col));
        }
        _ => {}
    }
}

fn trace_reshape_or_join_step(
    program: &Program,
    op: &Op,
    col: String,
    stack: &mut Vec<(usize, String)>,
) {
    match op {
        Op::Join(kind, a, b, _) => {
            if program.plans[*a].0.field(&col).is_ok() {
                stack.push((*a, col.clone()));
            }
            if !matches!(kind, crate::ir::Kind::Semi | crate::ir::Kind::Anti)
                && program.plans[*b].0.field(&col).is_ok()
            {
                stack.push((*b, col));
            }
        }
        Op::Union(a, b) => {
            stack.push((*a, col.clone()));
            stack.push((*b, col));
        }
        Op::Wider(j, names_col, vals_col, cols) => {
            if cols.contains(&col) {
                stack.push((*j, vals_col.clone()));
                stack.push((*j, names_col.clone()));
            } else {
                stack.push((*j, col));
            }
        }
        Op::Longer(j, melt_cols, name_col, val_col) => {
            if col == *val_col {
                for m in melt_cols {
                    stack.push((*j, m.clone()));
                }
            } else if col != *name_col {
                stack.push((*j, col));
            }
        }
        _ => {}
    }
}

fn trace_column_ancestry(
    program: &Program,
    context: &Context,
    start_plan: usize,
    start_col: &str,
) -> (Vec<SourceColRef>, Vec<TransformEntry>) {
    let mut source_cols = BTreeSet::new();
    let mut transforms = BTreeSet::new();
    let mut visited: BTreeSet<(usize, String)> = BTreeSet::new();
    let mut stack: Vec<(usize, String)> = vec![(start_plan, start_col.to_owned())];
    let approvals_by_step = build_approvals_map(context);

    while let Some((pi, col)) = stack.pop() {
        if !visited.insert((pi, col.clone())) {
            continue;
        }
        let Some(plan) = program.plans.get(pi) else {
            continue;
        };
        let step_tags = approvals_by_step.get(&pi).cloned().unwrap_or_default();
        match &plan.1 {
            Op::Read(src_idx, arm) => {
                record_read_source(program, *src_idx, *arm, col, &mut source_cols);
            }
            Op::Where(j, _)
            | Op::Select(j, _)
            | Op::Drop(j, _)
            | Op::Sort(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Dedupe(j, _) => stack.push((*j, col)),
            Op::Rename(j, pairs) => {
                let prev = pairs
                    .iter()
                    .find(|(new_name, _)| *new_name == col)
                    .map_or(col.as_str(), |(_, old_name)| old_name.as_str())
                    .to_owned();
                stack.push((*j, prev));
            }
            Op::Derive(j, binds) => {
                if let Some((_, expr)) = binds.iter().find(|(n, _)| *n == col) {
                    push_expr_ancestors(pi, *j, expr, &mut transforms, &mut stack);
                } else {
                    stack.push((*j, col));
                }
            }
            Op::Summarize(j, keys, aggs) => {
                if keys.contains(&col) {
                    stack.push((*j, col));
                } else if let Some((_, agg)) = aggs.iter().find(|(n, _)| *n == col)
                    && let Some(expr) = agg.arg()
                {
                    push_expr_ancestors(pi, *j, expr, &mut transforms, &mut stack);
                }
            }
            Op::Window(..) => {
                trace_window_col(pi, &plan.1, col, &mut transforms, &mut stack);
            }
            Op::Join(..) | Op::Union(..) | Op::Wider(..) | Op::Longer(..) => {
                trace_reshape_or_join_step(program, &plan.1, col, &mut stack);
            }
            Op::Shuffle(_)
            | Op::Redact(..)
            | Op::Pseudonymize(..)
            | Op::Groups(..)
            | Op::Cells(..)
            | Op::Declassify(..) => {
                trace_privacy_step(pi, &plan.1, col, step_tags, &mut transforms, &mut stack);
            }
        }
    }

    (
        source_cols.into_iter().collect(),
        transforms.into_iter().collect(),
    )
}

fn build_approvals_map(context: &Context) -> BTreeMap<usize, Vec<String>> {
    let mut map: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for (step, _, tags) in &context.approvals {
        let entry = map.entry(*step).or_default();
        for t in tags {
            entry.insert(t.clone());
        }
    }
    map.into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect()
}

fn collect_expr_refs_and_transforms(
    plan_idx: usize,
    expr: &Expr,
    refs: &mut BTreeSet<String>,
    transforms: &mut BTreeSet<TransformEntry>,
) {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.term {
            Term::Lit(_) => {}
            Term::Field(name) => {
                refs.insert(name.clone());
            }
            Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                stack.push(b);
                stack.push(a);
                stack.push(c);
            }
            Term::Bin(_, a, b) => {
                stack.push(b);
                stack.push(a);
            }
            Term::Interpolate(_, parts) => {
                for (sub, _) in parts {
                    stack.push(sub);
                }
            }
            Term::Bucket(x, width) => {
                transforms.insert(TransformEntry {
                    plan: plan_idx,
                    kind: "bucket",
                    detail: format!("width={width}"),
                    approved_tags: Vec::new(),
                });
                stack.push(x);
            }
            Term::Round(x, scale) => {
                transforms.insert(TransformEntry {
                    plan: plan_idx,
                    kind: "round_to",
                    detail: format!("scale={scale}"),
                    approved_tags: Vec::new(),
                });
                stack.push(x);
            }
            Term::Un(op, x) => {
                match op {
                    Unary::ValidateToken => {
                        transforms.insert(TransformEntry {
                            plan: plan_idx,
                            kind: "validate_token",
                            detail: String::new(),
                            approved_tags: Vec::new(),
                        });
                    }
                    Unary::ValidatePattern(_) => {
                        transforms.insert(TransformEntry {
                            plan: plan_idx,
                            kind: "validate_pattern",
                            detail: String::new(),
                            approved_tags: Vec::new(),
                        });
                    }
                    Unary::Coarsen => {
                        transforms.insert(TransformEntry {
                            plan: plan_idx,
                            kind: "coarsen",
                            detail: String::new(),
                            approved_tags: Vec::new(),
                        });
                    }
                    _ if op.is_try_parse() => {
                        transforms.insert(TransformEntry {
                            plan: plan_idx,
                            kind: "try_parse",
                            detail: try_parse_name(op).to_owned(),
                            approved_tags: Vec::new(),
                        });
                    }
                    _ => {}
                }
                stack.push(x);
            }
        }
    }
}

fn try_parse_name(op: &Unary) -> &'static str {
    match op {
        Unary::TryParseInt => "try_parse_int",
        Unary::TryParseDecimal => "try_parse_decimal",
        Unary::TryParseFloat => "try_parse_float",
        Unary::TryParseBool => "try_parse_bool",
        Unary::TryParseDate => "try_parse_date",
        Unary::TryParseTimestamp => "try_parse_timestamp",
        _ => "try_parse",
    }
}

fn risk_cause_json(cause: &RiskCause, sources: &SourceMap) -> Json {
    match cause {
        RiskCause::LockNonAdditive { col } => Json::Object(vec![
            ("kind".into(), Json::String("lock_non_additive".into())),
            ("column".into(), Json::String(col.clone())),
        ]),
        RiskCause::JoinedFanOut {
            verb,
            span,
            dedupe_hint,
        } => {
            let mut obj = vec![
                ("kind".into(), Json::String("joined_fan_out".into())),
                ("verb".into(), Json::String((*verb).to_owned())),
                (
                    "location".into(),
                    Json::String(line_hint_in(sources, *span)),
                ),
            ];
            if let Some(hint) = dedupe_hint {
                obj.push(("dedupe_hint".into(), Json::String(hint.clone())));
            }
            Json::Object(obj)
        }
        RiskCause::UnionFanOut { span } => Json::Object(vec![
            ("kind".into(), Json::String("union_fan_out".into())),
            (
                "location".into(),
                Json::String(line_hint_in(sources, *span)),
            ),
        ]),
        RiskCause::LongerFanOut { span } => Json::Object(vec![
            ("kind".into(), Json::String("longer_fan_out".into())),
            (
                "location".into(),
                Json::String(line_hint_in(sources, *span)),
            ),
        ]),
        RiskCause::SummarizeNonAdditive { span } => Json::Object(vec![
            ("kind".into(), Json::String("summarize_non_additive".into())),
            (
                "location".into(),
                Json::String(line_hint_in(sources, *span)),
            ),
        ]),
        RiskCause::WindowNonAdditive { span } => Json::Object(vec![
            ("kind".into(), Json::String("window_non_additive".into())),
            (
                "location".into(),
                Json::String(line_hint_in(sources, *span)),
            ),
        ]),
        RiskCause::ExprNonAdditive { span, reason } => Json::Object(vec![
            ("kind".into(), Json::String("expr_non_additive".into())),
            ("reason".into(), Json::String((*reason).to_owned())),
            (
                "location".into(),
                Json::String(line_hint_in(sources, *span)),
            ),
        ]),
    }
}

fn origins_json(origins: &[Origin]) -> Json {
    Json::Array(
        origins
            .iter()
            .map(|o| {
                Json::Object(vec![
                    ("plan".into(), Json::Number(o.plan.to_string())),
                    ("stream".into(), Json::Number(o.stream.to_string())),
                    ("determinant".into(), string_array(&o.determinant)),
                ])
            })
            .collect(),
    )
}

fn source_cols_json(cols: &[SourceColRef]) -> Json {
    Json::Array(
        cols.iter()
            .map(|c| {
                Json::Object(vec![
                    ("source".into(), Json::String(c.source.clone())),
                    ("arm".into(), Json::String(c.arm.to_owned())),
                    ("column".into(), Json::String(c.column.clone())),
                    ("raw_column".into(), Json::String(c.raw_column.clone())),
                ])
            })
            .collect(),
    )
}

fn transforms_json(transforms: &[TransformEntry]) -> Json {
    Json::Array(
        transforms
            .iter()
            .map(|t| {
                let mut obj = vec![
                    ("plan".into(), Json::Number(t.plan.to_string())),
                    ("kind".into(), Json::String(t.kind.to_owned())),
                ];
                if !t.detail.is_empty() {
                    obj.push(("detail".into(), Json::String(t.detail.clone())));
                }
                if !t.approved_tags.is_empty() {
                    obj.push(("approved_tags".into(), string_array(&t.approved_tags)));
                }
                Json::Object(obj)
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::check_source;
    use crate::host::{lock::parse_lock, policy::parse_policy};

    #[test]
    fn traces_column_lineage_risk_causes_sources_and_transforms() -> Result<(), String> {
        let src = r#"
schema Person {
  id: Int [pii]
  raw_code: Text [pii, untrusted]
  day: Date [health]
  key(.id)
}
schema Event {
  ev_id: Int
  id: Int [pii]
  key(.ev_id)
}
source people = file("people.csv") as Person
source events = file("events.csv") as Event
pipeline joined = people.ok
  |> derive(code: validate_token(.raw_code), month: coarsen(.day))
  |> join_many(events.ok, on: .id)
  |> pseudonymize(.id, key: secret("k"), version: 1)
sink out = file("out.csv", private: true, sanitize_formulas: true, allows: [pii, health]) from joined
"#;
        let lock = parse_lock(
            b"file \"events.csv\" {\n  row []\n  order []\n  ev_id: bigint []\n  id: bigint [pii]\n  key(.ev_id)\n}\n\
              file \"people.csv\" {\n  row [pii]\n  order []\n  id: bigint [pii, person_id]\n  raw_code: text [pii, untrusted]\n  day: date [health]\n  key(.id)\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let policy = parse_policy(
            b"allow secret \"k\"\n\
              allow read file \"events.csv\" [pii]\n\
              allow read file \"people.csv\" [pii, health]\n\
              allow write file \"out.csv\" [pii, health]\n\
              allow export file \"out.csv\" [pii, health]\n",
        )
        .map_err(|e| e.to_string())?;

        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
        let rendered = column_lineage_json(
            &unit,
            &LineageQuery {
                sink: Some("out".to_owned()),
                plan: None,
            },
        )?;
        assert!(rendered.contains("\"validate_token\""), "{rendered}");
        assert!(rendered.contains("\"coarsen\""), "{rendered}");
        assert!(rendered.contains("\"pseudonymize\""), "{rendered}");
        assert!(rendered.contains("\"joined_fan_out\""), "{rendered}");
        assert!(rendered.contains("\"fanned_out\""), "{rendered}");
        assert!(rendered.contains("\"people\""), "{rendered}");
        assert!(rendered.contains("\"raw_code\""), "{rendered}");
        Ok(())
    }
}
