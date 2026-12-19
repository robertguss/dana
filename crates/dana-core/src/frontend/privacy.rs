#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    lower::{LoweredProgram, PlanMeta},
};
use crate::{
    host::policy::{Policy, ReleaseGrant, ReleaseTarget},
    ir::{
        Agg, Code, Context, Digest, Expr, Field, Op, Program, Win, Wire, check::CheckErr,
        expr::annotate, fixtures::plan_ancestors, hex, plan, sha256::sha256,
    },
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct CheckedProgram {
    pub program: Program,
    pub context: Context,
    pub meta: PlanMeta,
    pub digest: Digest,
}

fn release_reason(op: &Op) -> Option<&str> {
    match op {
        Op::Groups(..) | Op::Cells(..) => Some("suppression"),
        Op::Shuffle(_) => Some("shuffle"),
        Op::Pseudonymize(..) => Some("pseudonymize"),
        Op::Declassify(_, _, reason) => Some(reason.as_str()),
        _ => None,
    }
}

fn reannotate_op_exprs(op: &mut Op, fields: &[Field]) -> Result<(), crate::ir::Code> {
    let exprs: Vec<&mut Expr> = match op {
        Op::Where(_, e) => vec![e],
        Op::Derive(_, xs) => xs.iter_mut().map(|p| &mut p.1).collect(),
        Op::Summarize(_, _, xs) => xs
            .iter_mut()
            .filter_map(|(_, a)| match a {
                Agg::Count => None,
                Agg::CountDistinct(e)
                | Agg::CountIf(e)
                | Agg::Sum(e)
                | Agg::Min(e)
                | Agg::Max(e)
                | Agg::Mean(e)
                | Agg::Variance(e)
                | Agg::Stddev(e)
                | Agg::Median(e)
                | Agg::Percentile(e, _) => Some(e),
            })
            .collect(),
        Op::Window(_, _, _, xs) => xs
            .iter_mut()
            .filter_map(|(_, w)| match w {
                Win::Lag(e) | Win::Lead(e) | Win::RunningSum(e) | Win::RollingMean(e, _) => Some(e),
                _ => None,
            })
            .collect(),
        _ => vec![],
    };
    for e in exprs {
        annotate(e, fields)?;
    }
    Ok(())
}

fn canonical_grants(
    policy: &Policy,
    program: &Program,
) -> Result<Vec<crate::ir::Grant>, Diagnostic> {
    let mut grants_vec = policy
        .to_grants_for_program(program)
        .map_err(|msg| Diagnostic::new("E0203", None, msg))?;
    for g in &mut grants_vec {
        match g {
            crate::ir::Grant::AllowRead(_, ts)
            | crate::ir::Grant::AllowWrite(_, ts)
            | crate::ir::Grant::AllowExport(_, ts) => {
                ts.sort_by_cached_key(Wire::render);
                ts.dedup();
            }
            crate::ir::Grant::AllowSecret(_) => {}
        }
    }
    grants_vec.sort_by_cached_key(Wire::render);
    Ok(grants_vec)
}

fn collect_plan_consumers(program: &Program) -> Vec<BTreeSet<String>> {
    let mut plan_consumers: Vec<BTreeSet<String>> = vec![BTreeSet::new(); program.plans.len()];
    for s in &program.sinks {
        for step in plan_ancestors(program, s.plan) {
            if let Some(slot) = plan_consumers.get_mut(step) {
                slot.insert(s.name.clone());
            }
        }
    }
    plan_consumers
}

fn resolve_release_target(
    program: &Program,
    plan_consumers: &[BTreeSet<String>],
    target: &ReleaseTarget,
) -> Result<(usize, Option<String>), Diagnostic> {
    match target {
        ReleaseTarget::SinkPlan { sink, plan } => {
            if !program.sinks.iter().any(|s| s.name == *sink) {
                return Err(Diagnostic::new(
                    "E0201",
                    None,
                    format!("allow release references unknown sink '{sink}'"),
                ));
            }
            if *plan >= program.plans.len() {
                return Err(Diagnostic::new(
                    "E0201",
                    None,
                    format!("allow release references out-of-range plan p{plan}"),
                ));
            }
            if !plan_consumers[*plan].contains(sink) {
                return Err(Diagnostic::new(
                    "E0201",
                    None,
                    format!("allow release sink '{sink}' does not consume plan p{plan}"),
                ));
            }
            Ok((*plan, Some(sink.clone())))
        }
        ReleaseTarget::UnattachedPlan(plan) => {
            if *plan >= program.plans.len() {
                return Err(Diagnostic::new(
                    "E0201",
                    None,
                    format!("allow release references out-of-range plan p{plan}"),
                ));
            }
            if !plan_consumers[*plan].is_empty() {
                let sinks: Vec<&str> = plan_consumers[*plan].iter().map(String::as_str).collect();
                return Err(Diagnostic::new(
                    "E0201",
                    None,
                    format!(
                        "allow release for plan p{plan} must target every consuming sink [{}] using 'sink <name> plan {plan}'",
                        sinks.join(", ")
                    ),
                ));
            }
            Ok((*plan, None))
        }
    }
}

fn collect_active_releases<'a>(
    program: &Program,
    meta: &PlanMeta,
    policy: &'a Policy,
    digest_hex: &str,
    plan_consumers: &[BTreeSet<String>],
) -> Result<BTreeMap<usize, (&'a str, &'a ReleaseGrant)>, Diagnostic> {
    struct PlanReleaseEntry<'a> {
        sink: Option<String>,
        reason: &'a str,
        grant: &'a ReleaseGrant,
    }
    let mut per_plan_entries: BTreeMap<usize, Vec<PlanReleaseEntry<'a>>> = BTreeMap::new();
    for (key, grant) in &policy.releases {
        if key.digest != digest_hex {
            continue;
        }
        if grant.tags.is_empty() || grant.tags.contains("secret") {
            return Err(Diagnostic::new(
                "E0201",
                None,
                format!(
                    "release approval for reason '{}' has empty or secret tags",
                    key.reason
                ),
            ));
        }
        if !grant.coarser.is_empty() && key.reason != "suppression" {
            return Err(Diagnostic::new(
                "E0201",
                None,
                "coarser domain release is only valid for suppression",
            ));
        }
        let (plan_idx, sink_opt) = resolve_release_target(program, plan_consumers, &key.target)?;
        if release_reason(&program.plans[plan_idx].1) != Some(key.reason.as_str()) {
            return Err(Diagnostic::new(
                "E0201",
                meta.plan_spans.get(plan_idx).copied(),
                format!(
                    "allow release for plan p{plan_idx} has unmatched reason '{}'",
                    key.reason
                ),
            ));
        }
        per_plan_entries
            .entry(plan_idx)
            .or_default()
            .push(PlanReleaseEntry {
                sink: sink_opt,
                reason: key.reason.as_str(),
                grant,
            });
    }

    let mut active_by_plan: BTreeMap<usize, (&'a str, &'a ReleaseGrant)> = BTreeMap::new();
    for (&plan_idx, entries) in &per_plan_entries {
        let first_reason = entries[0].reason;
        let first_grant = entries[0].grant;
        let mut approved_sinks = BTreeSet::new();
        for entry in entries {
            if entry.reason != first_reason || entry.grant != first_grant {
                return Err(Diagnostic::new(
                    "E0201",
                    meta.plan_spans.get(plan_idx).copied(),
                    format!("conflicting allow release directives for shared plan p{plan_idx}"),
                ));
            }
            if let Some(sink_name) = &entry.sink {
                approved_sinks.insert(sink_name.clone());
            }
        }
        for required_sink in &plan_consumers[plan_idx] {
            if !approved_sinks.contains(required_sink) {
                return Err(Diagnostic::new(
                    "E0201",
                    meta.plan_spans.get(plan_idx).copied(),
                    format!(
                        "allow release for shared plan p{plan_idx} does not cover consuming sink '{required_sink}'"
                    ),
                ));
            }
        }
        active_by_plan.insert(plan_idx, (first_reason, first_grant));
    }
    Ok(active_by_plan)
}

fn probe_node_release(
    program: &Program,
    i: usize,
    op: &Op,
    reason: &str,
    grant: &ReleaseGrant,
    ctx: &Context,
) -> (Vec<String>, Vec<String>) {
    let mut node_coarser: Vec<String> = Vec::new();
    if matches!(op, Op::Groups(..)) {
        for col in &grant.coarser {
            let mut probe_c = node_coarser.clone();
            probe_c.push(col.clone());
            probe_c.sort_by_cached_key(Wire::render);
            let accepted = grant.tags.iter().any(|tag| {
                let mut probe_ctx = ctx.clone();
                probe_ctx
                    .approvals
                    .push((i, reason.to_owned(), vec![tag.clone()]));
                probe_ctx.coarser.push((i, probe_c.clone()));
                plan::infer_with(program, i, op, Some(&probe_ctx)).is_ok()
            });
            if accepted {
                node_coarser = probe_c;
            }
        }
    }
    let mut node_tags: Vec<String> = Vec::new();
    for tag in &grant.tags {
        let mut probe_t = node_tags.clone();
        probe_t.push(tag.clone());
        probe_t.sort_by_cached_key(Wire::render);
        let mut probe_ctx = ctx.clone();
        probe_ctx
            .approvals
            .push((i, reason.to_owned(), probe_t.clone()));
        if !node_coarser.is_empty() {
            probe_ctx.coarser.push((i, node_coarser.clone()));
        }
        if plan::infer_with(program, i, op, Some(&probe_ctx)).is_ok() {
            node_tags = probe_t;
        }
    }
    (node_tags, node_coarser)
}

pub fn apply_releases(
    lowered: LoweredProgram,
    policy: &Policy,
) -> Result<CheckedProgram, Diagnostic> {
    let mut program = lowered.program;
    let digest = sha256(&crate::ir::encode(&program));
    let digest_hex = hex(&digest);
    let grants_vec = canonical_grants(policy, &program)?;
    let plan_consumers = collect_plan_consumers(&program);
    let active_by_plan = collect_active_releases(
        &program,
        &lowered.meta,
        policy,
        &digest_hex,
        &plan_consumers,
    )?;

    let mut ctx = Context {
        minimum: policy.min_group_size,
        forbid_manual: policy.forbid_manual_declassify,
        export_enabled: false,
        grants: grants_vec,
        approvals: Vec::new(),
        coarser: Vec::new(),
    };

    if !active_by_plan.is_empty() {
        for i in 0..program.plans.len() {
            let mut op = program.plans[i].1.clone();
            let span = lowered.meta.plan_spans.get(i).copied();
            if let Some(&j) = op.parents().first() {
                let fields = program.plans[j].0.fields.clone();
                reannotate_op_exprs(&mut op, &fields).map_err(|_| {
                    Diagnostic::new("E0201", span, "plan expression re-annotation failed")
                })?;
            }
            if let Some(&(reason, grant)) = active_by_plan.get(&i) {
                let (node_tags, node_coarser) =
                    probe_node_release(&program, i, &op, reason, grant, &ctx);
                let exercised_tags: BTreeSet<String> = node_tags.iter().cloned().collect();
                let exercised_coarser: BTreeSet<String> = node_coarser.iter().cloned().collect();
                if exercised_tags != grant.tags || exercised_coarser != grant.coarser {
                    return Err(release_err_diag(
                        &op,
                        i,
                        &plan_consumers[i],
                        span,
                        &digest_hex,
                    ));
                }
                ctx.approvals.push((i, reason.to_owned(), node_tags));
                if !node_coarser.is_empty() {
                    ctx.coarser.push((i, node_coarser));
                }
            }
            let ty = plan::infer_detailed(&program, i, &op, Some(&ctx)).map_err(|err| {
                plan_diagnostic(&op, i, &plan_consumers[i], span, &ctx, &digest_hex, &err)
            })?;
            program.plans[i] = crate::ir::Plan(ty, op);
        }
    }

    for s in &mut program.sinks {
        s.ty.1 = program.plans[s.plan].0.clone();
    }

    Ok(CheckedProgram {
        program,
        context: ctx,
        meta: lowered.meta,
        digest,
    })
}

pub(super) fn plan_diagnostic(
    op: &Op,
    plan_idx: usize,
    consumers: &BTreeSet<String>,
    span: Option<super::Span>,
    ctx: &Context,
    digest_hex: &str,
    err: &CheckErr,
) -> Diagnostic {
    match (err, op) {
        (CheckErr::SuppressionMinimum(k), _) => Diagnostic::new(
            "E0201",
            span,
            format!(
                "suppression threshold {k} is below policy min_group_size {}",
                ctx.minimum
            ),
        ),
        (CheckErr::ManualDeclassifyForbidden, _) => Diagnostic::new(
            "E0201",
            span,
            "manual declassify is forbidden by host policy",
        ),
        (CheckErr::MissingSecret, Op::Pseudonymize(_, _, key, _)) => Diagnostic::new(
            "E0201",
            span,
            format!("pseudonymize key '{key}' is not authorized by allow secret in policy"),
        ),
        (CheckErr::Core(Code::Denied), _) => {
            release_err_diag(op, plan_idx, consumers, span, digest_hex)
        }
        _ => Diagnostic::new(
            "E0203",
            span,
            format!(
                "Core IR verification rejected program ({})",
                err.clone().code().render()
            ),
        ),
    }
}

fn target_hint(plan_idx: usize, consumers: &BTreeSet<String>) -> String {
    if consumers.is_empty() {
        format!("plan {plan_idx}")
    } else {
        let parts: Vec<String> = consumers
            .iter()
            .map(|s| format!("sink {s} plan {plan_idx}"))
            .collect();
        parts.join(", ")
    }
}

fn release_err_diag(
    op: &Op,
    plan_idx: usize,
    consumers: &BTreeSet<String>,
    span: Option<super::Span>,
    digest_hex: &str,
) -> Diagnostic {
    let target = target_hint(plan_idx, consumers);
    match op {
        Op::Declassify(_, col, reason) => Diagnostic::new(
            "E0201",
            span,
            format!(
                "declassify(.{col}, reason: \"{reason}\") at {target} lacks valid allow release approval on current plan digest {digest_hex}"
            ),
        ),
        Op::Groups(..) | Op::Cells(..) => Diagnostic::new(
            "E0201",
            span,
            format!(
                "suppression clearance denied at {target} on plan digest {digest_hex} (requires blending aggregates and genuinely coarser grouping keys)"
            ),
        ),
        Op::Shuffle(_) => Diagnostic::new(
            "E0201",
            span,
            format!("shuffle release approval denied at {target} on plan digest {digest_hex}"),
        ),
        Op::Pseudonymize(..) => Diagnostic::new(
            "E0201",
            span,
            format!("pseudonymize clearance denied at {target} on plan digest {digest_hex}"),
        ),
        _ => Diagnostic::new("E0201", span, "plan clearance check failed"),
    }
}
