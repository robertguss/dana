#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    lower::{LoweredProgram, PlanMeta},
};
use crate::{
    host::policy::Policy,
    ir::{
        Agg, Code, Context, Digest, Expr, Field, Op, Program, Win, Wire, check::CheckErr,
        expr::annotate, hex, plan, sha256::sha256,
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

pub fn apply_releases(
    lowered: LoweredProgram,
    policy: &Policy,
) -> Result<CheckedProgram, Diagnostic> {
    let mut program = lowered.program;
    let digest = sha256(&crate::ir::encode(&program));
    let digest_hex = hex(&digest);

    let mut grants_vec = policy.to_grants();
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

    struct ActiveRelease<'a> {
        grant: &'a crate::host::policy::ReleaseGrant,
        matched_any: bool,
        first_span: Option<super::Span>,
        first_op: Option<Op>,
        exercised_tags: BTreeSet<String>,
        exercised_coarser: BTreeSet<String>,
    }

    let mut active_releases: BTreeMap<String, ActiveRelease<'_>> = BTreeMap::new();
    for ((d, reason), grant) in &policy.releases {
        if d != &digest_hex {
            continue;
        }
        if grant.tags.is_empty() || grant.tags.contains("secret") {
            return Err(Diagnostic::new(
                "E0201",
                None,
                format!("release approval for reason '{reason}' has empty or secret tags"),
            ));
        }
        if !grant.coarser.is_empty() && reason != "suppression" {
            return Err(Diagnostic::new(
                "E0201",
                None,
                "coarser domain release is only valid for suppression",
            ));
        }
        active_releases.insert(
            reason.clone(),
            ActiveRelease {
                grant,
                matched_any: false,
                first_span: None,
                first_op: None,
                exercised_tags: BTreeSet::new(),
                exercised_coarser: BTreeSet::new(),
            },
        );
    }

    let mut ctx = Context {
        minimum: policy.min_group_size,
        forbid_manual: policy.forbid_manual_declassify,
        export_enabled: false,
        grants: grants_vec,
        approvals: Vec::new(),
        coarser: Vec::new(),
    };

    if !active_releases.is_empty() {
        for i in 0..program.plans.len() {
            let mut op = program.plans[i].1.clone();
            let span = lowered.meta.plan_spans.get(i).copied();
            if let Some(&j) = op.parents().first() {
                let fields = program.plans[j].0.fields.clone();
                reannotate_op_exprs(&mut op, &fields).map_err(|_| {
                    Diagnostic::new("E0201", span, "plan expression re-annotation failed")
                })?;
            }

            if let Some(reason) = release_reason(&op).map(str::to_owned)
                && let Some(ar) = active_releases.get_mut(&reason)
            {
                ar.matched_any = true;
                if ar.first_op.is_none() {
                    ar.first_op = Some(op.clone());
                }
                if ar.first_span.is_none() {
                    ar.first_span = span;
                }

                let mut node_coarser: Vec<String> = Vec::new();
                if matches!(op, Op::Groups(..)) {
                    for col in &ar.grant.coarser {
                        let mut probe_c = node_coarser.clone();
                        probe_c.push(col.clone());
                        probe_c.sort_by_cached_key(Wire::render);
                        let mut accepted = false;
                        for tag in &ar.grant.tags {
                            let mut probe_ctx = ctx.clone();
                            probe_ctx
                                .approvals
                                .push((i, reason.clone(), vec![tag.clone()]));
                            probe_ctx.coarser.push((i, probe_c.clone()));
                            if plan::infer_with(&program, i, &op, Some(&probe_ctx)).is_ok() {
                                accepted = true;
                                break;
                            }
                        }
                        if accepted {
                            node_coarser = probe_c;
                        }
                    }
                }

                let mut node_tags: Vec<String> = Vec::new();
                for tag in &ar.grant.tags {
                    let mut probe_t = node_tags.clone();
                    probe_t.push(tag.clone());
                    probe_t.sort_by_cached_key(Wire::render);
                    let mut probe_ctx = ctx.clone();
                    probe_ctx
                        .approvals
                        .push((i, reason.clone(), probe_t.clone()));
                    if !node_coarser.is_empty() {
                        probe_ctx.coarser.push((i, node_coarser.clone()));
                    }
                    if plan::infer_with(&program, i, &op, Some(&probe_ctx)).is_ok() {
                        node_tags = probe_t;
                    }
                }

                if !node_tags.is_empty() {
                    for t in &node_tags {
                        ar.exercised_tags.insert(t.clone());
                    }
                    for c in &node_coarser {
                        ar.exercised_coarser.insert(c.clone());
                    }
                    ctx.approvals.push((i, reason.clone(), node_tags));
                    if !node_coarser.is_empty() {
                        ctx.coarser.push((i, node_coarser));
                    }
                }
            }

            let ty = plan::infer_detailed(&program, i, &op, Some(&ctx))
                .map_err(|err| plan_diagnostic(&op, span, &ctx, &digest_hex, &err))?;
            program.plans[i] = crate::ir::Plan(ty, op);
        }
    }

    for (reason, ar) in &active_releases {
        if !ar.matched_any {
            return Err(Diagnostic::new(
                "E0201",
                None,
                format!("allow release for current plan digest has unmatched reason '{reason}'"),
            ));
        }
        if ar.exercised_tags != ar.grant.tags || ar.exercised_coarser != ar.grant.coarser {
            let err_diag = match &ar.first_op {
                Some(op) => release_err_diag(op, ar.first_span, &digest_hex),
                None => Diagnostic::new("E0201", ar.first_span, "plan clearance check failed"),
            };
            return Err(err_diag);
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
        (CheckErr::Core(Code::Denied), _) => release_err_diag(op, span, digest_hex),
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

fn release_err_diag(op: &Op, span: Option<super::Span>, digest_hex: &str) -> Diagnostic {
    match op {
        Op::Declassify(_, col, reason) => Diagnostic::new(
            "E0201",
            span,
            format!(
                "declassify(.{col}, reason: \"{reason}\") lacks valid allow release approval on current plan digest {digest_hex}"
            ),
        ),
        Op::Groups(..) | Op::Cells(..) => Diagnostic::new(
            "E0201",
            span,
            format!(
                "suppression clearance denied on plan digest {digest_hex} (requires blending aggregates and genuinely coarser grouping keys)"
            ),
        ),
        Op::Shuffle(_) => Diagnostic::new(
            "E0201",
            span,
            format!("shuffle release approval denied on plan digest {digest_hex}"),
        ),
        Op::Pseudonymize(..) => Diagnostic::new(
            "E0201",
            span,
            format!("pseudonymize clearance denied on plan digest {digest_hex}"),
        ),
        _ => Diagnostic::new("E0201", span, "plan clearance check failed"),
    }
}
