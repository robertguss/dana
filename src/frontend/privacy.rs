#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    lower::{LoweredProgram, PlanMeta},
};
use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{Adapter, Approval, Context, Digest, Domain, Op, Program, Term, approval, hex, plan},
};
use std::collections::BTreeSet;

#[derive(Clone, Debug)]
pub struct CheckedProgram {
    pub program: Program,
    pub context: Context,
    pub meta: PlanMeta,
    pub resolved_fakes: Vec<Vec<usize>>,
    pub digest: Digest,
}

pub fn is_certified_person_id(p: &Program, mut i: usize, col: &str) -> bool {
    let mut n = col.to_owned();
    for _ in 0..p.2.len() {
        let Some(plan_node) = p.2.get(i) else {
            return false;
        };
        match &plan_node.1 {
            Op::Read(j, crate::ir::Arm::Ok) => {
                return p
                    .1
                    .get(*j)
                    .is_some_and(|s| s.2.iter().any(|c| c.0 == n && c.5 && !c.2.1));
            }
            Op::Rename(j, pairs) => {
                if let Some((_, old)) = pairs.iter().find(|x| x.0 == n) {
                    n = old.clone();
                }
                i = *j;
            }
            Op::Derive(j, assign) => {
                if let Some((_, e)) = assign.iter().find(|x| x.0 == n) {
                    let Term::Field(old) = &e.4 else {
                        return false;
                    };
                    n = old.clone();
                }
                i = *j;
            }
            Op::Where(j, _)
            | Op::Select(j, _)
            | Op::Drop(j, _)
            | Op::Sort(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Dedupe(j, _)
            | Op::Shuffle(j)
            | Op::Window(j, ..)
            | Op::Declassify(j, ..) => i = *j,
            Op::Redact(j, ns) => {
                if ns.iter().any(|x| x == &n) {
                    return false;
                }
                i = *j;
            }
            Op::Pseudonymize(j, x, ..) => {
                if x == &n {
                    return false;
                }
                i = *j;
            }
            Op::Join(k, a, b, _) => {
                if p.2.get(*a).is_some_and(|q| q.0.field(&n).is_ok()) {
                    i = *a;
                } else if !k.outer() {
                    i = *b;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    false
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

pub fn check_and_clear(
    lowered: LoweredProgram,
    policy: &Policy,
    _lock: Option<&SchemaLock>,
) -> Result<CheckedProgram, Diagnostic> {
    for (idx, src) in lowered.program.1.iter().enumerate() {
        if let Adapter::Https(_, _, _, _, allows) = &src.1.0
            && !src.1.1.all().within(allows)
        {
            return Err(Diagnostic::new(
                "E0201",
                lowered.meta.source_spans.get(idx).copied(),
                format!(
                    "https source '{}' carries confidentiality tags beyond its allows list",
                    src.0
                ),
            ));
        }
    }

    let mut program = approval::pre_clearance(&lowered.program)
        .map_err(|_| Diagnostic::new("E0201", None, "pre-clearance verification failed"))?;
    let digest = approval::approval_digest(&program)
        .map_err(|_| Diagnostic::new("E0201", None, "approval digest calculation failed"))?;
    let digest_hex = hex(&digest);

    for (idx, plan_node) in program.2.iter().enumerate() {
        let span = lowered.meta.plan_spans.get(idx).copied();
        match &plan_node.1 {
            Op::Groups(_, k, _, _) | Op::Cells(_, k, _, _) if *k < policy.min_group_size => {
                return Err(Diagnostic::new(
                    "E0201",
                    span,
                    format!(
                        "suppression threshold {k} is below policy min_group_size {}",
                        policy.min_group_size
                    ),
                ));
            }
            Op::Declassify(..) if policy.forbid_manual_declassify => {
                return Err(Diagnostic::new(
                    "E0201",
                    span,
                    "manual declassify is forbidden by host policy",
                ));
            }
            Op::Pseudonymize(_, _, key, _) if !policy.secrets.contains(key) => {
                return Err(Diagnostic::new(
                    "E0201",
                    span,
                    format!("pseudonymize key '{key}' is not authorized by allow secret in policy"),
                ));
            }
            _ => (),
        }
    }

    let mut approvals: Vec<Approval> = Vec::new();
    let mut coarser: Vec<Domain> = Vec::new();
    let mut matched_indices = BTreeSet::new();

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
        let mut found_any = false;
        for (idx, plan_node) in program.2.iter().enumerate() {
            if release_reason(&plan_node.1) == Some(reason.as_str()) {
                found_any = true;
                if !matched_indices.insert(idx) {
                    return Err(Diagnostic::new(
                        "E0201",
                        lowered.meta.plan_spans.get(idx).copied(),
                        "conflicting release approvals for plan node",
                    ));
                }
                approvals.push((idx, reason.clone(), grant.tags.iter().cloned().collect()));
                if !grant.coarser.is_empty() {
                    if reason != "suppression" {
                        return Err(Diagnostic::new(
                            "E0201",
                            lowered.meta.plan_spans.get(idx).copied(),
                            "coarser domain release is only valid for suppression",
                        ));
                    }
                    coarser.push((idx, grant.coarser.iter().cloned().collect()));
                }
            }
        }
        if !found_any {
            return Err(Diagnostic::new(
                "E0201",
                None,
                format!("allow release for current plan digest has unmatched reason '{reason}'"),
            ));
        }
    }

    let ctx = Context(
        policy.min_group_size,
        policy.forbid_manual_declassify,
        true,
        policy.to_grants(),
        approvals,
        coarser,
    );

    for i in 0..program.2.len() {
        let op = program.2[i].1.clone();
        let span = lowered.meta.plan_spans.get(i).copied();
        let ty = plan::infer_with(&program, i, &op, Some(&ctx)).map_err(|_| match &op {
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
        })?;
        program.2[i].0 = ty;
    }

    for s in &mut program.3 {
        s.1.1 = program.2[s.2].0.clone();
    }

    Ok(CheckedProgram {
        program,
        context: ctx,
        meta: lowered.meta,
        resolved_fakes: lowered.resolved_fakes,
        digest,
    })
}
