#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    lower::{LoweredProgram, PlanMeta},
};
use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{
        Adapter, Agg, Approval, Context, Destination, Digest, Domain, Expr, Field, Op, Program,
        Term, Win, Wire, approval, expr::annotate, hex, integrity::delimited, plan, sha256::sha256,
    },
};
use std::collections::{BTreeMap, BTreeSet};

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
                } else if pairs.iter().any(|x| x.1 == n) {
                    return false;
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
            Op::Select(j, ns) => {
                if !ns.iter().any(|x| x == &n) {
                    return false;
                }
                i = *j;
            }
            Op::Drop(j, ns) => {
                if ns.iter().any(|x| x == &n) {
                    return false;
                }
                i = *j;
            }
            Op::Window(j, _, _, ws) => {
                if ws.iter().any(|(x, _)| x == &n) {
                    return false;
                }
                i = *j;
            }
            Op::Where(j, _)
            | Op::Sort(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Dedupe(j, _)
            | Op::Shuffle(j)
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

pub fn check_and_clear(
    lowered: LoweredProgram,
    policy: &Policy,
    _lock: Option<&SchemaLock>,
) -> Result<CheckedProgram, Diagnostic> {
    for (idx, src) in lowered.program.1.iter().enumerate() {
        let span = lowered.meta.source_spans.get(idx).copied();
        if let Some(undeclared) = src
            .1
            .1
            .all()
            .0
            .into_iter()
            .find(|t| !lowered.program.0.contains(t))
        {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "source '{}' carries schema.lock tag '{undeclared}' not declared in program",
                    src.0
                ),
            )
            .with_hint(format!("declare 'tag {undeclared}' at top level")));
        }
        if let Adapter::Https(_, _, _, _, allows) = &src.1.0
            && !src.1.1.all().within(allows)
        {
            return Err(Diagnostic::new(
                "E0201",
                span,
                format!(
                    "https source '{}' carries confidentiality tags beyond its allows list",
                    src.0
                ),
            ));
        }
    }

    for (idx, s) in lowered.program.3.iter().enumerate() {
        if let Destination::File(path, _, true) = &s.1.0
            && !delimited(path)
        {
            let span = lowered
                .meta
                .sink_dest_spans
                .get(idx)
                .or_else(|| lowered.meta.sink_spans.get(idx))
                .copied();
            return Err(Diagnostic::new(
                "E0202",
                span,
                format!(
                    "sanitize_formulas: true is only valid on delimited CSV/TSV files, got '{path}'"
                ),
            ));
        }
    }

    let mut program = approval::pre_clearance(&lowered.program)
        .map_err(|_| Diagnostic::new("E0201", None, "pre-clearance verification failed"))?;
    let digest = sha256(&crate::ir::encode(&program));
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

    let mut grants_vec = policy.to_grants();
    for g in &mut grants_vec {
        match g {
            crate::ir::Grant::AllowRead(_, ts)
            | crate::ir::Grant::AllowWrite(_, ts)
            | crate::ir::Grant::AllowExport(_, ts) => {
                ts.sort_by_cached_key(Wire::render);
                ts.dedup();
            }
            crate::ir::Grant::AllowHttps(_, _, _, qk, ts) => {
                qk.sort_by_cached_key(Wire::render);
                qk.dedup();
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

    let mut ctx = Context(
        policy.min_group_size,
        policy.forbid_manual_declassify,
        true,
        grants_vec,
        Vec::new(),
        Vec::new(),
    );

    for i in 0..program.2.len() {
        let mut op = program.2[i].1.clone();
        let span = lowered.meta.plan_spans.get(i).copied();
        if let Some(&j) = op.parents().first() {
            let fields = program.2[j].0.0.clone();
            reannotate_op_exprs(&mut op, &fields).map_err(|_| {
                Diagnostic::new("E0201", span, "plan expression re-annotation failed")
            })?;
        }

        if let Some(reason) = release_reason(&op).map(str::to_owned)
            && let Some(ar) = active_releases.get_mut(&reason)
        {
            ar.matched_any = true;
            if ar.first_span.is_none() {
                ar.first_span = span;
                ar.first_op = Some(op.clone());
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
                        probe_ctx.4.push((i, reason.clone(), vec![tag.clone()]));
                        probe_ctx.5.push((i, probe_c.clone()));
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
                probe_ctx.4.push((i, reason.clone(), probe_t.clone()));
                if !node_coarser.is_empty() {
                    probe_ctx.5.push((i, node_coarser.clone()));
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
                ctx.4.push((i, reason.clone(), node_tags));
                if !node_coarser.is_empty() {
                    ctx.5.push((i, node_coarser));
                }
            }
        }

        let ty = plan::infer_with(&program, i, &op, Some(&ctx))
            .map_err(|_| release_err_diag(&op, span, &digest_hex))?;
        program.2[i] = crate::ir::Plan(ty, op);
    }

    for (reason, ar) in &active_releases {
        if !ar.matched_any {
            return Err(Diagnostic::new(
                "E0201",
                None,
                format!("allow release for current plan digest has unmatched reason '{reason}'"),
            ));
        }
        if &ar.exercised_tags != &ar.grant.tags || &ar.exercised_coarser != &ar.grant.coarser {
            let err_diag = match &ar.first_op {
                Some(op) => release_err_diag(op, ar.first_span, &digest_hex),
                None => Diagnostic::new("E0201", ar.first_span, "plan clearance check failed"),
            };
            return Err(err_diag);
        }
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
