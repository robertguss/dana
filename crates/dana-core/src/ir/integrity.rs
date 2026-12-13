#![forbid(unsafe_code)]
use super::{check::*, *};

pub fn delimited(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    let p = lower
        .strip_suffix(".gz")
        .or_else(|| lower.strip_suffix(".zst"))
        .unwrap_or(&lower);
    p.ends_with(".csv") || p.ends_with(".tsv")
}
fn expr_unvalidated_fail(root: &Expr) -> (bool, Trust) {
    enum Step<'a> {
        Visit(&'a Expr),
        Combine(&'a Expr, usize),
    }
    let mut stack = vec![Step::Visit(root)];
    let mut results: Vec<(bool, Trust)> = vec![];
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(e) => match &e.term {
                Term::Lit(_) | Term::Field(_) => results.push((false, Trust::Trusted)),
                Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                    stack.push(Step::Combine(e, 3));
                    stack.push(Step::Visit(b));
                    stack.push(Step::Visit(a));
                    stack.push(Step::Visit(c));
                }
                Term::Un(_, x) | Term::Bucket(x, _) | Term::Round(x, _) => {
                    stack.push(Step::Combine(e, 1));
                    stack.push(Step::Visit(x));
                }
                Term::Bin(_, x, y) => {
                    stack.push(Step::Combine(e, 2));
                    stack.push(Step::Visit(y));
                    stack.push(Step::Visit(x));
                }
                Term::Interpolate(_, parts) => {
                    stack.push(Step::Combine(e, parts.len()));
                    for (x, _) in parts.iter().rev() {
                        stack.push(Step::Visit(x));
                    }
                }
            },
            Step::Combine(e, n) => {
                let start = results.len().saturating_sub(n);
                let args: Vec<_> = results.drain(start..).collect();
                let out = match &e.term {
                    Term::If(c, ..) => {
                        let [(cc, tc), (ca, ta), (cb, tb)] = [args[0], args[1], args[2]];
                        let may = ca || cb;
                        let tr = tc.max(ta).max(tb).max(if may {
                            c.label.trust
                        } else {
                            Trust::Trusted
                        });
                        (cc || may, tr)
                    }
                    Term::Un(op, x) => {
                        let (cx, tx) = args[0];
                        if op.is_arith_fallible(x.ty.base) {
                            (true, tx.max(x.label.trust))
                        } else {
                            (cx, tx)
                        }
                    }
                    Term::Bucket(x, _) | Term::Round(x, _) => (true, args[0].1.max(x.label.trust)),
                    Term::Bin(op, x, y) => {
                        let [(cx, tx), (cy, ty)] = [args[0], args[1]];
                        if op.is_arith_fallible() {
                            (true, tx.max(ty).max(x.label.trust).max(y.label.trust))
                        } else if matches!(op, Binary::And | Binary::Or | Binary::Default) {
                            (
                                cx || cy,
                                tx.max(ty)
                                    .max(if cy { x.label.trust } else { Trust::Trusted }),
                            )
                        } else {
                            (cx || cy, tx.max(ty))
                        }
                    }
                    Term::Ter(..) => {
                        let [(ca, ta), (cb, tb), (cc, tc)] = [args[0], args[1], args[2]];
                        (ca || cb || cc, ta.max(tb).max(tc))
                    }
                    Term::Interpolate(..) => args
                        .into_iter()
                        .fold((false, Trust::Trusted), |(ac, at), (c, t)| {
                            (ac || c, at.max(t))
                        }),
                    _ => (false, Trust::Trusted),
                };
                results.push(out);
            }
        }
    }
    results.pop().unwrap_or((false, Trust::Trusted))
}

fn label_trusted(x: Parsed<Label>) -> bool {
    x.is_ok_and(|l| l.trust == Trust::Trusted)
}

fn source_control_trusted(s: &Source) -> bool {
    let t = &s.ty.1;
    match &s.ty.0 {
        Adapter::Db(..) => {
            t.axes().trust == Trust::Trusted
                && s.keys.iter().all(|k| label_trusted(t.labels(k)))
                && s.columns.iter().all(|c| {
                    c.predicate.as_ref().is_none_or(|e| {
                        e.label.trust == Trust::Trusted && e.failure.trust == Trust::Trusted
                    })
                })
        }
        _ => t.axes().trust == Trust::Trusted,
    }
}

fn plan_control_trusted(p: &Program, q: &Plan) -> bool {
    let expr_ok = |t: &TableTy, e: &Expr| {
        let (c, tr) = expr_unvalidated_fail(e);
        !c || (t.axes().trust == Trust::Trusted && tr == Trust::Trusted)
    };
    match &q.1 {
        Op::Where(j, e) => p.plans.get(*j).is_some_and(|prev| expr_ok(&prev.0, e)),
        Op::Derive(j, xs) => p
            .plans
            .get(*j)
            .is_some_and(|prev| xs.iter().all(|(_, e)| expr_ok(&prev.0, e))),
        Op::Summarize(j, ns, aggs) => p.plans.get(*j).is_some_and(|prev| {
            aggs.iter().all(|(_, a)| match a {
                Agg::Min(e) | Agg::Max(e) => expr_ok(&prev.0, e),
                _ => {
                    prev.0.axes().trust == Trust::Trusted
                        && label_trusted(prev.0.labels(ns))
                        && a.arg().is_none_or(|e| {
                            e.label.trust == Trust::Trusted
                                && expr_unvalidated_fail(e).1 == Trust::Trusted
                        })
                }
            })
        }),
        Op::Window(j, ns, os, ws) => p.plans.get(*j).is_some_and(|prev| {
            let order_names: Vec<String> = os.iter().map(|o| o.name().clone()).collect();
            ws.iter().all(|(_, w)| match w {
                Win::Lag(e) | Win::Lead(e) => expr_ok(&prev.0, e),
                _ => {
                    prev.0.axes().trust == Trust::Trusted
                        && label_trusted(prev.0.labels(ns))
                        && label_trusted(prev.0.labels(&order_names))
                        && w.arg().is_none_or(|e| {
                            e.label.trust == Trust::Trusted
                                && expr_unvalidated_fail(e).1 == Trust::Trusted
                        })
                }
            })
        }),
        Op::Wider(j, n, v, _) => p.plans.get(*j).is_some_and(|prev| {
            let kept: Vec<String> = prev
                .0
                .names()
                .into_iter()
                .filter(|x| x != n && x != v)
                .collect();
            prev.0.axes().trust == Trust::Trusted
                && label_trusted(prev.0.labels(&kept))
                && prev
                    .0
                    .field(n)
                    .is_ok_and(|f| f.label.trust == Trust::Trusted)
        }),
        Op::Shuffle(j) => p
            .plans
            .get(*j)
            .is_some_and(|prev| prev.0.axes().trust == Trust::Trusted),
        Op::Pseudonymize(j, n, _, _) => p.plans.get(*j).is_some_and(|prev| {
            prev.0.axes().trust == Trust::Trusted
                && prev
                    .0
                    .field(n)
                    .is_ok_and(|f| f.label.trust == Trust::Trusted)
        }),
        _ => true,
    }
}

fn sink_control_trusted(s: &Sink) -> bool {
    match &s.ty.0 {
        Destination::DbUpsert(_, _, keys) => {
            s.ty.1.axes().trust == Trust::Trusted && label_trusted(s.ty.1.labels(keys))
        }
        _ => true,
    }
}

pub(crate) fn control_trusted(p: &Program) -> bool {
    p.sources.iter().all(source_control_trusted)
        && p.plans.iter().all(|q| plan_control_trusted(p, q))
        && p.sinks.iter().all(sink_control_trusted)
}

pub(crate) fn check_sink_shape(p: &Program, s: &Sink) -> std::result::Result<(), CheckErr> {
    let Sink {
        name,
        ty: SinkTy(dest, t, allows),
        plan: j,
    } = s;
    require(
        identifier(name)
            && p.plans.get(*j).is_some_and(|q| q.0 == *t)
            && allows.iter().all(|n| p.tags.contains(n)),
    )?;
    match dest {
        Destination::Stdout => require(allows.is_empty())?,
        Destination::File(path, _, sanitize) => {
            require(
                !path.is_empty()
                    && !path.starts_with('/')
                    && !path.split('/').any(|n| matches!(n, "" | "." | "..")),
            )?;
            if *sanitize && !delimited(path) {
                return Err(CheckErr::FormulaFormat);
            }
        }
        Destination::DbUpsert(_, _, keys) => {
            require(!keys.is_empty())?;
            t.labels(keys)?;
            for n in keys {
                require(!t.field(n)?.ty.nullable)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn check_sinks(
    p: &Program,
    ctx: Option<&Context>,
) -> std::result::Result<(), (NodeId, CheckErr)> {
    let job_out = job_outcome(p);
    let trusted_control = std::cell::OnceCell::new();
    for (index, sink) in p.sinks.iter().enumerate() {
        let res_out = sink_residual_outcome(p, ctx, sink.plan);
        let control = || *trusted_control.get_or_init(|| control_trusted(p));
        check_sink(p, sink, ctx, &job_out, &res_out, control)
            .map_err(|err| (NodeId::Sink(index), err))?;
    }
    Ok(())
}

fn check_sink(
    p: &Program,
    s: &Sink,
    ctx: Option<&Context>,
    job_out: &Label,
    res_out: &Label,
    trusted_control: impl FnOnce() -> bool,
) -> std::result::Result<(), CheckErr> {
    check_sink_shape(p, s)?;
    let SinkTy(dest, t, allows) = &s.ty;
    let l = t.all().join(res_out);
    let (target, private) = match dest {
        Destination::Stdout => {
            if let Some(c) = ctx
                && (!l.tags.is_empty() || !c.approvals.is_empty() || !job_out.tags.is_empty())
                && !c.export_enabled
            {
                return Err(CheckErr::ExportDenied);
            }
            return Ok(());
        }
        Destination::File(path, private, sanitize) => {
            if delimited(path) && !*sanitize {
                let axis_trust = t.axes().trust;
                let mut text = t
                    .fields
                    .iter()
                    .filter(|f| f.ty.base == Base::Text)
                    .peekable();
                if text.peek().is_some() {
                    if text.any(|f| f.label.trust.max(axis_trust) == Trust::Untrusted) {
                        return Err(CheckErr::UntrustedText);
                    }
                    if !trusted_control() {
                        return Err(CheckErr::UntrustedControl);
                    }
                }
            }
            (Target::File(path.clone()), *private)
        }
        Destination::DbUpsert(db, table, keys) => {
            if !t.grain.covers(keys) {
                return Err(CheckErr::UpsertGrain);
            }
            (Target::Db(db.clone(), table.clone()), true)
        }
    };
    if !l.within(allows) {
        return Err(CheckErr::SinkAllows);
    }
    if !l.tags.is_empty() && !private {
        return Err(CheckErr::PrivateRequired);
    }
    if let Some(c) = ctx {
        if !c
            .grants
            .iter()
            .any(|g| matches!(g,Grant::AllowWrite(x,tags) if *x==target&&l.within(tags)))
        {
            return Err(CheckErr::WriteDenied);
        }
        if (!l.tags.is_empty() || !c.approvals.is_empty() || !job_out.tags.is_empty())
            && (!c.export_enabled
                || (!l.tags.is_empty() && !private)
                || !c
                    .grants
                    .iter()
                    .any(|g| matches!(g,Grant::AllowExport(x,tags) if *x==target&&l.within(tags))))
        {
            return Err(CheckErr::ExportDenied);
        }
    }
    Ok(())
}

pub fn sink_cleared_tags(p: &Program, ctx: Option<&Context>, plan: usize) -> TagSet {
    let Some(c) = ctx else {
        return vec![];
    };
    let anc = fixtures::plan_ancestors(p, plan);
    let mut tags: TagSet = c
        .approvals
        .iter()
        .filter(|(idx, reason, _)| {
            anc.contains(idx)
                && p.plans
                    .get(*idx)
                    .and_then(|q| release::release_point(&q.1))
                    .is_some_and(|(_, expected)| expected == reason.as_str())
        })
        .flat_map(|(_, _, ts)| ts.iter())
        .filter(|t| t.as_str() != "secret")
        .cloned()
        .collect();
    tags.sort();
    tags.dedup();
    tags
}

pub fn sink_residual_outcome(p: &Program, ctx: Option<&Context>, plan: usize) -> Label {
    let outcome = job_outcome(p);
    let cleared = sink_cleared_tags(p, ctx, plan);
    Label {
        tags: outcome
            .tags
            .into_iter()
            .filter(|t| !cleared.contains(t))
            .collect(),
        trust: outcome.trust,
    }
}

pub fn job_outcome(p: &Program) -> Label {
    let mut l = p.plans.iter().fold(
        p.sources
            .iter()
            .fold(bottom(), |l, x| l.join(&x.ty.1.outcome)),
        |l, x| l.join(&x.0.outcome),
    );
    for s in &p.sinks {
        if matches!(s.ty.0, Destination::DbUpsert(..)) {
            l = l.join(&s.ty.1.all());
        }
    }
    for t in &p.tests {
        let needed = fixtures::reachable(p, t);
        for s in &p.sinks {
            if needed.contains(&s.plan) {
                l = l.join(&s.ty.1.all());
            }
        }
        for a in &t.2 {
            match a {
                Assertion::Assert(e) => l = l.join(&e.label).join(&e.failure),
                Assertion::Equal(j, _) => {
                    if let Some(q) = p.plans.get(*j) {
                        l = l.join(&q.0.all());
                    }
                }
            }
        }
    }
    l
}
