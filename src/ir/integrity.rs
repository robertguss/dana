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
            Step::Visit(e) => match &e.4 {
                Term::Lit(_) | Term::Field(_) => results.push((false, Trust::Trusted)),
                Term::If(c, a, b) => {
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
                let out = match &e.4 {
                    Term::If(c, ..) => {
                        let [(cc, tc), (ca, ta), (cb, tb)] = [args[0], args[1], args[2]];
                        let may = ca || cb;
                        let tr = tc
                            .max(ta)
                            .max(tb)
                            .max(if may { c.1.1 } else { Trust::Trusted });
                        (cc || may, tr)
                    }
                    Term::Un(op, x) => {
                        let (cx, tx) = args[0];
                        if *op == Unary::Neg && e.0.0 == Base::Int {
                            (true, tx.max(x.1.1))
                        } else {
                            (cx, tx)
                        }
                    }
                    Term::Bucket(x, _) | Term::Round(x, _) => (true, args[0].1.max(x.1.1)),
                    Term::Bin(op, x, y) => {
                        let [(cx, tx), (cy, ty)] = [args[0], args[1]];
                        if matches!(op, Binary::Add | Binary::Sub | Binary::Mul | Binary::Div) {
                            (true, tx.max(ty).max(x.1.1).max(y.1.1))
                        } else if matches!(op, Binary::And | Binary::Or | Binary::Default) {
                            (
                                cx || cy,
                                tx.max(ty).max(if cy { x.1.1 } else { Trust::Trusted }),
                            )
                        } else {
                            (cx || cy, tx.max(ty))
                        }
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
    x.is_ok_and(|l| l.1 == Trust::Trusted)
}

fn source_control_trusted(s: &Source) -> bool {
    let t = &s.1.1;
    match &s.1.0 {
        Adapter::Db(..) => {
            t.axes().1 == Trust::Trusted
                && s.3.iter().all(|k| label_trusted(t.labels(k)))
                && s.2.iter().all(|c| {
                    c.6.as_ref()
                        .is_none_or(|e| e.1.1 == Trust::Trusted && e.2.1 == Trust::Trusted)
                })
        }
        _ => t.axes().1 == Trust::Trusted,
    }
}

fn plan_control_trusted(p: &Program, q: &Plan) -> bool {
    let expr_ok = |t: &TableTy, e: &Expr| {
        let (c, tr) = expr_unvalidated_fail(e);
        !c || (t.axes().1 == Trust::Trusted && tr == Trust::Trusted)
    };
    match &q.1 {
        Op::Where(j, e) => p.2.get(*j).is_some_and(|prev| expr_ok(&prev.0, e)),
        Op::Derive(j, xs) => {
            p.2.get(*j)
                .is_some_and(|prev| xs.iter().all(|(_, e)| expr_ok(&prev.0, e)))
        }
        Op::Summarize(j, ns, aggs) => p.2.get(*j).is_some_and(|prev| {
            aggs.iter().all(|(_, a)| match a {
                Agg::Min(e) | Agg::Max(e) => expr_ok(&prev.0, e),
                _ => {
                    prev.0.axes().1 == Trust::Trusted
                        && label_trusted(prev.0.labels(ns))
                        && a.arg().is_none_or(|e| {
                            e.1.1 == Trust::Trusted && expr_unvalidated_fail(e).1 == Trust::Trusted
                        })
                }
            })
        }),
        Op::Window(j, ns, os, ws) => p.2.get(*j).is_some_and(|prev| {
            let order_names: Vec<String> = os.iter().map(|o| o.name().clone()).collect();
            ws.iter().all(|(_, w)| match w {
                Win::Lag(e) | Win::Lead(e) => expr_ok(&prev.0, e),
                _ => {
                    prev.0.axes().1 == Trust::Trusted
                        && label_trusted(prev.0.labels(ns))
                        && label_trusted(prev.0.labels(&order_names))
                        && w.arg().is_none_or(|e| {
                            e.1.1 == Trust::Trusted && expr_unvalidated_fail(e).1 == Trust::Trusted
                        })
                }
            })
        }),
        Op::Wider(j, n, v, _) => p.2.get(*j).is_some_and(|prev| {
            let kept: Vec<String> = prev
                .0
                .names()
                .into_iter()
                .filter(|x| x != n && x != v)
                .collect();
            prev.0.axes().1 == Trust::Trusted
                && label_trusted(prev.0.labels(&kept))
                && prev.0.field(n).is_ok_and(|f| f.2.1 == Trust::Trusted)
        }),
        Op::Shuffle(j) => {
            p.2.get(*j)
                .is_some_and(|prev| prev.0.axes().1 == Trust::Trusted)
        }
        Op::Pseudonymize(j, n, _, _) => p.2.get(*j).is_some_and(|prev| {
            prev.0.axes().1 == Trust::Trusted
                && prev.0.field(n).is_ok_and(|f| f.2.1 == Trust::Trusted)
        }),
        _ => true,
    }
}

fn sink_control_trusted(s: &Sink) -> bool {
    match &s.1.0 {
        Destination::DbUpsert(_, _, keys) => {
            s.1.1.axes().1 == Trust::Trusted && label_trusted(s.1.1.labels(keys))
        }
        _ => true,
    }
}

fn control_trusted(p: &Program) -> bool {
    p.1.iter().all(source_control_trusted)
        && p.2.iter().all(|q| plan_control_trusted(p, q))
        && p.3.iter().all(sink_control_trusted)
}

pub fn check_sink_shape(p: &Program, s: &Sink) -> Parsed<()> {
    let Sink(name, SinkTy(dest, t, allows), j) = s;
    require(
        identifier(name)
            && p.2.get(*j).is_some_and(|q| q.0 == *t)
            && allows.iter().all(|n| p.0.contains(n)),
    )?;
    match dest {
        Destination::Stdout => require(allows.is_empty()),
        Destination::File(path, _, sanitize) => require(
            !path.is_empty()
                && !path.starts_with('/')
                && !path.split('/').any(|n| matches!(n, "" | "." | ".."))
                && (!sanitize || delimited(path)),
        ),
        Destination::DbUpsert(_, _, keys) => {
            require(!keys.is_empty())?;
            t.labels(keys)?;
            for n in keys {
                require(!t.field(n)?.1.1)?
            }
            Ok(())
        }
    }
}

pub fn sink(p: &Program, s: &Sink, ctx: Option<&Context>) -> Parsed<()> {
    check_sink_shape(p, s)?;
    let Sink(_, SinkTy(dest, t, allows), _) = s;
    let outcome = job_outcome(p);
    let l = t.all().join(&outcome);
    let (target, private) = match dest {
        Destination::Stdout => return Ok(()),
        Destination::File(path, private, sanitize) => {
            if delimited(path)
                && !*sanitize
                && t.0.iter().any(|f| {
                    f.1.0 == Base::Text
                        && (f.2.join(&t.axes()).1 == Trust::Untrusted || !control_trusted(p))
                })
            {
                return Err(Code::Denied);
            }
            (Target::File(path.clone()), *private)
        }
        Destination::DbUpsert(db, table, _) => (Target::Db(db.clone(), table.clone()), true),
    };
    if !l.within(allows) || !l.0.is_empty() && !private {
        return Err(Code::Denied);
    }
    if let Some(c) = ctx {
        if !c
            .3
            .iter()
            .any(|g| matches!(g,Grant::AllowWrite(x,tags) if *x==target&&l.within(tags)))
        {
            return Err(Code::Denied);
        }
        if (!l.0.is_empty() || !c.4.is_empty())
            && (!c.2
                || !private
                || !c
                    .3
                    .iter()
                    .any(|g| matches!(g,Grant::AllowExport(x,tags) if *x==target&&l.within(tags))))
        {
            return Err(Code::Denied);
        }
    }
    Ok(())
}

pub fn job_outcome(p: &Program) -> Label {
    let mut l = p.2.iter().fold(
        p.1.iter().fold(bottom(), |l, x| l.join(&x.1.1.4)),
        |l, x| l.join(&x.0.4),
    );
    for s in &p.3 {
        if matches!(s.1.0, Destination::DbUpsert(..)) {
            l = l.join(&s.1.1.all());
        }
    }
    for t in &p.4 {
        let needed = fixtures::reachable(p, t);
        for s in &p.3 {
            if needed.contains(&s.2) {
                l = l.join(&s.1.1.all());
            }
        }
        for a in &t.2 {
            match a {
                Assertion::Assert(e) => l = l.join(&e.1).join(&e.2),
                Assertion::Equal(j, _) => {
                    if let Some(q) = p.2.get(*j) {
                        l = l.join(&q.0.all());
                    }
                }
            }
        }
    }
    l
}
