#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};

fn join(kind: Kind, a: &TableTy, b: &TableTy, n: &[String]) -> Parsed<TableTy> {
    require(!n.is_empty())?;
    let d = a
        .axes()
        .join(&b.axes())
        .join(&a.labels(n)?)
        .join(&b.labels(n)?);
    for k in n {
        require(a.field(k)?.1 == b.field(k)?.1)?
    }
    let mut t = a.clone();
    t.axes_to(d.clone());
    t.4 = a.4.join(&b.4);
    if matches!(kind, Kind::Semi | Kind::Anti) {
        return Ok(t);
    }
    let (left, right) = (a.3.covers(n), b.3.covers(n));
    require(match kind {
        Kind::One | Kind::LeftOne => left && right,
        Kind::Many | Kind::LeftMany => left,
        _ => right,
    })?;
    for f in &mut t.0 {
        if !right {
            f.3.fan()
        }
        if n.contains(&f.0) {
            let g = b.field(&f.0)?;
            f.2 = f.2.join(&g.2);
            f.3.merge(&g.3);
            if !left {
                f.3.fan()
            }
        }
    }
    for g in &b.0 {
        if n.contains(&g.0) {
            continue;
        }
        require(a.field(&g.0).is_err())?;
        let mut f = g.clone();
        if !left {
            f.3.fan()
        }
        if kind.outer() {
            f.1.1 = true;
            f.2 = f.2.join(&d)
        }
        t.0.push(f)
    }
    let mut keys = vec![];
    if right {
        keys.extend_from_slice(&a.3.0)
    }
    if left && !kind.outer() {
        keys.extend_from_slice(&b.3.0)
    }
    for l in &a.3.0 {
        for r in &b.3.0 {
            let mut k = l.clone();
            k.extend_from_slice(r);
            keys.push(k)
        }
    }
    t.3 = Grain(keys, (a.3.1 && right) || (!kind.outer() && b.3.1 && left));
    Ok(t)
}

pub fn infer(p: &Program, i: usize, op: &Op) -> Parsed<TableTy> {
    infer_with(p, i, op, None)
}
pub fn infer_with(p: &Program, i: usize, op: &Op, ctx: Option<&Context>) -> Parsed<TableTy> {
    let get = |j: usize| {
        p.2.get(..i)
            .and_then(|xs| xs.get(j))
            .map(|q| &q.0)
            .ok_or(Code::Invalid)
    };
    let mut t = match op {
        Op::Groups(..)
        | Op::Cells(..)
        | Op::Pseudonymize(..)
        | Op::Declassify(..)
        | Op::Shuffle(_) => return release::transfer(p, i, op, ctx),
        Op::Read(j, arm) => {
            let s = &p.1.get(*j).ok_or(Code::Invalid)?.1;
            match arm {
                Arm::Ok => s.1.clone(),
                Arm::Bad => s.2.clone().ok_or(Code::Invalid)?,
            }
        }
        Op::Window(j, n, o, w) => reshape::window(get(*j)?, i, n, o, w)?,
        Op::Wider(j, n, v, c) => reshape::wider(get(*j)?, n, v, c)?,
        Op::Longer(j, c, n, v) => reshape::longer(get(*j)?, i, c, n, v)?,
        Op::Summarize(j, ns, aggs) => aggregate::summary(get(*j)?, *j, ns, aggs)?,
        Op::Join(k, a, b, n) => join(*k, get(*a)?, get(*b)?, n)?,
        Op::Union(a, b) => {
            let mut t = get(*a)?.clone();
            let u = get(*b)?;
            require(t.names() == u.names())?;
            for (f, g) in t.0.iter_mut().zip(&u.0) {
                require(f.1 == g.1)?;
                f.2 = f.2.join(&g.2);
                f.3.merge(&g.3);
                f.3.fan();
                f.4 = Gen::Raw
            }
            t.2 = t.axes().join(&u.axes());
            t.1 = t.1.join(&u.1);
            t.4 = t.4.join(&u.4);
            t.3 = Grain(vec![], false);
            t
        }
        Op::Where(j, _)
        | Op::Select(j, _)
        | Op::Drop(j, _)
        | Op::Rename(j, _)
        | Op::Derive(j, _)
        | Op::Sort(j, _)
        | Op::Limit(j, _)
        | Op::Distinct(j)
        | Op::Dedupe(j, _)
        | Op::Redact(j, _) => get(*j)?.clone(),
    };
    match op {
        Op::Where(_, e) => {
            check_expr(e, &t.0)?;
            require(e.0 == ScalarTy(Base::Bool, false))?;
            t.4 = t.4.join(&e.2);
            t.1 = t.1.join(&e.1);
            t.2 = t.axes()
        }
        Op::Select(_, ns) | Op::Drop(_, ns) | Op::Redact(_, ns) => {
            require(!ns.is_empty())?;
            t.labels(ns)?;
            match op {
                Op::Select(..) => {
                    t.0 = ns
                        .iter()
                        .map(|n| t.field(n).cloned())
                        .collect::<Parsed<_>>()?
                }
                Op::Drop(..) => t.0.retain(|f| !ns.contains(&f.0)),
                _ => {
                    for f in &mut t.0 {
                        if ns.contains(&f.0) {
                            *f = Field(
                                f.0.clone(),
                                ScalarTy(Base::Text, false),
                                bottom(),
                                ColGrain(Risk::Current, vec![Origin(i, vec![])]),
                                Gen::Raw,
                            )
                        }
                    }
                }
            }
            let names = t
                .names()
                .into_iter()
                .filter(|n| !matches!(op, Op::Redact(..)) || !ns.contains(n))
                .collect::<Vec<_>>();
            grain::retain(&mut t, &names)
        }
        Op::Rename(_, pairs) => {
            require(!pairs.is_empty())?;
            t.labels(&pairs.iter().map(|p| p.1.clone()).collect::<Vec<_>>())?;
            let rename = |n: &mut String| {
                if let Some((new, _)) = pairs.iter().find(|p| p.1 == *n) {
                    *n = new.clone()
                }
            };
            for k in &mut t.3.0 {
                for n in k {
                    rename(n)
                }
            }
            for f in &mut t.0 {
                rename(&mut f.0);
                for o in &mut f.3.1 {
                    for n in &mut o.1 {
                        rename(n)
                    }
                }
                f.3.1.sort_by_cached_key(Wire::render);
                f.3.1.dedup()
            }
        }
        Op::Derive(j, assign) => {
            require(!assign.is_empty())?;
            let original = get(*j)?;
            let mut intact = original.names();
            for (pos, (n, e)) in assign.iter().enumerate() {
                require(!assign[..pos].iter().any(|x| x.0 == *n))?;
                check_expr(e, &original.0)?;
                t.4 = t.4.join(&e.2);
                if matches!(&e.4,Term::Field(x) if x==n) {
                    continue;
                }
                intact.retain(|x| x != n);
                let generation = match e.4 {
                    Term::Bucket(..) => Gen::Bucketed,
                    Term::Round(..) => Gen::Rounded,
                    Term::Un(Unary::Coarsen, _) => Gen::Coarsened,
                    _ => Gen::Raw,
                };
                let mut g = e.3.clone();
                if g.1.is_empty() {
                    g.1.push(Origin(i, vec![]))
                }
                let f = Field(n.clone(), e.0, e.1.clone(), g, generation);
                if let Some(old) = t.0.iter_mut().find(|x| x.0 == *n) {
                    *old = f
                } else {
                    t.0.push(f)
                }
            }
            grain::retain(&mut t, &intact)
        }
        Op::Sort(_, orders) => {
            require(!orders.is_empty())?;
            t.2 = t
                .axes()
                .join(&t.labels(&orders.iter().map(|o| o.name().clone()).collect::<Vec<_>>())?)
        }
        Op::Limit(_, n) => {
            t.axes_to(t.axes());
            t.3.1 |= *n <= 1
        }
        Op::Distinct(_) | Op::Dedupe(..) => {
            let ns = if let Op::Dedupe(_, ns) = op {
                ns.clone()
            } else {
                t.names()
            };
            require(!ns.is_empty())?;
            t.axes_to(t.axes().join(&t.labels(&ns)?));
            if let Op::Dedupe(j, _) = op {
                for f in &mut t.0 {
                    if f.3.0 == Risk::FannedOut && grain::recoverable(p, *j, &f.0, &ns) {
                        f.3.0 = Risk::Current
                    }
                }
            }
            t.3.0.push(ns)
        }
        _ => (),
    }
    require(!t.0.is_empty() && t.0.iter().all(|f| identifier(&f.0)))?;
    t.labels(&t.names())?;
    t.3.normalize();
    Ok(t)
}
