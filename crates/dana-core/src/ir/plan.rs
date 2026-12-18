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
        require(a.field(k)?.ty.base == b.field(k)?.ty.base)?
    }
    let shift = grain::next_stream(a);
    let mut t = a.clone();
    t.axes_to(d.clone());
    t.outcome = a.outcome.join(&b.outcome);
    if matches!(kind, Kind::Semi | Kind::Anti) {
        grain::canonicalize_streams(&mut t.fields);
        return Ok(t);
    }
    let (left, right) = (a.grain.covers(n), b.grain.covers(n));
    require(match kind {
        Kind::One | Kind::LeftOne => left && right,
        Kind::Many | Kind::LeftMany => left,
        _ => right,
    })?;
    for f in &mut t.fields {
        if !right {
            f.grain.fan()
        }
        if n.contains(&f.name) {
            let g = b.field(&f.name)?;
            f.label = f.label.join(&g.label);
            let shifted = grain::shift_origins(&g.grain, shift);
            f.grain.merge(&shifted);
            if !left {
                f.grain.fan()
            }
        }
    }
    for g in &b.fields {
        if n.contains(&g.name) {
            continue;
        }
        require(a.field(&g.name).is_err())?;
        let mut f = g.clone();
        f.grain = grain::shift_origins(&f.grain, shift);
        if !left {
            f.grain.fan()
        }
        if kind.outer() {
            f.ty.nullable = true;
            f.label = f.label.join(&d)
        }
        t.fields.push(f)
    }
    grain::canonicalize_streams(&mut t.fields);
    let mut keys = vec![];
    if right {
        keys.extend_from_slice(&a.grain.keys)
    }
    if left && !kind.outer() {
        keys.extend_from_slice(&b.grain.keys)
    }
    for l in &a.grain.keys {
        for r in &b.grain.keys {
            let mut k = l.clone();
            k.extend_from_slice(r);
            keys.push(k)
        }
    }
    t.grain = Grain {
        keys,
        singleton: (a.grain.singleton && right) || (!kind.outer() && b.grain.singleton && left),
    };
    Ok(t)
}

pub fn infer(p: &Program, i: usize, op: &Op) -> Parsed<TableTy> {
    infer_with(p, i, op, None)
}
pub fn infer_with(p: &Program, i: usize, op: &Op, ctx: Option<&Context>) -> Parsed<TableTy> {
    infer_detailed(p, i, op, ctx).map_err(CheckErr::code)
}
pub(crate) fn infer_detailed(
    p: &Program,
    i: usize,
    op: &Op,
    ctx: Option<&Context>,
) -> std::result::Result<TableTy, CheckErr> {
    let get = |j: usize| {
        p.plans
            .get(..i)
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
            let s = &p.sources.get(*j).ok_or(Code::Invalid)?.ty;
            match arm {
                Arm::Ok => s.1.clone(),
                Arm::Bad => s.2.clone().ok_or(Code::Invalid)?,
            }
        }
        Op::Window(j, n, o, w) => {
            let reads = grain::read_ancestors(p, i, *j);
            reshape::window(get(*j)?, i, &reads, n, o, w)?
        }
        Op::Wider(j, n, v, c) => reshape::wider(get(*j)?, n, v, c)?,
        Op::Longer(j, c, n, v) => {
            let reads = grain::read_ancestors(p, i, *j);
            reshape::longer(get(*j)?, i, &reads, c, n, v)?
        }
        Op::Summarize(j, ns, aggs) => {
            let reads = grain::read_ancestors(p, i, *j);
            aggregate::summary(get(*j)?, *j, &reads, ns, aggs)?
        }
        Op::Join(k, a, b, n) => join(*k, get(*a)?, get(*b)?, n)?,
        Op::Union(a, b) => {
            let mut t = get(*a)?.clone();
            let u = get(*b)?;
            require(t.names() == u.names())?;
            let shift = grain::next_stream(&t);
            for (f, g) in t.fields.iter_mut().zip(&u.fields) {
                require(f.ty == g.ty)?;
                f.label = f.label.join(&g.label);
                let keep_current = f.grain.risk == Risk::Current
                    && g.grain.risk == Risk::Current
                    && grain::disjoint_plans(&f.grain.origins, &g.grain.origins);
                let shifted = grain::shift_origins(&g.grain, shift);
                f.grain.merge(&shifted);
                if !keep_current {
                    f.grain.fan();
                }
                f.generation = Gen::Raw
            }
            grain::canonicalize_streams(&mut t.fields);
            t.order = t.axes().join(&u.axes());
            t.membership = t.membership.join(&u.membership);
            t.outcome = t.outcome.join(&u.outcome);
            t.grain = Grain {
                keys: vec![],
                singleton: false,
            };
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
            check_expr(e, &t.fields)?;
            require(e.ty == ScalarTy::required(Base::Bool))?;
            t.outcome = t.outcome.join(&e.failure);
            t.membership = t.membership.join(&e.label);
            t.order = t.axes()
        }
        Op::Select(_, ns) | Op::Drop(_, ns) | Op::Redact(_, ns) => {
            require(!ns.is_empty())?;
            t.labels(ns)?;
            match op {
                Op::Select(..) => {
                    t.fields = ns
                        .iter()
                        .map(|n| t.field(n).cloned())
                        .collect::<Parsed<_>>()?
                }
                Op::Drop(..) => t.fields.retain(|f| !ns.contains(&f.name)),
                Op::Redact(j, _) => {
                    let reads = grain::read_ancestors(p, i, *j);
                    let fresh_origins = grain::table_origins(&t, &reads, i);
                    for f in &mut t.fields {
                        if ns.contains(&f.name) {
                            *f = Field {
                                name: f.name.clone(),
                                ty: ScalarTy::required(Base::Text),
                                label: bottom(),
                                grain: ColGrain {
                                    risk: Risk::Current,
                                    origins: fresh_origins.clone(),
                                },
                                generation: Gen::Raw,
                            }
                        }
                    }
                }
                _ => (),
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
            for k in &mut t.grain.keys {
                for n in k {
                    rename(n)
                }
            }
            for f in &mut t.fields {
                rename(&mut f.name);
                for o in &mut f.grain.origins {
                    for n in &mut o.determinant {
                        rename(n)
                    }
                }
                f.grain.origins.sort_by_cached_key(Wire::render);
                f.grain.origins.dedup()
            }
        }
        Op::Derive(j, assign) => {
            require(!assign.is_empty())?;
            let original = get(*j)?;
            let reads = grain::read_ancestors(p, i, *j);
            let fresh_origins = grain::table_origins(original, &reads, i);
            let mut intact = original.names();
            for (pos, (n, e)) in assign.iter().enumerate() {
                require(!assign[..pos].iter().any(|x| x.0 == *n))?;
                check_expr(e, &original.fields)?;
                t.outcome = t.outcome.join(&e.failure);
                if matches!(&e.term,Term::Field(x) if x==n) {
                    continue;
                }
                intact.retain(|x| x != n);
                let generation = match e.term {
                    Term::Bucket(..) => Gen::Bucketed,
                    Term::Round(..) => Gen::Rounded,
                    Term::Un(Unary::Coarsen, _) => Gen::Coarsened,
                    _ => Gen::Raw,
                };
                let mut g = e.grain.clone();
                if g.origins.is_empty() {
                    g.origins = fresh_origins.clone();
                }
                let f = Field {
                    name: n.clone(),
                    ty: e.ty,
                    label: e.label.clone(),
                    grain: g,
                    generation,
                };
                if let Some(old) = t.fields.iter_mut().find(|x| x.name == *n) {
                    *old = f
                } else {
                    t.fields.push(f)
                }
            }
            grain::retain(&mut t, &intact)
        }
        Op::Sort(_, orders) => {
            require(!orders.is_empty())?;
            t.order = t
                .axes()
                .join(&t.labels(&orders.iter().map(|o| o.name().clone()).collect::<Vec<_>>())?)
        }
        Op::Limit(_, n) => {
            t.axes_to(t.axes());
            t.grain.singleton |= *n <= 1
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
                for f in &mut t.fields {
                    if f.grain.risk == Risk::FannedOut && grain::recoverable(p, *j, &f.name, &ns) {
                        f.grain.risk = Risk::Current
                    }
                }
            }
            t.grain.keys.push(ns)
        }
        _ => (),
    }
    require(!t.fields.is_empty() && t.fields.iter().all(|f| identifier(&f.name)))?;
    t.labels(&t.names())?;
    t.grain.normalize();
    Ok(t)
}
