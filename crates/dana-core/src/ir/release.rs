#![forbid(unsafe_code)]
use super::{check::*, *};

pub(crate) fn is_certified_person_id<'a>(p: &'a Program, mut i: usize, mut n: &'a str) -> bool {
    for _ in 0..p.plans.len() {
        let Some(plan) = p.plans.get(i) else {
            return false;
        };
        match &plan.1 {
            Op::Read(j, Arm::Ok) => {
                return p.sources.get(*j).is_some_and(|s| {
                    s.columns
                        .iter()
                        .any(|c| c.name == n && c.person && !c.ty.nullable)
                });
            }
            Op::Rename(j, pairs) => {
                if let Some((_, old)) = pairs.iter().find(|x| x.0 == n) {
                    n = old;
                } else if pairs.iter().any(|x| x.1 == n) {
                    return false;
                }
                i = *j;
            }
            Op::Derive(j, assign) => {
                if let Some((_, e)) = assign.iter().find(|x| x.0 == n) {
                    let Term::Field(old) = &e.term else {
                        return false;
                    };
                    n = old;
                }
                i = *j;
            }
            Op::Select(j, ns) => {
                if !ns.iter().any(|x| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Drop(j, ns) => {
                if ns.iter().any(|x| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Window(j, _, _, ws) => {
                if ws.iter().any(|(x, _)| x == n) {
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
                if ns.iter().any(|x| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Pseudonymize(j, x, ..) => {
                if x == n {
                    return false;
                }
                i = *j;
            }
            Op::Summarize(j, ns, _) => {
                if ns.iter().any(|x| x == n) {
                    i = *j;
                } else {
                    return false;
                }
            }
            Op::Join(k, a, b, _) => {
                if p.plans.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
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
fn decimal_col(p: &Program, fuel: usize, i: usize, n: &str) -> bool {
    if fuel == 0 {
        return false;
    }
    let Some(plan) = p.plans.get(i) else {
        return false;
    };
    match &plan.1 {
        Op::Read(j, Arm::Ok) => p.sources.get(*j).is_some_and(|s| {
            s.columns
                .iter()
                .any(|c| c.name == n && c.ty.base == Base::Decimal)
        }),
        Op::Derive(j, xs) => {
            if let Some((_, e)) = xs.iter().find(|x| x.0 == n) {
                decimal_expr(p, fuel - 1, *j, e)
            } else {
                decimal_col(p, fuel - 1, *j, n)
            }
        }
        Op::Rename(j, pairs) => {
            if let Some((_, old)) = pairs.iter().find(|x| x.0 == n) {
                decimal_col(p, fuel - 1, *j, old)
            } else if pairs.iter().any(|x| x.1 == n) {
                false
            } else {
                decimal_col(p, fuel - 1, *j, n)
            }
        }
        Op::Select(j, ns) => ns.iter().any(|x| x == n) && decimal_col(p, fuel - 1, *j, n),
        Op::Drop(j, ns) | Op::Redact(j, ns) => {
            !ns.iter().any(|x| x == n) && decimal_col(p, fuel - 1, *j, n)
        }
        Op::Window(j, _, _, ws) => {
            !ws.iter().any(|(x, _)| x == n) && decimal_col(p, fuel - 1, *j, n)
        }
        Op::Pseudonymize(j, x, ..) => x != n && decimal_col(p, fuel - 1, *j, n),
        Op::Join(_, a, b, _) => {
            if p.plans.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
                decimal_col(p, fuel - 1, *a, n)
            } else {
                decimal_col(p, fuel - 1, *b, n)
            }
        }
        Op::Union(a, b) => decimal_col(p, fuel - 1, *a, n) && decimal_col(p, fuel - 1, *b, n),
        Op::Summarize(j, ns, aggs) => {
            if ns.iter().any(|x| x == n) {
                decimal_col(p, fuel - 1, *j, n)
            } else if let Some((_, agg)) = aggs.iter().find(|x| x.0 == n) {
                agg.arg().is_some_and(|e| decimal_expr(p, fuel - 1, *j, e))
            } else {
                false
            }
        }
        Op::Where(j, _)
        | Op::Sort(j, _)
        | Op::Limit(j, _)
        | Op::Distinct(j)
        | Op::Dedupe(j, _)
        | Op::Shuffle(j)
        | Op::Declassify(j, ..) => decimal_col(p, fuel - 1, *j, n),
        _ => false,
    }
}

fn decimal_expr(p: &Program, fuel: usize, i: usize, e: &Expr) -> bool {
    match &e.term {
        Term::Field(n) => decimal_col(p, fuel, i, n),
        Term::Un(Unary::Neg, x) | Term::Round(x, _) => decimal_expr(p, fuel, i, x),
        _ => false,
    }
}

fn generalized<'a>(p: &'a Program, mut i: usize, mut n: &'a str) -> bool {
    for _ in 0..p.plans.len() {
        let Some(plan) = p.plans.get(i) else {
            return false;
        };
        let op = &plan.1;
        match op {
            Op::Derive(j, xs) => {
                if let Some((_, e)) = xs.iter().find(|x| x.0 == n) {
                    match &e.term {
                        Term::Bucket(_, w) => return *w > 1,
                        Term::Round(x, scale) => {
                            return *scale < 18 && decimal_expr(p, p.plans.len(), *j, x);
                        }
                        Term::Un(Unary::Coarsen, _) => return true,
                        Term::Field(old) if old == n => (),
                        _ => return false,
                    }
                }
                i = *j;
            }
            Op::Rename(j, pairs) => {
                if let Some((_, old)) = pairs.iter().find(|x| x.0 == n) {
                    n = old;
                } else if pairs.iter().any(|x| x.1 == n) {
                    return false;
                }
                i = *j;
            }
            Op::Select(j, ns) => {
                if !ns.iter().any(|x| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Drop(j, ns) | Op::Redact(j, ns) => {
                if ns.iter().any(|x| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Window(j, _, _, ws) => {
                if ws.iter().any(|(x, _)| x == n) {
                    return false;
                }
                i = *j;
            }
            Op::Pseudonymize(j, x, ..) => {
                if x == n {
                    return false;
                }
                i = *j;
            }
            Op::Join(_, a, b, _) => {
                i = if p.plans.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
                    *a
                } else {
                    *b
                }
            }
            _ => match op.parents().as_slice() {
                [j] => i = *j,
                _ => return false,
            },
        }
    }
    false
}

pub(crate) fn release_point(op: &Op) -> Option<(usize, &str)> {
    match op {
        Op::Groups(j, ..) | Op::Cells(j, ..) => Some((*j, "suppression")),
        Op::Shuffle(j) => Some((*j, "shuffle")),
        Op::Pseudonymize(j, ..) => Some((*j, "pseudonymize")),
        Op::Declassify(j, _, reason) => Some((*j, reason.as_str())),
        _ => None,
    }
}

fn clear(l: &mut Label, tags: &[String]) {
    l.tags.retain(|n| !tags.contains(n))
}
fn transfer_declassify(
    reason: &str,
    ctx: Option<&Context>,
    tags: &[String],
    t: &mut TableTy,
    n: &str,
) -> std::result::Result<Label, CheckErr> {
    if reason.trim().is_empty() {
        return Err(Code::Denied.into());
    }
    if let Some(c) = ctx {
        if c.forbid_manual {
            return Err(CheckErr::ManualDeclassifyForbidden);
        }
        if tags.is_empty() {
            return Err(Code::Denied.into());
        }
    }
    let f = t
        .fields
        .iter_mut()
        .find(|f| f.name == n)
        .ok_or(Code::Invalid)?;
    let eligible = f.label.clone();
    clear(&mut f.label, tags);
    Ok(eligible)
}

fn transfer_pseudonymize(
    ctx: Option<&Context>,
    tags: &[String],
    t: &mut TableTy,
    n: &str,
    key: &str,
    version: usize,
) -> std::result::Result<Label, CheckErr> {
    require(version > 0)?;
    if ctx.is_some_and(|c| !c.grants.contains(&Grant::AllowSecret(key.to_owned()))) {
        return Err(CheckErr::MissingSecret);
    }
    if tags.iter().any(|x| x != "pii") {
        return Err(Code::Denied.into());
    }
    let f = t
        .fields
        .iter_mut()
        .find(|f| f.name == n)
        .ok_or(Code::Invalid)?;
    require(!f.ty.nullable && matches!(f.ty.base, Base::Text | Base::Bytes | Base::Int))?;
    let eligible = f.label.clone();
    clear(&mut f.label, tags);
    f.ty = ScalarTy::required(Base::Text);
    f.generation = Gen::Raw;
    let names = t.names().into_iter().filter(|x| x != n).collect::<Vec<_>>();
    grain::retain(t, &names);
    Ok(eligible)
}

fn transfer_suppression(
    p: &Program,
    j: usize,
    op: &Op,
    ctx: Option<&Context>,
    tags: &[String],
    coarser: &[String],
    t: &mut TableTy,
) -> std::result::Result<Label, CheckErr> {
    let (Op::Groups(_, k, id, _) | Op::Cells(_, k, id, _)) = op else {
        return Err(Code::Invalid.into());
    };
    let Op::Summarize(base, ns, aggs) = &p.plans[j].1 else {
        return Err(Code::Invalid.into());
    };
    let input = &p.plans.get(*base).ok_or(Code::Invalid)?.0;
    if *k < ctx.map_or(5, |c| c.minimum) {
        return Err(CheckErr::SuppressionMinimum(*k));
    }
    require(!input.field(id)?.ty.nullable && is_certified_person_id(p, *base, id))?;
    let d = t.all().join(&input.all());
    let drop = matches!(op, Op::Groups(_, _, _, Mode::Drop));
    let cols = if let Op::Cells(_, _, _, cols) = op {
        require(!cols.is_empty() && cols.iter().all(|n| aggs.iter().any(|a| a.0 == *n)))?;
        t.labels(cols)?;
        Some(cols)
    } else {
        None
    };
    let mut eligible = bottom();
    for n in coarser {
        if cols.is_some()
            || !ns.contains(n)
            || t.field(n)?.generation == Gen::Raw
            || !generalized(p, *base, n)
        {
            return Err(Code::Denied.into());
        }
        let f = t
            .fields
            .iter_mut()
            .find(|f| f.name == *n)
            .ok_or(Code::Invalid)?;
        eligible = eligible.join(&f.label);
        clear(&mut f.label, tags);
    }
    for (f, (n, a)) in t.fields[ns.len()..].iter_mut().zip(aggs) {
        if cols.is_some_and(|cs| !cs.contains(n)) {
            continue;
        }
        if !drop {
            f.ty.nullable = true;
            f.label = f.label.join(&d);
        }
        if a.blending() {
            eligible = eligible.join(&f.label);
            clear(&mut f.label, tags);
        }
    }
    if drop {
        t.membership = t.membership.join(&d);
        t.order = t.order.join(&d);
        if ns.iter().all(|n| {
            t.field(n)
                .is_ok_and(|f| !f.label.tags.iter().any(|x| tags.contains(x)))
        }) {
            eligible = eligible.join(&t.membership);
            clear(&mut t.membership, tags);
        }
    }
    Ok(eligible)
}

pub fn transfer(
    p: &Program,
    i: usize,
    op: &Op,
    ctx: Option<&Context>,
) -> std::result::Result<TableTy, CheckErr> {
    let Some((j, reason)) = release_point(op) else {
        return Err(Code::Invalid.into());
    };
    require(j < i)?;
    let mut t = p.plans[j].0.clone();
    let approval = ctx.and_then(|c| c.approvals.iter().find(|a| a.0 == i));
    let tags = if let Some((_, r, ts)) = approval {
        if r != reason || ts.is_empty() || ts.iter().any(|n| n == "secret") {
            return Err(Code::Denied.into());
        }
        ts.as_slice()
    } else {
        &[]
    };
    let coarser = ctx
        .and_then(|c| c.coarser.iter().find(|a| a.0 == i))
        .map_or(&[][..], |x| x.1.as_slice());
    if !coarser.is_empty() && (!matches!(op, Op::Groups(..) | Op::Cells(..)) || tags.is_empty()) {
        return Err(Code::Denied.into());
    }
    let eligible = match op {
        Op::Shuffle(_) => {
            let eligible = t.order.clone();
            clear(&mut t.order, tags);
            eligible
        }
        Op::Declassify(_, n, _) => transfer_declassify(reason, ctx, tags, &mut t, n)?,
        Op::Pseudonymize(_, n, key, version) => {
            transfer_pseudonymize(ctx, tags, &mut t, n, key, *version)?
        }
        Op::Groups(..) | Op::Cells(..) => {
            transfer_suppression(p, j, op, ctx, tags, coarser, &mut t)?
        }
        _ => return Err(Code::Invalid.into()),
    };
    if tags.iter().any(|n| !eligible.tags.contains(n)) {
        return Err(Code::Denied.into());
    }
    Ok(t)
}
