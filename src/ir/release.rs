#![forbid(unsafe_code)]
use super::{check::*, *};

fn certified<'a>(p: &'a Program, mut i: usize, mut n: &'a str) -> bool {
    for _ in 0..p.2.len() {
        let Some(plan) = p.2.get(i) else {
            return false;
        };
        match &plan.1 {
            Op::Read(j, Arm::Ok) => {
                return p
                    .1
                    .get(*j)
                    .is_some_and(|s| s.2.iter().any(|c| c.0 == n && c.5 && !c.2.1));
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
                    let Term::Field(old) = &e.4 else {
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
            Op::Join(k, a, b, _) => {
                if p.2.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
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
    let Some(plan) = p.2.get(i) else {
        return false;
    };
    match &plan.1 {
        Op::Read(j, Arm::Ok) => {
            p.1.get(*j)
                .is_some_and(|s| s.2.iter().any(|c| c.0 == n && c.2.0 == Base::Decimal))
        }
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
            if p.2.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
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
    match &e.4 {
        Term::Field(n) => decimal_col(p, fuel, i, n),
        Term::Un(Unary::Neg, x) | Term::Round(x, _) => decimal_expr(p, fuel, i, x),
        _ => false,
    }
}

fn generalized<'a>(p: &'a Program, mut i: usize, mut n: &'a str) -> bool {
    for _ in 0..p.2.len() {
        let Some(plan) = p.2.get(i) else {
            return false;
        };
        let op = &plan.1;
        match op {
            Op::Derive(j, xs) => {
                if let Some((_, e)) = xs.iter().find(|x| x.0 == n) {
                    match &e.4 {
                        Term::Bucket(_, w) => return *w > 1,
                        Term::Round(x, scale) => {
                            return *scale < 18 && decimal_expr(p, p.2.len(), *j, x);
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
                i = if p.2.get(*a).is_some_and(|q| q.0.field(n).is_ok()) {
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

fn clear(l: &mut Label, tags: &[String]) {
    l.0.retain(|n| !tags.contains(n))
}
pub fn transfer(p: &Program, i: usize, op: &Op, ctx: Option<&Context>) -> Parsed<TableTy> {
    let (j, reason) = match op {
        Op::Groups(j, ..) | Op::Cells(j, ..) => (*j, "suppression"),
        Op::Shuffle(j) => (*j, "shuffle"),
        Op::Pseudonymize(j, ..) => (*j, "pseudonymize"),
        Op::Declassify(j, _, reason) => (*j, reason.as_str()),
        _ => return Err(Code::Invalid),
    };
    require(j < i)?;
    let mut t = p.2[j].0.clone();
    let approval = ctx.and_then(|c| c.4.iter().find(|a| a.0 == i));
    let tags = if let Some((_, r, ts)) = approval {
        if r != reason || ts.is_empty() || ts.iter().any(|n| n == "secret") {
            return Err(Code::Denied);
        }
        ts.as_slice()
    } else {
        &[]
    };
    let coarser = ctx
        .and_then(|c| c.5.iter().find(|a| a.0 == i))
        .map_or(&[][..], |x| x.1.as_slice());
    if !coarser.is_empty() && (!matches!(op, Op::Groups(..) | Op::Cells(..)) || tags.is_empty()) {
        return Err(Code::Denied);
    }
    let mut eligible = bottom();
    match op {
        Op::Shuffle(_) => {
            eligible = t.2.clone();
            clear(&mut t.2, tags)
        }
        Op::Declassify(_, n, _) => {
            if reason.trim().is_empty() || ctx.is_some_and(|c| c.1 || tags.is_empty()) {
                return Err(Code::Denied);
            }
            let f = t.0.iter_mut().find(|f| f.0 == *n).ok_or(Code::Invalid)?;
            eligible = f.2.clone();
            clear(&mut f.2, tags)
        }
        Op::Pseudonymize(_, n, key, version) => {
            require(*version > 0)?;
            if ctx.is_some_and(|c| !c.3.contains(&Grant::AllowSecret(key.clone())))
                || tags.iter().any(|x| x != "pii")
            {
                return Err(Code::Denied);
            }
            let f = t.0.iter_mut().find(|f| f.0 == *n).ok_or(Code::Invalid)?;
            require(!f.1.1 && matches!(f.1.0, Base::Text | Base::Bytes | Base::Int))?;
            eligible = f.2.clone();
            clear(&mut f.2, tags);
            f.1 = ScalarTy(Base::Text, false);
            f.4 = Gen::Raw;
            let names = t.names().into_iter().filter(|x| x != n).collect::<Vec<_>>();
            grain::retain(&mut t, &names)
        }
        Op::Groups(_, k, id, _) | Op::Cells(_, k, id, _) => {
            let Op::Summarize(base, ns, aggs) = &p.2[j].1 else {
                return Err(Code::Invalid);
            };
            let input = &p.2[*base].0;
            require(
                *k >= ctx.map_or(5, |c| c.0) && !input.field(id)?.1.1 && certified(p, *base, id),
            )?;
            let d = t.all().join(&input.all());
            let drop = matches!(op, Op::Groups(_, _, _, Mode::Drop));
            let cols = if let Op::Cells(_, _, _, cols) = op {
                require(!cols.is_empty() && cols.iter().all(|n| aggs.iter().any(|a| a.0 == *n)))?;
                t.labels(cols)?;
                Some(cols)
            } else {
                None
            };
            for n in coarser {
                if cols.is_some()
                    || !ns.contains(n)
                    || t.field(n)?.4 == Gen::Raw
                    || !generalized(p, *base, n)
                {
                    return Err(Code::Denied);
                }
                let f = t.0.iter_mut().find(|f| f.0 == *n).ok_or(Code::Invalid)?;
                eligible = eligible.join(&f.2);
                clear(&mut f.2, tags)
            }
            for (f, (n, a)) in t.0[ns.len()..].iter_mut().zip(aggs) {
                if cols.is_some_and(|cs| !cs.contains(n)) {
                    continue;
                }
                if !drop {
                    f.1.1 = true;
                    f.2 = f.2.join(&d)
                }
                if a.blending() {
                    eligible = eligible.join(&f.2);
                    clear(&mut f.2, tags)
                }
            }
            if drop {
                t.1 = t.1.join(&d);
                t.2 = t.2.join(&d);
                if ns.iter().all(|n| {
                    t.field(n)
                        .is_ok_and(|f| !f.2.0.iter().any(|x| tags.contains(x)))
                }) {
                    eligible = eligible.join(&t.1);
                    clear(&mut t.1, tags)
                }
            }
        }
        _ => return Err(Code::Invalid),
    }
    if tags.iter().any(|n| !eligible.0.contains(n)) {
        return Err(Code::Denied);
    }
    Ok(t)
}
