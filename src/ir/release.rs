#![forbid(unsafe_code)]
use super::{check::*, *};

fn certified(p: &Program, i: usize, n: &str) -> bool {
    match &p.2[i].1 {
        Op::Read(j, Arm::Ok) => p.1[*j].2.iter().any(|c| c.0 == n && c.5 && !c.2.1),
        Op::Rename(j, pairs) => certified(
            p,
            *j,
            pairs.iter().find(|x| x.0 == n).map_or(n, |x| x.1.as_str()),
        ),
        Op::Derive(j, assign) => match assign.iter().find(|x| x.0 == n) {
            Some((_, Expr(_, _, _, _, Term::Field(old)))) => certified(p, *j, old),
            None => certified(p, *j, n),
            _ => false,
        },
        Op::Where(j, _)
        | Op::Select(j, _)
        | Op::Drop(j, _)
        | Op::Sort(j, _)
        | Op::Limit(j, _)
        | Op::Distinct(j)
        | Op::Dedupe(j, _)
        | Op::Shuffle(j)
        | Op::Window(j, ..)
        | Op::Declassify(j, ..) => certified(p, *j, n),
        Op::Redact(j, ns) => !ns.iter().any(|x| x == n) && certified(p, *j, n),
        Op::Pseudonymize(j, x, ..) => x != n && certified(p, *j, n),
        Op::Join(k, a, b, _) => {
            if p.2[*a].0.field(n).is_ok() {
                certified(p, *a, n)
            } else {
                !k.outer() && certified(p, *b, n)
            }
        }
        _ => false,
    }
}
fn generalized<'a>(p: &'a Program, mut i: usize, mut n: &'a str) -> bool {
    loop {
        let op = &p.2[i].1;
        match op {
            Op::Derive(j, xs) => {
                if let Some((_, e)) = xs.iter().find(|x| x.0 == n) {
                    match &e.4 {
                        Term::Bucket(_, w) => return *w > 1,
                        Term::Round(_, scale) => return *scale < 18,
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
                }
                i = *j;
            }
            Op::Join(_, a, b, _) => i = if p.2[*a].0.field(n).is_ok() { *a } else { *b },
            _ => match op.parents().as_slice() {
                [j] => i = *j,
                _ => return false,
            },
        }
    }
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
                if !ns.contains(n) || t.field(n)?.4 == Gen::Raw || !generalized(p, *base, n) {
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
