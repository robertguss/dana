#![forbid(unsafe_code)]
use super::scalar::{compare, eval_expr};
use crate::ir::{check::require, *};
use std::{cmp::Ordering, collections::BTreeSet};

pub type Rows = Vec<Vec<Value>>;
pub(super) fn pos(t: &TableTy, n: &str) -> Parsed<usize> {
    t.0.iter().position(|f| f.0 == n).ok_or(Code::Invalid)
}
pub(super) fn indices(t: &TableTy, n: &[String]) -> Parsed<Vec<usize>> {
    n.iter().map(|s| pos(t, s)).collect()
}
pub(super) fn project(r: &[Value], idx: &[usize]) -> Vec<Value> {
    idx.iter().map(|&i| r[i].clone()).collect()
}
pub fn row_order(a: &[Value], b: &[Value], idx: &[(usize, bool)]) -> Ordering {
    for &(i, desc) in idx {
        let (x, y) = (&a[i].1, &b[i].1);
        let cmp = compare(x, y);
        if !cmp.is_eq() {
            return if desc && *x != Payload::None && *y != Payload::None {
                cmp.reverse()
            } else {
                cmp
            };
        }
    }
    Ordering::Equal
}
pub fn evaluate(
    p: &Program,
    i: usize,
    inputs: &[[Rows; 2]],
    bags: &[Bag],
    perms: &[Permutation],
    macs: &[MacEntry],
) -> Parsed<Rows> {
    let Plan(out, op) = &p.2[i];
    let rows = |j: usize| &bags[j].1;
    let ty = |j: usize| &p.2[j].0;
    match op {
        Op::Window(j, n, o, w) => super::reshape::window(ty(*j), out, n, o, w, rows(*j)),
        Op::Wider(j, n, v, c) => super::reshape::wider(ty(*j), n, v, c, rows(*j)),
        Op::Longer(j, c, _, _) => super::reshape::longer(ty(*j), c, rows(*j)),
        Op::Summarize(j, ns, aggs) => {
            let t = ty(*j);
            let idx = indices(t, ns)?;
            let mut groups: Vec<(Vec<Value>, Vec<Vec<Payload>>)> = vec![];
            if ns.is_empty() {
                groups.push((vec![], vec![vec![]; aggs.len()]))
            }
            for r in rows(*j) {
                let key = project(r, &idx);
                let k = if let Some(k) = groups.iter().position(|g| g.0 == key) {
                    k
                } else {
                    groups.push((key, vec![vec![]; aggs.len()]));
                    groups.len() - 1
                };
                for ((_, a), values) in aggs.iter().zip(&mut groups[k].1) {
                    values.push(if let Some(e) = a.arg() {
                        eval_expr(e, &t.0, r)?.1
                    } else {
                        Payload::Bool(true)
                    });
                }
            }
            groups
                .into_iter()
                .map(|(mut r, args)| {
                    for ((_, a), values) in aggs.iter().zip(args) {
                        let ty = out.0[r.len()].1;
                        r.push(Value(ty, super::aggregate::reduce(a, ty.0, values)?))
                    }
                    Ok(r)
                })
                .collect()
        }
        Op::Groups(..) | Op::Cells(..) => super::suppress::suppress(p, i, bags),
        Op::Declassify(j, ..) => Ok(rows(*j).clone()),
        Op::Pseudonymize(j, n, key, version) => {
            let k = pos(ty(*j), n)?;
            let mut result = rows(*j).clone();
            for r in &mut result {
                let mut found = macs
                    .iter()
                    .filter(|m| m.0 == *key && m.1 == *version && m.2 == *n && m.3 == r[k]);
                let digest = found.next().ok_or(Code::Invalid)?.4;
                require(found.next().is_none())?;
                r[k] = Value(
                    out.0[k].1,
                    Payload::Text(format!("{version}-{}", hex(&digest))),
                );
            }
            Ok(result)
        }
        Op::Read(j, arm) => Ok(inputs[*j][usize::from(*arm == Arm::Bad)].clone()),
        Op::Select(j, _) | Op::Drop(j, _) => {
            let idx = indices(ty(*j), &out.names())?;
            Ok(rows(*j).iter().map(|r| project(r, &idx)).collect())
        }
        Op::Rename(j, _) => Ok(rows(*j).clone()),
        Op::Limit(j, n) => Ok(rows(*j).iter().take(*n).cloned().collect()),
        Op::Where(j, e) => {
            let mut result = vec![];
            for r in rows(*j) {
                if eval_expr(e, &ty(*j).0, r)?.1 == Payload::Bool(true) {
                    result.push(r.clone())
                }
            }
            Ok(result)
        }
        Op::Derive(j, assign) => rows(*j)
            .iter()
            .map(|r| {
                let mut v = r.clone();
                for (name, e) in assign {
                    let x = eval_expr(e, &ty(*j).0, r)?;
                    let k = pos(out, name)?;
                    if k == v.len() { v.push(x) } else { v[k] = x }
                }
                Ok(v)
            })
            .collect(),
        Op::Sort(j, order) => {
            let idx = order
                .iter()
                .map(|o| Ok((pos(ty(*j), o.name())?, matches!(o, Order::Desc(_)))))
                .collect::<Parsed<Vec<_>>>()?;
            let mut v = rows(*j).clone();
            v.sort_by(|a, b| row_order(a, b, &idx));
            Ok(v)
        }
        Op::Distinct(j) | Op::Dedupe(j, _) => {
            let idx = if let Op::Dedupe(_, ns) = op {
                indices(ty(*j), ns)?
            } else {
                (0..out.0.len()).collect()
            };
            let mut seen = BTreeSet::new();
            Ok(rows(*j)
                .iter()
                .filter(|r| seen.insert(project(r, &idx)))
                .cloned()
                .collect())
        }
        Op::Union(a, b) => Ok(rows(*a).iter().chain(rows(*b)).cloned().collect()),
        Op::Join(kind, a, b, n) => {
            let l = indices(ty(*a), n)?;
            let r = indices(ty(*b), n)?;
            let rest = (0..ty(*b).0.len())
                .filter(|j| !r.contains(j))
                .collect::<Vec<_>>();
            let mut result = vec![];
            for x in rows(*a) {
                let k = project(x, &l);
                let mut matched = false;
                for y in rows(*b) {
                    if k.iter().any(|v| v.1 == Payload::None) || project(y, &r) != k {
                        continue;
                    }
                    matched = true;
                    if matches!(kind, Kind::Semi | Kind::Anti) {
                        break;
                    }
                    let mut row = x.clone();
                    for &j in &rest {
                        row.push(Value(out.0[row.len()].1, y[j].1.clone()))
                    }
                    result.push(row)
                }
                if *kind == Kind::Semi && matched || *kind == Kind::Anti && !matched {
                    result.push(x.clone())
                }
                if kind.outer() && !matched {
                    let mut row = x.clone();
                    row.extend(out.0[x.len()..].iter().map(|f| Value(f.1, Payload::None)));
                    result.push(row)
                }
            }
            Ok(result)
        }
        Op::Redact(j, n) => {
            let idx = indices(ty(*j), n)?;
            let mut v = rows(*j).clone();
            for r in &mut v {
                for &k in &idx {
                    r[k] = Value(out.0[k].1, Payload::Text("[REDACTED]".into()))
                }
            }
            Ok(v)
        }
        Op::Shuffle(j) => {
            let v = rows(*j);
            let mut entries = perms.iter().filter(|e| e.0 == i && e.1 == v.len());
            let perm = &entries.next().ok_or(Code::Invalid)?.2;
            require(
                entries.next().is_none()
                    && perm.len() == v.len()
                    && perm
                        .iter()
                        .copied()
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .eq(0..v.len()),
            )?;
            Ok(perm.iter().map(|&k| v[k].clone()).collect())
        }
    }
}
