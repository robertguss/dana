#![forbid(unsafe_code)]
use super::{plan::*, scalar::eval_expr};
use crate::ir::*;
use std::collections::BTreeSet;

fn hidden(counts: &[usize], keys: &[String], k: usize) -> Vec<bool> {
    let mut flags = counts.iter().map(|n| *n < k).collect::<Vec<_>>();
    if flags.iter().filter(|&&b| b).count() == 1
        && let Some(i) = (0..counts.len())
            .filter(|&i| !flags[i])
            .min_by_key(|&i| (counts[i], &keys[i]))
    {
        flags[i] = true
    }
    flags
}

pub fn suppress(p: &Program, i: usize, bags: &[Bag]) -> Parsed<Rows> {
    let Plan(out, op) = &p.plans[i];
    let (j, k, person, drop, cols) = match op {
        Op::Groups(j, k, n, m) => (*j, *k, n, *m == Mode::Drop, None),
        Op::Cells(j, k, n, cols) => (*j, *k, n, false, Some(cols)),
        _ => return Err(Code::Invalid),
    };
    let Op::Summarize(base, names, aggs) = &p.plans[j].1 else {
        return Err(Code::Invalid);
    };
    let t = &p.plans[*base].0;
    let idx = indices(t, names)?;
    let id = pos(t, person)?;
    let summary = &bags[j].1;
    let keys = summary
        .iter()
        .map(|r| r[..names.len()].to_vec().render())
        .collect::<Vec<_>>();
    let mut counts = vec![vec![0; summary.len()]; aggs.len() + 1];
    for (g, row) in summary.iter().enumerate() {
        let mut people = vec![BTreeSet::new(); aggs.len() + 1];
        for r in &bags[*base].1 {
            if project(r, &idx) != row[..names.len()] {
                continue;
            }
            people[0].insert(&r[id]);
            for (m, (_, a)) in aggs.iter().enumerate() {
                let contributes = match a.arg() {
                    None => true,
                    Some(e) => {
                        let v = eval_expr(e, &t.fields, r)?.1;
                        v != Payload::None
                            && (!matches!(a, Agg::CountIf(_)) || v == Payload::Bool(true))
                    }
                };
                if contributes {
                    people[m + 1].insert(&r[id]);
                }
            }
        }
        for (dst, set) in counts.iter_mut().zip(people) {
            dst[g] = set.len()
        }
    }
    let flags = counts
        .iter()
        .map(|c| hidden(c, &keys, k))
        .collect::<Vec<_>>();
    let mut result = vec![];
    for (g, row) in summary.iter().enumerate() {
        let hide = flags.iter().any(|f| f[g]);
        if drop && hide {
            continue;
        }
        let mut r = row.clone();
        for (m, (n, _)) in aggs.iter().enumerate() {
            let col = names.len() + m;
            r[col].0 = out.fields[col].ty;
            if !drop && cols.map_or(hide, |cs| cs.contains(n) && flags[m + 1][g]) {
                r[col].1 = Payload::None
            }
        }
        result.push(r)
    }
    Ok(result)
}

#[test]
fn complementary_ties() {
    let keys = ["d", "c", "a", "b"].map(String::from);
    assert_eq!(hidden(&[1, 5, 5, 8], &keys, 5), [true, false, true, false]);
    assert_eq!(hidden(&[1, 2, 5, 8], &keys, 5), [true, true, false, false]);
    assert_eq!(hidden(&[1, 5], &keys, 5), [true, true]);
}
