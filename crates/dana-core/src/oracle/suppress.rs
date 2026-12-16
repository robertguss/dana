#![forbid(unsafe_code)]
use super::{plan::*, scalar::eval_expr};
use crate::ir::*;
use std::collections::BTreeSet;

pub fn complementary_mask(counts: &[usize], keys: &[String], k: usize) -> Vec<bool> {
    let mut flags: Vec<bool> = counts.iter().map(|&n| n < k).collect();
    let initial_hidden = flags.iter().filter(|&&b| b).count();
    if initial_hidden == 0 {
        return flags;
    }
    let mut hidden_sum: usize = counts
        .iter()
        .zip(&flags)
        .filter_map(|(&c, &f)| f.then_some(c))
        .sum();
    let mut survivors: Vec<usize> = (0..counts.len()).filter(|&i| !flags[i]).collect();
    survivors.sort_by(|&a, &b| {
        counts[a]
            .cmp(&counts[b])
            .then_with(|| keys[a].cmp(&keys[b]))
    });
    for (hidden_count, idx) in (initial_hidden..).zip(survivors) {
        let required = k.saturating_add(hidden_count).saturating_sub(1);
        if hidden_count >= 2 && hidden_sum >= required {
            break;
        }
        flags[idx] = true;
        hidden_sum = hidden_sum.saturating_add(counts[idx]);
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
        .map(|c| complementary_mask(c, &keys, k))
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
fn complementary_ties_and_reconstruction_closure() {
    let keys = ["d", "c", "a", "b"].map(String::from);
    assert_eq!(
        complementary_mask(&[1, 5, 5, 8], &keys, 5),
        [true, false, true, false]
    );
    assert_eq!(
        complementary_mask(&[1, 1, 5, 8], &keys, 5),
        [true, true, true, false]
    );
    assert_eq!(
        complementary_mask(&[1, 2, 5, 8], &keys, 5),
        [true, true, true, false]
    );
    assert_eq!(
        complementary_mask(&[1, 4, 5, 8], &keys, 5),
        [true, true, true, false]
    );
    assert_eq!(
        complementary_mask(&[1, 5], &["a".into(), "b".into()], 5),
        [true, true]
    );
    let seven_keys = ["g", "f", "e", "d", "c", "a", "b"].map(String::from);
    assert_eq!(
        complementary_mask(&[1, 1, 1, 1, 1, 5, 8], &seven_keys, 5),
        [true, true, true, true, true, true, false]
    );
    assert_eq!(
        complementary_mask(&[5, 6, 7, 8], &keys, 5),
        [false, false, false, false]
    );
}
