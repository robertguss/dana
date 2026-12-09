#![forbid(unsafe_code)]

use dana_core::ir::{Arm, Expr, Op, Order, Program, Sink, Source, Term};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct ParquetScanOpt {
    pub projected_source_cols: Option<Vec<usize>>,
}

#[must_use]
pub fn optimize_parquet_read(p: &Program, source_idx: usize) -> ParquetScanOpt {
    let Some(src) = p.sources.get(source_idx) else {
        return ParquetScanOpt::default();
    };
    if p.plans
        .iter()
        .any(|plan| plan.1 == Op::Read(source_idx, Arm::Bad))
    {
        return ParquetScanOpt::default();
    }

    let ok_steps: Vec<usize> = p
        .plans
        .iter()
        .enumerate()
        .filter_map(|(pi, plan)| (plan.1 == Op::Read(source_idx, Arm::Ok)).then_some(pi))
        .collect();
    if ok_steps.len() != 1 {
        return ParquetScanOpt::default();
    }
    let read_pi = ok_steps[0];

    let needed_names = collect_needed_source_cols(p, src, read_pi);
    let projected_source_cols =
        if needed_names.len() < src.columns.len() && !needed_names.is_empty() {
            let idxs: Vec<usize> = src
                .columns
                .iter()
                .enumerate()
                .filter_map(|(ci, col)| needed_names.contains(&col.name).then_some(ci))
                .collect();
            if idxs.len() < src.columns.len() && !idxs.is_empty() {
                Some(idxs)
            } else {
                None
            }
        } else {
            None
        };

    ParquetScanOpt {
        projected_source_cols,
    }
}

fn collect_needed_source_cols(p: &Program, src: &Source, read_pi: usize) -> BTreeSet<String> {
    let n = p.plans.len();
    let mut demand: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut need_all_upstream = vec![false; n];

    for Sink {
        name: _,
        ty: _,
        plan: step,
    } in &p.sinks
    {
        for name in p.plans[*step].0.names() {
            demand[*step].insert(name);
        }
    }

    let add_expr_cols = |step: usize, e: &Expr, demand: &mut [BTreeSet<String>]| {
        collect_expr_cols(e, &mut demand[step]);
    };

    for pi in (read_pi..n).rev() {
        let mark_all = |dep: usize, demand: &mut [BTreeSet<String>]| {
            for name in p.plans[dep].0.names() {
                demand[dep].insert(name);
            }
        };
        if need_all_upstream[pi] {
            for dep in p.plans[pi].1.parents() {
                need_all_upstream[dep] = true;
                mark_all(dep, &mut demand);
            }
            continue;
        }
        let needed = demand[pi].clone();
        match &p.plans[pi].1 {
            Op::Read(..) => {}
            Op::Where(parent, e) => {
                demand[*parent].extend(needed);
                add_expr_cols(*parent, e, &mut demand);
            }
            Op::Select(parent, cols) => {
                for c in cols {
                    demand[*parent].insert(c.clone());
                }
            }
            op if matches!(op, Op::Drop(..) | Op::Limit(..) | Op::Declassify(..)) => {
                let parent = op.parents()[0];
                demand[parent].extend(needed);
            }
            Op::Distinct(parent) => {
                for name in p.plans[*parent].0.names() {
                    demand[*parent].insert(name);
                }
            }
            Op::Dedupe(parent, keys) => {
                demand[*parent].extend(needed);
                for k in keys {
                    demand[*parent].insert(k.clone());
                }
            }
            Op::Rename(parent, pairs) => {
                let mut rev: BTreeMap<&str, &str> = BTreeMap::new();
                for (new, old) in pairs {
                    rev.insert(new.as_str(), old.as_str());
                }
                for col in &needed {
                    let orig = rev.get(col.as_str()).copied().unwrap_or(col.as_str());
                    demand[*parent].insert(orig.to_owned());
                }
            }
            Op::Derive(parent, assigns) => {
                for col in &needed {
                    if !assigns.iter().any(|(a, _)| a == col) {
                        demand[*parent].insert(col.clone());
                    }
                }
                for (_, e) in assigns {
                    add_expr_cols(*parent, e, &mut demand);
                }
            }
            Op::Redact(parent, cols) => {
                demand[*parent].extend(needed);
                for c in cols {
                    demand[*parent].insert(c.clone());
                }
            }
            Op::Pseudonymize(parent, col, _, _) => {
                demand[*parent].extend(needed);
                demand[*parent].insert(col.clone());
            }
            Op::Sort(parent, orders) => {
                demand[*parent].extend(needed);
                for o in orders {
                    demand[*parent].insert(match o {
                        Order::Asc(n) | Order::Desc(n) => n.clone(),
                    });
                }
            }
            Op::Summarize(parent, keys, aggs) => {
                for k in keys {
                    demand[*parent].insert(k.clone());
                }
                for (_, a) in aggs {
                    if let Some(e) = a.arg() {
                        add_expr_cols(*parent, e, &mut demand);
                    }
                }
            }
            Op::Groups(j, _, person, _) | Op::Cells(j, _, person, _) => {
                mark_all(*j, &mut demand);
                if let Op::Summarize(base, _, _) = &p.plans[*j].1 {
                    demand[*base].insert(person.clone());
                }
            }
            op => {
                for dep in op.parents() {
                    need_all_upstream[dep] = true;
                    mark_all(dep, &mut demand);
                }
            }
        }
    }

    let mut out = demand[read_pi].clone();
    for col in &src.columns {
        if let Some(cond) = &col.predicate {
            collect_expr_cols(cond, &mut out);
        }
    }
    for key in &src.keys {
        for k in key {
            out.insert(k.clone());
        }
    }
    out
}

fn collect_expr_cols(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.term {
        Term::Lit(_) => {}
        Term::Field(n) => {
            out.insert(n.clone());
        }
        Term::If(c, t, f) | Term::Ter(_, c, t, f) => {
            collect_expr_cols(c, out);
            collect_expr_cols(t, out);
            collect_expr_cols(f, out);
        }
        Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => collect_expr_cols(a, out),
        Term::Bin(_, a, b) => {
            collect_expr_cols(a, out);
            collect_expr_cols(b, out);
        }
        Term::Interpolate(_, parts) => {
            for (expr, _) in parts {
                collect_expr_cols(expr, out);
            }
        }
    }
}
