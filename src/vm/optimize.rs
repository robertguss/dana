#![forbid(unsafe_code)]

use crate::formats::parquet::stats::RowGroupPred;
use crate::ir::{Arm, Binary, Expr, Op, Order, Program, Sink, Source, Term};
use crate::vm::expr::expr_can_error;
use crate::vm::plan_exec::op_deps;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct ParquetScanOpt {
    pub projected_source_cols: Option<Vec<usize>>,
    pub predicate: Option<RowGroupPred>,
}

#[must_use]
pub fn optimize_parquet_read(p: &Program, source_idx: usize) -> ParquetScanOpt {
    let Some(src) = p.1.get(source_idx) else {
        return ParquetScanOpt::default();
    };
    if p.2
        .iter()
        .any(|plan| plan.1 == Op::Read(source_idx, Arm::Bad))
    {
        return ParquetScanOpt::default();
    }

    let ok_steps: Vec<usize> =
        p.2.iter()
            .enumerate()
            .filter_map(|(pi, plan)| (plan.1 == Op::Read(source_idx, Arm::Ok)).then_some(pi))
            .collect();
    if ok_steps.len() != 1 {
        return ParquetScanOpt::default();
    }
    let read_pi = ok_steps[0];

    let needed_names = collect_needed_source_cols(p, src, read_pi);
    let projected_source_cols = if needed_names.len() < src.2.len() && !needed_names.is_empty() {
        let idxs: Vec<usize> = src
            .2
            .iter()
            .enumerate()
            .filter_map(|(ci, col)| needed_names.contains(&col.0).then_some(ci))
            .collect();
        if idxs.len() < src.2.len() && !idxs.is_empty() {
            Some(idxs)
        } else {
            None
        }
    } else {
        None
    };

    let has_constraints = src.2.iter().any(|c| c.6.is_some());
    let has_keys = !src.3.is_empty();
    let predicate = if has_constraints || has_keys {
        None
    } else {
        extract_downstream_predicate(p, src, read_pi)
    };

    ParquetScanOpt {
        projected_source_cols,
        predicate,
    }
}

fn collect_needed_source_cols(p: &Program, src: &Source, read_pi: usize) -> BTreeSet<String> {
    let n = p.2.len();
    let mut demand: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut need_all_upstream = vec![false; n];

    for Sink(_, _, step) in &p.3 {
        for name in p.2[*step].0.names() {
            demand[*step].insert(name);
        }
    }

    let add_expr_cols = |step: usize, e: &Expr, demand: &mut [BTreeSet<String>]| {
        collect_expr_cols(e, &mut demand[step]);
    };

    for pi in (read_pi..n).rev() {
        let mark_all = |dep: usize, demand: &mut [BTreeSet<String>]| {
            for name in p.2[dep].0.names() {
                demand[dep].insert(name);
            }
        };
        if need_all_upstream[pi] {
            for dep in op_deps(&p.2[pi].1) {
                need_all_upstream[dep] = true;
                mark_all(dep, &mut demand);
            }
            continue;
        }
        let needed = demand[pi].clone();
        match &p.2[pi].1 {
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
                let parent = op_deps(op)[0];
                demand[parent].extend(needed);
            }
            Op::Distinct(parent) => {
                for name in p.2[*parent].0.names() {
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
                if let Op::Summarize(base, _, _) = &p.2[*j].1 {
                    demand[*base].insert(person.clone());
                }
            }
            op => {
                for dep in op_deps(op) {
                    need_all_upstream[dep] = true;
                    mark_all(dep, &mut demand);
                }
            }
        }
    }

    let mut out = demand[read_pi].clone();
    for col in &src.2 {
        if let Some(cond) = &col.6 {
            collect_expr_cols(cond, &mut out);
        }
    }
    for key in &src.3 {
        for k in key {
            out.insert(k.clone());
        }
    }
    out
}

fn collect_expr_cols(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.4 {
        Term::Lit(_) => {}
        Term::Field(n) => {
            out.insert(n.clone());
        }
        Term::If(c, t, f) => {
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

fn extract_downstream_predicate(p: &Program, src: &Source, read_pi: usize) -> Option<RowGroupPred> {
    if p.3.iter().any(|s| s.2 == read_pi) {
        return None;
    }
    let consumers: Vec<usize> =
        p.2.iter()
            .enumerate()
            .filter_map(|(pi, plan)| op_deps(&plan.1).contains(&read_pi).then_some(pi))
            .collect();
    if consumers.len() != 1 {
        return None;
    }
    match &p.2[consumers[0]].1 {
        Op::Where(parent, e) if *parent == read_pi => expr_to_row_group_pred(e, src),
        _ => None,
    }
}

fn expr_to_row_group_pred(e: &Expr, src: &Source) -> Option<RowGroupPred> {
    match &e.4 {
        Term::Bin(Binary::And, a, b) => match (
            expr_to_row_group_pred(a, src),
            expr_to_row_group_pred(b, src),
        ) {
            (Some(pa), Some(pb)) => Some(RowGroupPred::And(Box::new(pa), Box::new(pb))),
            (Some(pa), None) => Some(pa),
            (None, Some(pb)) if !expr_can_error(a) => Some(pb),
            _ => None,
        },
        Term::Bin(Binary::Or, a, b) => {
            let pa = expr_to_row_group_pred(a, src)?;
            let pb = expr_to_row_group_pred(b, src)?;
            Some(RowGroupPred::Or(Box::new(pa), Box::new(pb)))
        }
        Term::Bin(op, a, b) => match (&a.4, &b.4) {
            (Term::Field(name), Term::Lit(lit)) => {
                let logical = src.2.iter().find(|c| c.0 == *name).map(|c| c.0.clone())?;
                cmp_pred(*op, logical, lit.1.clone())
            }
            (Term::Lit(lit), Term::Field(name)) => {
                let logical = src.2.iter().find(|c| c.0 == *name).map(|c| c.0.clone())?;
                cmp_pred(flip_cmp(*op)?, logical, lit.1.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

fn flip_cmp(op: Binary) -> Option<Binary> {
    Some(match op {
        Binary::Eq => Binary::Eq,
        Binary::Ne => Binary::Ne,
        Binary::Lt => Binary::Gt,
        Binary::Le => Binary::Ge,
        Binary::Gt => Binary::Lt,
        Binary::Ge => Binary::Le,
        _ => return None,
    })
}

fn cmp_pred(op: Binary, col: String, val: crate::ir::Payload) -> Option<RowGroupPred> {
    Some(match op {
        Binary::Eq => RowGroupPred::Eq(col, val),
        Binary::Ne => RowGroupPred::Ne(col, val),
        Binary::Lt => RowGroupPred::Lt(col, val),
        Binary::Le => RowGroupPred::Le(col, val),
        Binary::Gt => RowGroupPred::Gt(col, val),
        Binary::Ge => RowGroupPred::Ge(col, val),
        _ => return None,
    })
}
