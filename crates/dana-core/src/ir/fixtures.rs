#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};
use std::collections::BTreeSet;

impl Op {
    pub fn parents(&self) -> Vec<usize> {
        match self {
            Self::Read(..) => vec![],
            Self::Join(_, a, b, _) | Self::Union(a, b) => vec![*a, *b],
            Self::Where(j, ..)
            | Self::Select(j, ..)
            | Self::Drop(j, ..)
            | Self::Rename(j, ..)
            | Self::Derive(j, ..)
            | Self::Sort(j, ..)
            | Self::Limit(j, ..)
            | Self::Distinct(j)
            | Self::Dedupe(j, ..)
            | Self::Summarize(j, ..)
            | Self::Window(j, ..)
            | Self::Wider(j, ..)
            | Self::Longer(j, ..)
            | Self::Redact(j, ..)
            | Self::Pseudonymize(j, ..)
            | Self::Groups(j, ..)
            | Self::Cells(j, ..)
            | Self::Shuffle(j)
            | Self::Declassify(j, ..) => vec![*j],
        }
    }
}
pub fn reachable(p: &Program, t: &Test) -> BTreeSet<usize> {
    let roots =
        t.2.iter()
            .filter_map(|a| {
                if let Assertion::Equal(j, _) = a {
                    Some(*j)
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
    ancestors(p, roots)
}

pub fn sink_steps(p: &Program) -> BTreeSet<usize> {
    ancestors(p, p.sinks.iter().map(|sink| sink.plan).collect())
}

pub fn plan_ancestors(p: &Program, plan: usize) -> BTreeSet<usize> {
    let mut needed = BTreeSet::new();
    if plan < p.plans.len() {
        needed.insert(plan);
    }
    ancestors(p, needed)
}

pub(crate) fn ancestors(p: &Program, mut needed: BTreeSet<usize>) -> BTreeSet<usize> {
    for i in (0..p.plans.len()).rev() {
        if needed.contains(&i) {
            needed.extend(p.plans[i].1.parents())
        }
    }
    needed
}
fn table(rows: &[Vec<Expr>], ty: &TableTy) -> Parsed<()> {
    for r in rows {
        require(r.len() == ty.fields.len())?;
        for (e, f) in r.iter().zip(&ty.fields) {
            check_expr(e, &[])?;
            require(e.ty.base == f.ty.base && (!e.ty.nullable || f.ty.nullable))?
        }
    }
    Ok(())
}
pub fn validate(p: &Program, t: &Test) -> Parsed<()> {
    require(!t.2.is_empty())?;
    for a in &t.2 {
        match a {
            Assertion::Assert(e) => {
                check_expr(e, &[])?;
                require(e.ty == ScalarTy::required(Base::Bool))?
            }
            Assertion::Equal(j, rows) => table(rows, &p.plans.get(*j).ok_or(Code::Invalid)?.0)?,
        }
    }
    let mut sources = BTreeSet::new();
    let mut secrets = BTreeSet::new();
    for i in reachable(p, t) {
        match &p.plans[i].1 {
            Op::Read(j, _) => {
                sources.insert(*j);
            }
            Op::Pseudonymize(_, _, key, _) => {
                secrets.insert(key);
            }
            _ => (),
        }
    }
    for f in &t.1 {
        match f {
            Fake::Rows(j, rows) => {
                require(sources.remove(j))?;
                table(rows, &p.sources[*j].ty.1)?
            }
            Fake::Secret(key, _) => require(secrets.remove(key))?,
        }
    }
    require(sources.is_empty() && secrets.is_empty())
}
