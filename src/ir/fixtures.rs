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
    let mut needed =
        t.2.iter()
            .filter_map(|a| {
                if let Assertion::Equal(j, _) = a {
                    Some(*j)
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
    for i in (0..p.2.len()).rev() {
        if needed.contains(&i) {
            needed.extend(p.2[i].1.parents())
        }
    }
    needed
}
fn table(rows: &[Vec<Expr>], ty: &TableTy) -> Parsed<()> {
    for r in rows {
        require(r.len() == ty.0.len())?;
        for (e, f) in r.iter().zip(&ty.0) {
            check_expr(e, &[])?;
            require(e.0.0 == f.1.0 && (!e.0.1 || f.1.1))?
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
                require(e.0 == ScalarTy(Base::Bool, false))?
            }
            Assertion::Equal(j, rows) => table(rows, &p.2.get(*j).ok_or(Code::Invalid)?.0)?,
        }
    }
    let mut sources = BTreeSet::new();
    let mut secrets = BTreeSet::new();
    for i in reachable(p, t) {
        match &p.2[i].1 {
            Op::Read(j, _) => {
                sources.insert(*j);
                if let Adapter::Https(_, _, Some(key), ..) = &p.1[*j].1.0 {
                    secrets.insert(key);
                }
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
                require(sources.remove(j) && !matches!(p.1[*j].1.0, Adapter::Https(..)))?;
                table(rows, &p.1[*j].1.1)?
            }
            Fake::Pages(j, pages) => require(
                sources.remove(j) && matches!(p.1[*j].1.0, Adapter::Https(..)) && !pages.is_empty(),
            )?,
            Fake::Secret(key, _) => require(secrets.remove(key))?,
        }
    }
    require(sources.is_empty() && secrets.is_empty())
}
