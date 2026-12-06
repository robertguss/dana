#![forbid(unsafe_code)]
use super::*;
use std::collections::BTreeSet;

pub fn bottom() -> Label {
    Label(vec![], Trust::Trusted)
}
impl Label {
    pub fn join(&self, b: &Self) -> Self {
        let mut tags = self.0.clone();
        tags.extend_from_slice(&b.0);
        tags.sort();
        tags.dedup();
        Self(tags, self.1.max(b.1))
    }
    pub fn within(&self, tags: &TagSet) -> bool {
        self.0.iter().all(|t| tags.contains(t))
    }
}
pub fn require(ok: bool) -> Parsed<()> {
    if ok { Ok(()) } else { Err(Code::Invalid) }
}
fn unique<T: Ord>(xs: impl Iterator<Item = T>) -> bool {
    let mut seen = BTreeSet::new();
    xs.into_iter().all(|x| seen.insert(x))
}
pub fn identifier(s: &str) -> bool {
    !s.is_empty()
        && !s.as_bytes()[0].is_ascii_digit()
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
pub fn https_keys<'a>(ctx: &'a Context, adapter: &Adapter, label: &Label) -> Parsed<&'a [String]> {
    let Adapter::Https(h, p, c, _, allows) = adapter else {
        return Err(Code::Invalid);
    };
    let mut grants = ctx.3.iter().filter_map(|g| match g {
        Grant::AllowHttps(a, b, d, keys, tags) if (a, b, d) == (h, p, c) => Some((keys, tags)),
        _ => None,
    });
    let (keys, tags) = grants.next().ok_or(Code::Denied)?;
    require(grants.next().is_none())?;
    if !label.within(tags) || !label.within(allows) {
        return Err(Code::Denied);
    }
    Ok(keys)
}
pub(crate) fn grant_identity(g: &Grant) -> Grant {
    match g {
        Grant::AllowRead(t, _) => Grant::AllowRead(t.clone(), vec![]),
        Grant::AllowWrite(t, _) => Grant::AllowWrite(t.clone(), vec![]),
        Grant::AllowExport(t, _) => Grant::AllowExport(t.clone(), vec![]),
        Grant::AllowHttps(h, p, k, ..) => {
            Grant::AllowHttps(h.clone(), p.clone(), k.clone(), vec![], vec![])
        }
        Grant::AllowSecret(_) => g.clone(),
    }
}
pub(crate) fn check_header(p: &Program, ctx: Option<&Context>) -> Parsed<()> {
    require(
        ["ferpa", "financial", "health", "pii", "secret"]
            .iter()
            .all(|t| p.0.iter().any(|n| n == t))
            && p.0.iter().all(|n| identifier(n) && n != "untrusted"),
    )?;
    require(unique(p.1.iter().map(|s| &s.0)) && unique(p.3.iter().map(|s| &s.0)))?;
    if let Some(c) = ctx {
        require(
            c.0 >= 5
                && unique(c.3.iter().map(grant_identity))
                && unique(c.4.iter().map(|a| a.0))
                && unique(c.5.iter().map(|a| a.0))
                && c.4.iter().all(|a| {
                    p.2.get(a.0).is_some_and(|q| {
                        matches!(
                            q.1,
                            Op::Groups(..)
                                | Op::Cells(..)
                                | Op::Shuffle(_)
                                | Op::Declassify(..)
                                | Op::Pseudonymize(..)
                        )
                    })
                })
                && c.5.iter().all(|a| c.4.iter().any(|b| b.0 == a.0)),
        )?
    }
    numbering(p)
}

pub fn check(p: &Program, ctx: Option<&Context>) -> Parsed<()> {
    check_header(p, ctx)?;
    for (i, s) in p.1.iter().enumerate() {
        super::source::source(p, i, s, ctx)?
    }
    for (i, Plan(t, op)) in p.2.iter().enumerate() {
        require(*t == super::plan::infer_with(p, i, op, ctx)?)?
    }
    for s in &p.3 {
        super::integrity::sink(p, s, ctx)?
    }
    check_tests(p)
}

pub(crate) fn check_tests(p: &Program) -> Parsed<()> {
    require(unique(p.4.iter().map(|t| &t.0)))?;
    for t in &p.4 {
        super::fixtures::validate(p, t)?
    }
    Ok(())
}

fn numbering(p: &Program) -> Parsed<()> {
    let roots = p.3.iter().map(|s| s.2).chain(p.4.iter().flat_map(|t| {
        t.2.iter().filter_map(|a| match a {
            Assertion::Equal(j, _) => Some(*j),
            _ => None,
        })
    }));
    let mut next = 0;
    for root in roots {
        let mut stack = vec![(root, false)];
        while let Some((i, done)) = stack.pop() {
            if i < next {
                continue;
            }
            if done {
                require(i == next)?;
                next += 1;
                continue;
            }
            let q = p.2.get(i).ok_or(Code::Invalid)?;
            stack.push((i, true));
            for j in q.1.parents().into_iter().rev() {
                require(j < i)?;
                stack.push((j, false))
            }
        }
    }
    require(unique(p.2.iter().filter_map(|q| match q.1 {
        Op::Read(j, a) => Some((j, a)),
        _ => None,
    })))
}
