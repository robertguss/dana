#![forbid(unsafe_code)]
use super::*;
use std::collections::BTreeSet;

pub fn bottom() -> Label {
    Label {
        tags: vec![],
        trust: Trust::Trusted,
    }
}
impl Label {
    pub fn join(&self, b: &Self) -> Self {
        let mut tags = self.tags.clone();
        tags.extend_from_slice(&b.tags);
        tags.sort();
        tags.dedup();
        Self {
            tags,
            trust: self.trust.max(b.trust),
        }
    }
    pub fn within(&self, tags: &TagSet) -> bool {
        self.tags.iter().all(|t| tags.contains(t))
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
pub(crate) fn grant_identity(g: &Grant) -> Grant {
    match g {
        Grant::AllowRead(t, _) => Grant::AllowRead(t.clone(), vec![]),
        Grant::AllowWrite(t, _) => Grant::AllowWrite(t.clone(), vec![]),
        Grant::AllowExport(t, _) => Grant::AllowExport(t.clone(), vec![]),
        Grant::AllowSecret(_) => g.clone(),
    }
}
fn source_target(s: &Source) -> Target {
    match &s.ty.0 {
        Adapter::Db(db, table) => Target::Db(db.clone(), table.clone()),
        Adapter::File(path, _) => Target::File(path.clone()),
    }
}
pub(crate) fn check_header(p: &Program, ctx: Option<&Context>) -> Parsed<()> {
    require(
        ["ferpa", "financial", "health", "pii", "secret"]
            .iter()
            .all(|t| p.tags.iter().any(|n| n == t))
            && p.tags.iter().all(|n| identifier(n) && n != "untrusted"),
    )?;
    require(
        unique(p.sources.iter().map(|s| &s.name))
            && unique(p.sources.iter().map(source_target))
            && unique(p.sinks.iter().map(|s| &s.name)),
    )?;
    if let Some(c) = ctx {
        require(
            c.minimum >= 5
                && unique(c.grants.iter().map(grant_identity))
                && unique(c.approvals.iter().map(|a| a.0))
                && unique(c.coarser.iter().map(|a| a.0))
                && c.approvals.iter().all(|a| {
                    p.plans.get(a.0).is_some_and(|q| {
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
                && c.coarser
                    .iter()
                    .all(|a| c.approvals.iter().any(|b| b.0 == a.0)),
        )?
    }
    numbering(p)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeId {
    Program,
    Source(usize),
    Plan(usize),
    Sink(usize),
    Test(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckErr {
    Core(Code),
    UndeclaredSourceTag(String),
    ReadDenied,
    WriteDenied,
    ExportDenied,
    SinkAllows,
    PrivateRequired,
    UntrustedText,
    UntrustedControl,
    FormulaFormat,
    UpsertGrain,
    SuppressionMinimum(usize),
    ManualDeclassifyForbidden,
    MissingSecret,
}

impl From<Code> for CheckErr {
    fn from(code: Code) -> Self {
        Self::Core(code)
    }
}

impl CheckErr {
    pub fn code(self) -> Code {
        match self {
            Self::Core(code) => code,
            Self::UndeclaredSourceTag(_)
            | Self::FormulaFormat
            | Self::UpsertGrain
            | Self::SuppressionMinimum(_) => Code::Invalid,
            _ => Code::Denied,
        }
    }
}

pub fn check(p: &Program, ctx: Option<&Context>) -> Parsed<()> {
    check_detailed(p, ctx).map_err(|(_, err)| err.code())
}

pub fn check_detailed(
    p: &Program,
    ctx: Option<&Context>,
) -> std::result::Result<(), (NodeId, CheckErr)> {
    check_header(p, ctx).map_err(|code| (NodeId::Program, code.into()))?;
    for (i, source) in p.sources.iter().enumerate() {
        super::source::source(p, i, source, ctx).map_err(|err| (NodeId::Source(i), err))?;
    }
    for (i, Plan(ty, op)) in p.plans.iter().enumerate() {
        let inferred =
            super::plan::infer_detailed(p, i, op, ctx).map_err(|err| (NodeId::Plan(i), err))?;
        require(*ty == inferred).map_err(|code| (NodeId::Plan(i), code.into()))?;
    }
    super::integrity::check_sinks(p, ctx)?;
    check_tests(p)
}

pub(crate) fn check_tests(p: &Program) -> std::result::Result<(), (NodeId, CheckErr)> {
    require(unique(p.tests.iter().map(|t| &t.0))).map_err(|code| (NodeId::Program, code.into()))?;
    for (i, test) in p.tests.iter().enumerate() {
        super::fixtures::validate(p, test).map_err(|code| (NodeId::Test(i), code.into()))?;
    }
    Ok(())
}

fn numbering(p: &Program) -> Parsed<()> {
    let roots = p
        .sinks
        .iter()
        .map(|s| s.plan)
        .chain(p.tests.iter().flat_map(|t| {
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
            let q = p.plans.get(i).ok_or(Code::Invalid)?;
            stack.push((i, true));
            for j in q.1.parents().into_iter().rev() {
                require(j < i)?;
                stack.push((j, false))
            }
        }
    }
    require(unique(p.plans.iter().filter_map(|q| match q.1 {
        Op::Read(j, a) => Some((j, a)),
        _ => None,
    })))
}
