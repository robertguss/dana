#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};
use std::collections::BTreeSet;

pub fn source(p: &Program, i: usize, s: &Source, ctx: Option<&Context>) -> Parsed<()> {
    let Source(name, SourceTy(adapter, t, bad), cols, keys) = s;
    require(
        identifier(name)
            && !cols.is_empty()
            && cols.iter().map(|c| &c.0).collect::<BTreeSet<_>>().len() == cols.len()
            && cols.iter().map(|c| &c.1).collect::<BTreeSet<_>>().len() == cols.len(),
    )?;
    let db = matches!(adapter, Adapter::Db(..));
    let https = matches!(adapter, Adapter::Https(..));
    if let Adapter::Https(host, path, _, mode, _) = adapter {
        require(
            !host.is_empty()
                && path.starts_with('/')
                && match mode {
                    Pages::Single(_) => true,
                    Pages::PageNumber(_, size, _, _, cap) => *size > 0 && *cap > 0,
                    Pages::Cursor(_, _, _, cap) | Pages::LinkHeader(_, cap) => *cap > 0,
                },
        )?;
    }
    let a = t.all();
    let outcome = if https {
        a.join(&Label(vec![], Trust::Untrusted))
    } else {
        a.clone()
    };
    require(a.within(&p.0) && t.4 == outcome)?;
    let intro = |arm| p.2.iter().position(|q| q.1 == Op::Read(i, arm));
    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    require(t.3 == grain)?;
    for key in keys {
        require(!key.is_empty())?;
        t.labels(key)?;
        for n in key {
            require(!t.field(n)?.1.1)?
        }
    }
    let origins = match intro(Arm::Ok) {
        None => vec![],
        Some(j) if grain.0.is_empty() => vec![Origin(j, vec![])],
        Some(j) => grain.0.iter().map(|k| Origin(j, k.clone())).collect(),
    };
    let mut fields = vec![];
    for Column(n, _, ty, l, r, person, _) in cols {
        require(
            identifier(n)
                && (db || l.join(&t.1) == t.1 && l.join(&t.2) == t.2)
                && *r != Risk::FannedOut
                && (!person || !ty.1),
        )?;
        fields.push(Field(
            n.clone(),
            *ty,
            l.clone(),
            ColGrain(*r, origins.clone()),
            Gen::Raw,
        ));
    }
    require(fields == t.0)?;
    for e in cols.iter().filter_map(|c| c.6.as_ref()) {
        check_expr(e, &fields)?;
        require(e.0 == ScalarTy(Base::Bool, false))?
    }
    if db {
        let ordering = keys.first().cloned().unwrap_or_else(|| t.names());
        require(bad.is_none() && t.2.join(&t.labels(&ordering)?) == t.2)?
    } else {
        let b = bad.as_ref().ok_or(Code::Invalid)?;
        let q = ["line", "column", "error_kind"]
            .into_iter()
            .map(|n| {
                Field(
                    n.into(),
                    ScalarTy(if n == "line" { Base::Int } else { Base::Text }, false),
                    a.clone(),
                    ColGrain(
                        Risk::Current,
                        intro(Arm::Bad)
                            .map(|j| Origin(j, vec!["line".into()]))
                            .into_iter()
                            .collect(),
                    ),
                    Gen::Raw,
                )
            })
            .collect();
        require(
            *b == TableTy(
                q,
                t.1.clone(),
                t.2.clone(),
                Grain(vec![vec!["line".into()]], false),
                outcome.clone(),
            ),
        )?;
    }
    if let Some(c) = ctx {
        let target = match adapter {
            Adapter::Https(..) => {
                https_keys(c, adapter, &outcome)?;
                return Ok(());
            }
            Adapter::File(path) => Target::File(path.clone()),
            Adapter::Db(db, table) => Target::Db(db.clone(), table.clone()),
        };
        if !c
            .3
            .iter()
            .any(|g| matches!(g,Grant::AllowRead(x,tags) if *x==target&&a.within(tags)))
        {
            return Err(Code::Denied);
        }
    }
    Ok(())
}
