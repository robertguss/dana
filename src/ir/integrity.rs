#![forbid(unsafe_code)]
use super::{check::*, *};

pub fn delimited(path: &str) -> bool {
    let p = path
        .strip_suffix(".gz")
        .or_else(|| path.strip_suffix(".zst"))
        .unwrap_or(path);
    p.ends_with(".csv") || p.ends_with(".tsv")
}
pub fn sink(p: &Program, s: &Sink, ctx: Option<&Context>) -> Parsed<()> {
    let Sink(name, SinkTy(dest, t, allows), j) = s;
    require(
        identifier(name)
            && p.2.get(*j).is_some_and(|q| q.0 == *t)
            && allows.iter().all(|n| p.0.contains(n)),
    )?;
    let outcome = job_outcome(p);
    let l = t.all().join(&outcome);
    let (target, private) = match dest {
        Destination::Stdout => {
            require(allows.is_empty())?;
            return Ok(());
        }
        Destination::File(path, private, sanitize) => {
            require(
                !path.is_empty()
                    && !path.starts_with('/')
                    && !path.split('/').any(|n| matches!(n, "" | "." | ".."))
                    && (!sanitize || delimited(path)),
            )?;
            if delimited(path)
                && !*sanitize
                && t.0.iter().any(|f| {
                    f.1.0 == Base::Text
                        && (f.2.join(&t.axes()).1 == Trust::Untrusted
                            || p.1
                                .iter()
                                .any(|s| s.1.1.all().join(&s.1.1.4).1 == Trust::Untrusted))
                })
            {
                return Err(Code::Denied);
            }
            (Target::File(path.clone()), *private)
        }
        Destination::DbUpsert(db, table, keys) => {
            require(!keys.is_empty())?;
            t.labels(keys)?;
            for n in keys {
                require(!t.field(n)?.1.1)?
            }
            (Target::Db(db.clone(), table.clone()), true)
        }
    };
    if !l.within(allows) || !l.0.is_empty() && !private {
        return Err(Code::Denied);
    }
    if let Some(c) = ctx {
        if !c
            .3
            .iter()
            .any(|g| matches!(g,Grant::AllowWrite(x,tags) if *x==target&&l.within(tags)))
        {
            return Err(Code::Denied);
        }
        if (!l.0.is_empty() || !c.4.is_empty())
            && (!c.2
                || !private
                || !c
                    .3
                    .iter()
                    .any(|g| matches!(g,Grant::AllowExport(x,tags) if *x==target&&l.within(tags))))
        {
            return Err(Code::Denied);
        }
    }
    Ok(())
}

pub fn job_outcome(p: &Program) -> Label {
    let mut l = p.2.iter().fold(
        p.1.iter().fold(bottom(), |l, x| l.join(&x.1.1.4)),
        |l, x| l.join(&x.0.4),
    );
    for s in &p.3 {
        if matches!(s.1.0, Destination::DbUpsert(..)) {
            l = l.join(&s.1.1.all());
        }
    }
    for t in &p.4 {
        let needed = fixtures::reachable(p, t);
        for s in &p.3 {
            if needed.contains(&s.2) {
                l = l.join(&s.1.1.all());
            }
        }
        for a in &t.2 {
            match a {
                Assertion::Assert(e) => l = l.join(&e.1).join(&e.2),
                Assertion::Equal(j, _) => {
                    if let Some(q) = p.2.get(*j) {
                        l = l.join(&q.0.all());
                    }
                }
            }
        }
    }
    l
}
