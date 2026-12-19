#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};
use std::collections::BTreeSet;

fn source_origins(p: &Program, i: usize, grain: &Grain) -> Vec<Origin> {
    match p.plans.iter().position(|q| q.1 == Op::Read(i, Arm::Ok)) {
        None => vec![],
        Some(j) if grain.keys.is_empty() => vec![Origin {
            plan: j,
            stream: 0,
            determinant: vec![],
        }],
        Some(j) => grain
            .keys
            .iter()
            .map(|k| Origin {
                plan: j,
                stream: 0,
                determinant: k.clone(),
            })
            .collect(),
    }
}

fn build_source_fields(
    cols: &[Column],
    db: bool,
    t: &TableTy,
    origins: &[Origin],
) -> Parsed<Vec<Field>> {
    let mut fields = Vec::with_capacity(cols.len());
    for Column {
        name: n,
        raw: _,
        ty,
        label: l,
        risk: r,
        person,
        predicate: _,
    } in cols
    {
        require(
            identifier(n)
                && (db || l.join(&t.membership) == t.membership && l.join(&t.order) == t.order)
                && *r != Risk::FannedOut
                && (!person || !ty.nullable),
        )?;
        fields.push(Field {
            name: n.clone(),
            ty: *ty,
            label: l.clone(),
            grain: ColGrain {
                risk: *r,
                origins: origins.to_vec(),
            },
            generation: Gen::Raw,
        });
    }
    Ok(fields)
}

fn verify_bad_table(
    p: &Program,
    i: usize,
    t: &TableTy,
    bad: &Option<TableTy>,
    all_label: &Label,
) -> Parsed<()> {
    let b = bad.as_ref().ok_or(Code::Invalid)?;
    let intro_bad = p.plans.iter().position(|q| q.1 == Op::Read(i, Arm::Bad));
    let q = ["line", "column", "error_kind"]
        .into_iter()
        .map(|n| Field {
            name: n.into(),
            ty: ScalarTy {
                base: if n == "line" { Base::Int } else { Base::Text },
                nullable: false,
            },
            label: all_label.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: intro_bad
                    .map(|j| Origin {
                        plan: j,
                        stream: 0,
                        determinant: vec!["line".into()],
                    })
                    .into_iter()
                    .collect(),
            },
            generation: Gen::Raw,
        })
        .collect();
    require(
        *b == TableTy {
            fields: q,
            membership: t.membership.clone(),
            order: t.order.clone(),
            grain: Grain {
                keys: vec![vec!["line".into()]],
                singleton: false,
            },
            outcome: all_label.clone(),
        },
    )
}

fn check_source_access(
    p: &Program,
    adapter: &Adapter,
    all_label: &Label,
    ctx: Option<&Context>,
) -> std::result::Result<(), CheckErr> {
    if let Some(c) = ctx {
        let target = match adapter {
            Adapter::File(path, _) => Target::File(path.clone()),
            Adapter::Db(db, table) => Target::Db(db.clone(), table.clone()),
        };
        if !c.grants.iter().any(
            |g| matches!(g, Grant::AllowRead(x, tags) if *x == target && all_label.within(tags)),
        ) {
            return Err(CheckErr::ReadDenied);
        }
    }
    if let Some(tag) = all_label.tags.iter().find(|tag| !p.tags.contains(tag)) {
        return Err(CheckErr::UndeclaredSourceTag(tag.clone()));
    }
    Ok(())
}

pub fn source(
    p: &Program,
    i: usize,
    s: &Source,
    ctx: Option<&Context>,
) -> std::result::Result<(), CheckErr> {
    let Source {
        name,
        ty: SourceTy(adapter, t, bad),
        columns: cols,
        keys,
    } = s;
    require(
        identifier(name)
            && !cols.is_empty()
            && cols.iter().map(|c| &c.name).collect::<BTreeSet<_>>().len() == cols.len()
            && cols.iter().map(|c| &c.raw).collect::<BTreeSet<_>>().len() == cols.len(),
    )?;
    let db = matches!(adapter, Adapter::Db(..));
    let all_label = t.all();
    require(t.outcome == all_label)?;
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
    require(t.grain == grain)?;
    for key in keys {
        require(!key.is_empty())?;
        t.labels(key)?;
        for n in key {
            require(!t.field(n)?.ty.nullable)?;
        }
    }
    let origins = source_origins(p, i, &grain);
    let fields = build_source_fields(cols, db, t, &origins)?;
    require(fields == t.fields)?;
    for e in cols.iter().filter_map(|c| c.predicate.as_ref()) {
        check_expr(e, &fields)?;
        require(e.ty == ScalarTy::required(Base::Bool))?;
    }
    if db {
        let ordering = keys.first().cloned().unwrap_or_else(|| t.names());
        require(bad.is_none() && t.order.join(&t.labels(&ordering)?) == t.order)?;
    } else {
        verify_bad_table(p, i, t, bad, &all_label)?;
    }
    check_source_access(p, adapter, &all_label, ctx)
}
