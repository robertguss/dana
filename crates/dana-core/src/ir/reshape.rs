#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};

impl Win {
    pub fn arg(&self) -> Option<&Expr> {
        match self {
            Self::Lag(e) | Self::Lead(e) | Self::RunningSum(e) | Self::RollingMean(e, _) => Some(e),
            _ => None,
        }
    }
}
pub fn window(
    t: &TableTy,
    i: usize,
    ns: &[String],
    orders: &[Order],
    wins: &[NamedWin],
) -> Parsed<TableTy> {
    require(!orders.is_empty() && !wins.is_empty())?;
    let d = t
        .axes()
        .join(&t.labels(ns)?)
        .join(&t.labels(&orders.iter().map(|o| o.name().clone()).collect::<Vec<_>>())?);
    let mut out = t.clone();
    for (name, w) in wins {
        let mut l = d.clone();
        let mut origins = vec![Origin {
            plan: i,
            stream: 0,
            determinant: vec![],
        }];
        if let Some(e) = w.arg() {
            check_expr(e, &t.fields)?;
            l = l.join(&e.label);
            out.outcome = out.outcome.join(&e.failure);
            if !e.grain.origins.is_empty() {
                origins = e.grain.origins.clone()
            }
        }
        let ty = match w {
            Win::Lag(e) | Win::Lead(e) => ScalarTy {
                base: e.ty.base,
                nullable: true,
            },
            Win::Rank | Win::RowNumber => ScalarTy::required(Base::Int),
            Win::RunningSum(e) => Agg::Sum(e.clone()).ty(t)?,
            Win::RollingMean(e, n) => {
                require(*n > 0)?;
                Agg::Mean(e.clone()).ty(t)?
            }
        };
        if !matches!(w, Win::Lag(_) | Win::Lead(_)) {
            out.outcome = out.outcome.join(&l)
        }
        out.fields.push(Field {
            name: name.clone(),
            ty,
            label: l,
            grain: ColGrain {
                risk: Risk::NonAdditive,
                origins,
            },
            generation: Gen::Raw,
        })
    }
    Ok(out)
}
pub fn wider(t: &TableTy, name: &str, value: &str, cols: &[String]) -> Parsed<TableTy> {
    require(
        name != value && !cols.is_empty() && t.field(name)?.ty == ScalarTy::required(Base::Text),
    )?;
    let v = t.field(value)?;
    let mut out = t.clone();
    out.fields.retain(|f| f.name != name && f.name != value);
    let ns = out.names();
    let d = out.all().join(&t.field(name)?.label);
    for f in &mut out.fields {
        f.label = f.label.join(&d)
    }
    for n in cols {
        out.fields.push(Field {
            name: n.clone(),
            ty: ScalarTy {
                base: v.ty.base,
                nullable: true,
            },
            label: v.label.join(&d),
            grain: v.grain.clone(),
            generation: Gen::Raw,
        })
    }
    out.axes_to(d.clone());
    out.outcome = out.outcome.join(&d);
    out.grain = Grain {
        keys: vec![ns.clone()],
        singleton: ns.is_empty(),
    };
    grain::retain(&mut out, &ns);
    Ok(out)
}
pub fn longer(t: &TableTy, i: usize, cols: &[String], name: &str, value: &str) -> Parsed<TableTy> {
    let first = t.field(cols.first().ok_or(Code::Invalid)?)?;
    let mut g = first.grain.clone();
    g.risk = Risk::NonAdditive;
    for n in cols {
        let f = t.field(n)?;
        require(f.ty == first.ty)?;
        g.merge(&f.grain)
    }
    let mut out = t.clone();
    out.fields.retain(|f| !cols.contains(&f.name));
    let ns = out.names();
    for f in &mut out.fields {
        f.grain.fan()
    }
    out.fields.push(Field {
        name: name.into(),
        ty: ScalarTy::required(Base::Text),
        label: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![Origin {
                plan: i,
                stream: 0,
                determinant: vec![],
            }],
        },
        generation: Gen::Raw,
    });
    out.fields.push(Field {
        name: value.into(),
        ty: first.ty,
        label: t.labels(cols)?,
        grain: g,
        generation: Gen::Raw,
    });
    grain::retain(&mut out, &ns);
    for k in &mut out.grain.keys {
        k.push(name.into())
    }
    out.grain.singleton &= cols.len() == 1;
    Ok(out)
}
