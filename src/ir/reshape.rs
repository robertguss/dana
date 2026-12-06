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
        let mut origins = vec![Origin(i, vec![])];
        if let Some(e) = w.arg() {
            check_expr(e, &t.0)?;
            l = l.join(&e.1);
            out.4 = out.4.join(&e.2);
            if !e.3.1.is_empty() {
                origins = e.3.1.clone()
            }
        }
        let ty = match w {
            Win::Lag(e) | Win::Lead(e) => ScalarTy(e.0.0, true),
            Win::Rank | Win::RowNumber => ScalarTy(Base::Int, false),
            Win::RunningSum(e) => Agg::Sum(e.clone()).ty(t)?,
            Win::RollingMean(e, n) => {
                require(*n > 0)?;
                Agg::Mean(e.clone()).ty(t)?
            }
        };
        if !matches!(w, Win::Lag(_) | Win::Lead(_)) {
            out.4 = out.4.join(&l)
        }
        out.0.push(Field(
            name.clone(),
            ty,
            l,
            ColGrain(Risk::NonAdditive, origins),
            Gen::Raw,
        ))
    }
    Ok(out)
}
pub fn wider(t: &TableTy, name: &str, value: &str, cols: &[String]) -> Parsed<TableTy> {
    require(name != value && !cols.is_empty() && t.field(name)?.1 == ScalarTy(Base::Text, false))?;
    let v = t.field(value)?;
    let mut out = t.clone();
    out.0.retain(|f| f.0 != name && f.0 != value);
    let ns = out.names();
    let d = out.all().join(&t.field(name)?.2);
    for f in &mut out.0 {
        f.2 = f.2.join(&d)
    }
    for n in cols {
        out.0.push(Field(
            n.clone(),
            ScalarTy(v.1.0, true),
            v.2.join(&d),
            v.3.clone(),
            Gen::Raw,
        ))
    }
    out.axes_to(d.clone());
    out.4 = out.4.join(&d);
    out.3 = Grain(vec![ns.clone()], ns.is_empty());
    grain::retain(&mut out, &ns);
    Ok(out)
}
pub fn longer(t: &TableTy, i: usize, cols: &[String], name: &str, value: &str) -> Parsed<TableTy> {
    let first = t.field(cols.first().ok_or(Code::Invalid)?)?;
    let mut g = first.3.clone();
    g.0 = Risk::NonAdditive;
    for n in cols {
        let f = t.field(n)?;
        require(f.1 == first.1)?;
        g.merge(&f.3)
    }
    let mut out = t.clone();
    out.0.retain(|f| !cols.contains(&f.0));
    let ns = out.names();
    for f in &mut out.0 {
        f.3.fan()
    }
    out.0.push(Field(
        name.into(),
        ScalarTy(Base::Text, false),
        bottom(),
        ColGrain(Risk::Current, vec![Origin(i, vec![])]),
        Gen::Raw,
    ));
    out.0
        .push(Field(value.into(), first.1, t.labels(cols)?, g, Gen::Raw));
    grain::retain(&mut out, &ns);
    for k in &mut out.3.0 {
        k.push(name.into())
    }
    out.3.1 &= cols.len() == 1;
    Ok(out)
}
