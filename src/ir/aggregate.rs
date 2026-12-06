#![forbid(unsafe_code)]
use super::{check::*, expr::check_expr, *};
impl Agg {
    pub fn arg(&self) -> Option<&Expr> {
        match self {
            Self::Count => None,
            Self::CountDistinct(e)
            | Self::CountIf(e)
            | Self::Sum(e)
            | Self::Min(e)
            | Self::Max(e)
            | Self::Mean(e)
            | Self::Variance(e)
            | Self::Stddev(e)
            | Self::Median(e)
            | Self::Percentile(e, _) => Some(e),
        }
    }
    pub fn blending(&self) -> bool {
        !matches!(
            self,
            Self::Min(_) | Self::Max(_) | Self::Median(_) | Self::Percentile(..)
        )
    }
    pub fn ty(&self, t: &TableTy) -> Parsed<ScalarTy> {
        let Some(e) = self.arg() else {
            return Ok(ScalarTy(Base::Int, false));
        };
        check_expr(e, &t.0)?;
        if !matches!(self, Self::Min(_) | Self::Max(_) | Self::CountDistinct(_)) {
            require(e.3.0 == Risk::Current)?
        }
        if let Self::Percentile(_, p) = self {
            require((0..=1_000_000_000_000_000_000).contains(p))?
        }
        Ok(match self {
            Self::CountIf(_) => {
                require(e.0.0 == Base::Bool)?;
                ScalarTy(Base::Int, false)
            }
            Self::CountDistinct(_) => ScalarTy(Base::Int, false),
            Self::Min(_) | Self::Max(_) => ScalarTy(e.0.0, true),
            _ => {
                require(matches!(e.0.0, Base::Int | Base::Decimal | Base::Float))?;
                if matches!(self, Self::Sum(_)) {
                    ScalarTy(e.0.0, false)
                } else {
                    ScalarTy(
                        if e.0.0 == Base::Float {
                            Base::Float
                        } else {
                            Base::Decimal
                        },
                        true,
                    )
                }
            }
        })
    }
}
pub fn summary(t: &TableTy, j: usize, ns: &[String], aggs: &[NamedAgg]) -> Parsed<TableTy> {
    require(!aggs.is_empty())?;
    let d = t.axes().join(&t.labels(ns)?);
    let axes = if ns.is_empty() { bottom() } else { d.clone() };
    let mut fields = vec![];
    let mut outcome = t.4.clone();
    for n in ns {
        let mut f = t.field(n)?.clone();
        f.2 = f.2.join(&d);
        fields.push(f)
    }
    for (n, a) in aggs {
        let ty = a.ty(t)?;
        let mut label = d.clone();
        let mut grain = ColGrain(Risk::Current, vec![Origin(j, vec![])]);
        if let Some(e) = a.arg() {
            label = label.join(&e.1);
            outcome = outcome.join(&e.2);
            if !e.3.1.is_empty() {
                grain = e.3.clone()
            }
        }
        if !matches!(a, Agg::Sum(_) | Agg::Count) {
            grain.0 = Risk::NonAdditive
        }
        if !matches!(a, Agg::Min(_) | Agg::Max(_)) {
            outcome = outcome.join(&label)
        }
        fields.push(Field(n.clone(), ty, label, grain, Gen::Raw))
    }
    let mut out = TableTy(
        fields,
        axes.clone(),
        axes,
        Grain(vec![ns.to_vec()], ns.is_empty()),
        outcome,
    );
    grain::retain(&mut out, ns);
    Ok(out)
}
