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
            return Ok(ScalarTy::required(Base::Int));
        };
        check_expr(e, &t.fields)?;
        if !matches!(
            self,
            Self::Min(_) | Self::Max(_) | Self::CountDistinct(_) | Self::CountIf(_)
        ) {
            require(e.grain.risk == Risk::Current)?
        }
        if let Self::Percentile(_, p) = self {
            require((0..=1_000_000_000_000_000_000).contains(p))?
        }
        Ok(match self {
            Self::CountIf(_) => {
                require(e.ty.base == Base::Bool)?;
                ScalarTy::required(Base::Int)
            }
            Self::CountDistinct(_) => ScalarTy::required(Base::Int),
            Self::Min(_) | Self::Max(_) => ScalarTy {
                base: e.ty.base,
                nullable: true,
            },
            _ => {
                require(matches!(e.ty.base, Base::Int | Base::Decimal | Base::Float))?;
                if matches!(self, Self::Sum(_)) {
                    ScalarTy {
                        base: e.ty.base,
                        nullable: false,
                    }
                } else {
                    ScalarTy {
                        base: if e.ty.base == Base::Float {
                            Base::Float
                        } else {
                            Base::Decimal
                        },
                        nullable: true,
                    }
                }
            }
        })
    }
}
pub fn summary(
    t: &TableTy,
    j: usize,
    reads: &[usize],
    ns: &[String],
    aggs: &[NamedAgg],
) -> Parsed<TableTy> {
    require(!aggs.is_empty())?;
    let d = t.axes().join(&t.labels(ns)?);
    let axes = if ns.is_empty() { bottom() } else { d.clone() };
    let mut fields = vec![];
    let mut outcome = t.outcome.clone();
    for n in ns {
        let mut f = t.field(n)?.clone();
        f.label = f.label.join(&d);
        fields.push(f)
    }
    let fresh_origins = grain::table_origins(t, reads, j);
    for (n, a) in aggs {
        let ty = a.ty(t)?;
        let mut label = d.clone();
        let mut grain = ColGrain {
            risk: Risk::Current,
            origins: fresh_origins.clone(),
        };
        if let Some(e) = a.arg() {
            label = label.join(&e.label);
            outcome = outcome.join(&e.failure);
            if !matches!(a, Agg::CountIf(_)) && !e.grain.origins.is_empty() {
                grain = e.grain.clone()
            }
        }
        if !matches!(a, Agg::Sum(_) | Agg::Count | Agg::CountIf(_)) {
            grain.risk = Risk::NonAdditive
        }
        if !matches!(a, Agg::Min(_) | Agg::Max(_)) {
            outcome = outcome.join(&label)
        }
        fields.push(Field {
            name: n.clone(),
            ty,
            label,
            grain,
            generation: Gen::Raw,
        })
    }
    let mut keys = vec![ns.to_vec()];
    keys.extend(t.grain.keys.iter().cloned());
    let mut out = TableTy {
        fields,
        membership: axes.clone(),
        order: axes,
        grain: Grain {
            keys,
            singleton: ns.is_empty() || t.grain.singleton,
        },
        outcome,
    };
    grain::retain(&mut out, ns);
    Ok(out)
}
