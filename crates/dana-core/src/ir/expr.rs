#![forbid(unsafe_code)]
use super::{check::*, *};

fn numeric(b: Base) -> bool {
    matches!(b, Base::Int | Base::Decimal | Base::Float)
}
fn unary(op: &Unary, t: ScalarTy) -> Parsed<ScalarTy> {
    use Unary::*;
    let opt = t.nullable;
    Ok(match (op, t.base) {
        (Neg, b) if numeric(b) || b == Base::Duration => ScalarTy {
            base: b,
            nullable: opt,
        },
        (Abs, b) if numeric(b) => ScalarTy {
            base: b,
            nullable: opt,
        },
        (Floor | Ceil, Base::Decimal | Base::Float) => ScalarTy {
            base: t.base,
            nullable: opt,
        },
        (Not, Base::Bool) | (Empty, Base::Text) => ScalarTy {
            base: Base::Bool,
            nullable: opt,
        },
        (Trim | Lower | Upper | ValidateToken, Base::Text) => ScalarTy {
            base: Base::Text,
            nullable: opt,
        },
        (ValidatePattern(pat), Base::Text) => {
            require(pattern::valid_pattern(pat))?;
            ScalarTy {
                base: Base::Text,
                nullable: opt,
            }
        }
        (Len, Base::Text) => ScalarTy {
            base: Base::Int,
            nullable: opt,
        },
        (Coarsen, Base::Date) | (ToDate, Base::Timestamp) => ScalarTy {
            base: Base::Date,
            nullable: opt,
        },
        (Year | Month | Day | Dow, Base::Date | Base::Timestamp) | (Hour, Base::Timestamp) => {
            ScalarTy {
                base: Base::Int,
                nullable: opt,
            }
        }
        (ToDecimal, Base::Int) => ScalarTy {
            base: Base::Decimal,
            nullable: opt,
        },
        (ToInt, Base::Decimal | Base::Float) => ScalarTy {
            base: Base::Int,
            nullable: opt,
        },
        (ToFloat, Base::Int | Base::Decimal) => ScalarTy {
            base: Base::Float,
            nullable: opt,
        },
        (TryParseInt, Base::Text) => ScalarTy::optional(Base::Int),
        (TryParseDecimal, Base::Text) => ScalarTy::optional(Base::Decimal),
        (TryParseFloat, Base::Text) => ScalarTy::optional(Base::Float),
        (TryParseBool, Base::Text) => ScalarTy::optional(Base::Bool),
        (TryParseDate, Base::Text) => ScalarTy::optional(Base::Date),
        (TryParseTimestamp, Base::Text) => ScalarTy::optional(Base::Timestamp),
        _ => return Err(Code::Invalid),
    })
}
fn binary(op: Binary, a: ScalarTy, b: ScalarTy) -> Parsed<ScalarTy> {
    use Binary::*;
    let optional = a.nullable || b.nullable;
    Ok(match (op, a.base, b.base) {
        (Add, Base::Date, Base::Int) | (Sub, Base::Date, Base::Int) => ScalarTy {
            base: Base::Date,
            nullable: optional,
        },
        (Sub, Base::Date, Base::Date) => ScalarTy {
            base: Base::Int,
            nullable: optional,
        },
        (Add | Sub, Base::Timestamp, Base::Duration) => ScalarTy {
            base: Base::Timestamp,
            nullable: optional,
        },
        (Sub, Base::Timestamp, Base::Timestamp) | (Add | Sub, Base::Duration, Base::Duration) => {
            ScalarTy {
                base: Base::Duration,
                nullable: optional,
            }
        }
        (Add | Sub | Mul | Div, x, y) if x == y && numeric(x) => ScalarTy {
            base: x,
            nullable: optional,
        },
        (Mod, Base::Int, Base::Int) => ScalarTy {
            base: Base::Int,
            nullable: optional,
        },
        (Mod, Base::Decimal, Base::Decimal) => ScalarTy {
            base: Base::Decimal,
            nullable: optional,
        },
        (Eq | Ne, x, y) if x == y => ScalarTy::required(Base::Bool),
        (Lt | Le | Gt | Ge, x, y) if x == y => ScalarTy {
            base: Base::Bool,
            nullable: optional,
        },
        (Contains | StartsWith | EndsWith, Base::Text, Base::Text) => ScalarTy {
            base: Base::Bool,
            nullable: optional,
        },
        (And | Or, Base::Bool, Base::Bool) if !optional => a,
        (Default, x, y) if x == y && a.nullable => b,
        _ => return Err(Code::Invalid),
    })
}
fn ternary(op: Ternary, a: ScalarTy, b: ScalarTy, c: ScalarTy) -> Parsed<ScalarTy> {
    let optional = a.nullable || b.nullable || c.nullable;
    Ok(match (op, a.base, b.base, c.base) {
        (Ternary::Replace, Base::Text, Base::Text, Base::Text)
        | (Ternary::Slice, Base::Text, Base::Int, Base::Int) => ScalarTy {
            base: Base::Text,
            nullable: optional,
        },
        (Ternary::Split, Base::Text, Base::Text, Base::Int) => ScalarTy::optional(Base::Text),
        _ => return Err(Code::Invalid),
    })
}
fn infer(e: &Expr, fields: &[Field]) -> Parsed<(ScalarTy, Label, Label, ColGrain)> {
    let mut label = bottom();
    let mut failure = bottom();
    let mut risk = Risk::Current;
    let mut origins = vec![];
    let mut child = |x: &Expr| -> Parsed<ScalarTy> {
        label = label.join(&x.label);
        failure = failure.join(&x.failure);
        risk = risk.max(x.grain.risk);
        origins.extend_from_slice(&x.grain.origins);
        Ok(x.ty)
    };
    let mut fallible = false;
    let ty = match &e.term {
        Term::Lit(v) => {
            require(v.valid())?;
            v.0
        }
        Term::Field(n) => {
            let f = fields.iter().find(|f| f.name == *n).ok_or(Code::Invalid)?;
            label = f.label.clone();
            risk = f.grain.risk;
            origins = f.grain.origins.clone();
            f.ty
        }
        Term::If(c, a, b) => {
            require(child(c)? == ScalarTy::required(Base::Bool))?;
            let (x, y) = (child(a)?, child(b)?);
            require(x.base == y.base)?;
            failure = failure.join(&c.label);
            ScalarTy {
                base: x.base,
                nullable: x.nullable || y.nullable,
            }
        }
        Term::Un(op, x) => {
            let t = child(x)?;
            fallible = op.is_validation() || op.is_arith_fallible(t.base);
            unary(op, t)?
        }
        Term::Bin(op, x, y) => {
            let t = binary(*op, child(x)?, child(y)?)?;
            fallible = op.is_arith_fallible();
            if matches!(op, Binary::And | Binary::Or | Binary::Default) {
                failure = failure.join(&x.label)
            }
            if *op == Binary::Div && !matches!(y.term, Term::Lit(_)) {
                risk = Risk::NonAdditive
            }
            t
        }
        Term::Ter(op, x, y, z) => ternary(*op, child(x)?, child(y)?, child(z)?)?,
        Term::Interpolate(_, parts) => {
            for (x, _) in parts {
                child(x)?;
            }
            ScalarTy::required(Base::Text)
        }
        Term::Bucket(x, w) => {
            let t = child(x)?;
            require(t.base == Base::Int && *w > 0)?;
            fallible = true;
            t
        }
        Term::Round(x, n) => {
            let t = child(x)?;
            require(t.base == Base::Decimal && *n <= 18)?;
            fallible = true;
            t
        }
    };
    if !matches!(e.term, Term::Field(_)) && !grain::coherent_origins(&origins) {
        risk = Risk::NonAdditive;
    }
    if fallible {
        failure = failure.join(&label)
    }
    if let Term::Un(op, x) = &e.term
        && ((op.is_validation() && !ty.nullable) || (op.is_try_parse() && !x.ty.nullable))
    {
        label.trust = x.failure.trust;
    }
    origins.sort_by_cached_key(Wire::render);
    origins.dedup();
    Ok((ty, label, failure, ColGrain { risk, origins }))
}

fn children(e: &Expr) -> Vec<&Expr> {
    match &e.term {
        Term::Lit(_) | Term::Field(_) => vec![],
        Term::If(c, a, b) | Term::Ter(_, c, a, b) => vec![c, a, b],
        Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => vec![a],
        Term::Bin(_, a, b) => vec![a, b],
        Term::Interpolate(_, parts) => parts.iter().map(|p| &p.0).collect(),
    }
}

fn rebuild<E>(
    root: &Expr,
    mut visit: impl FnMut(&mut Expr) -> std::result::Result<(), E>,
) -> std::result::Result<Expr, E> {
    let mut parents = Vec::new();
    let mut current = (root, children(root).into_iter(), Vec::<Expr>::new());
    loop {
        if let Some(child) = current.1.next() {
            parents.push(current);
            current = (child, children(child).into_iter(), vec![]);
            continue;
        }
        let (x, _, mut args) = current;
        let term = match &x.term {
            Term::Lit(v) => Term::Lit(v.clone()),
            Term::Field(n) => Term::Field(n.clone()),
            Term::If(..) => Term::If(
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
            ),
            Term::Un(op, _) => Term::Un(op.clone(), Box::new(args.remove(0))),
            Term::Bin(op, ..) => Term::Bin(*op, Box::new(args.remove(0)), Box::new(args.remove(0))),
            Term::Ter(op, ..) => Term::Ter(
                *op,
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
            ),
            Term::Bucket(_, n) => Term::Bucket(Box::new(args.remove(0)), *n),
            Term::Round(_, n) => Term::Round(Box::new(args.remove(0)), *n),
            Term::Interpolate(s, parts) => Term::Interpolate(
                s.clone(),
                args.into_iter()
                    .zip(parts.iter().map(|p| p.1.clone()))
                    .collect(),
            ),
        };
        let mut node = Expr {
            ty: x.ty,
            label: x.label.clone(),
            failure: x.failure.clone(),
            grain: x.grain.clone(),
            term,
        };
        visit(&mut node)?;
        let Some(parent) = parents.pop() else {
            return Ok(node);
        };
        current = parent;
        current.2.push(node);
    }
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        match rebuild(self, |_| Ok::<_, std::convert::Infallible>(())) {
            Ok(e) => e,
            Err(never) => match never {},
        }
    }
}

pub fn annotate(e: &mut Expr, fields: &[Field]) -> Parsed<()> {
    *e = rebuild(e, |x| {
        (x.ty, x.label, x.failure, x.grain) = infer(x, fields)?;
        Ok::<_, Code>(())
    })?;
    Ok(())
}

pub fn check_expr(e: &Expr, fields: &[Field]) -> Parsed<()> {
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let (t, l, f, g) = infer(x, fields)?;
        require((t, &l, &f, &g) == (x.ty, &x.label, &x.failure, &x.grain))?;
        todo.extend(children(x))
    }
    Ok(())
}
