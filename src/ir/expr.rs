#![forbid(unsafe_code)]
use super::{check::*, *};

fn numeric(b: Base) -> bool {
    matches!(b, Base::Int | Base::Decimal | Base::Float)
}
fn unary(op: Unary, t: ScalarTy) -> Parsed<Base> {
    Ok(match (op, t.0) {
        (Unary::Neg, b) if numeric(b) => b,
        (Unary::Not, Base::Bool) | (Unary::Empty, Base::Text) => Base::Bool,
        (Unary::Trim | Unary::Lower | Unary::ValidateToken, Base::Text) => Base::Text,
        (Unary::Coarsen, Base::Date) => Base::Date,
        (Unary::ToDecimal, Base::Int) => Base::Decimal,
        _ => return Err(Code::Invalid),
    })
}
fn binary(op: Binary, a: ScalarTy, b: ScalarTy) -> Parsed<ScalarTy> {
    use Binary::*;
    require(a.0 == b.0)?;
    let optional = a.1 || b.1;
    Ok(match op {
        Add | Sub | Mul | Div if numeric(a.0) => ScalarTy(a.0, optional),
        Eq | Ne => ScalarTy(Base::Bool, false),
        Lt | Le | Gt | Ge => ScalarTy(Base::Bool, optional),
        Contains if a.0 == Base::Text => ScalarTy(Base::Bool, optional),
        And | Or if a.0 == Base::Bool && !optional => a,
        Default if a.1 => b,
        _ => return Err(Code::Invalid),
    })
}
fn infer(e: &Expr, fields: &[Field]) -> Parsed<(ScalarTy, Label, Label, ColGrain)> {
    let mut label = bottom();
    let mut failure = bottom();
    let mut risk = Risk::Current;
    let mut origins = vec![];
    let mut child = |x: &Expr| -> Parsed<ScalarTy> {
        label = label.join(&x.1);
        failure = failure.join(&x.2);
        risk = risk.max(x.3.0);
        origins.extend_from_slice(&x.3.1);
        Ok(x.0)
    };
    let mut fallible = false;
    let ty = match &e.4 {
        Term::Lit(v) => {
            require(v.valid())?;
            v.0
        }
        Term::Field(n) => {
            let f = fields.iter().find(|f| f.0 == *n).ok_or(Code::Invalid)?;
            label = f.2.clone();
            risk = f.3.0;
            origins = f.3.1.clone();
            f.1
        }
        Term::If(c, a, b) => {
            require(child(c)? == ScalarTy(Base::Bool, false))?;
            let (x, y) = (child(a)?, child(b)?);
            require(x.0 == y.0)?;
            failure = failure.join(&c.1);
            ScalarTy(x.0, x.1 || y.1)
        }
        Term::Un(op, x) => {
            let t = child(x)?;
            fallible = matches!(op, Unary::ValidateToken) || *op == Unary::Neg && t.0 == Base::Int;
            ScalarTy(unary(*op, t)?, t.1)
        }
        Term::Bin(op, x, y) => {
            let t = binary(*op, child(x)?, child(y)?)?;
            fallible = matches!(op, Binary::Add | Binary::Sub | Binary::Mul | Binary::Div);
            if matches!(op, Binary::And | Binary::Or | Binary::Default) {
                failure = failure.join(&x.1)
            }
            if (*op == Binary::Div && !matches!(y.4, Term::Lit(_)))
                || (*op == Binary::Mul
                    && !matches!(x.4, Term::Lit(_))
                    && !matches!(y.4, Term::Lit(_)))
            {
                risk = Risk::NonAdditive
            }
            t
        }
        Term::Interpolate(_, parts) => {
            for (x, _) in parts {
                child(x)?;
            }
            ScalarTy(Base::Text, false)
        }
        Term::Bucket(x, w) => {
            let t = child(x)?;
            require(t.0 == Base::Int && *w > 0)?;
            fallible = true;
            t
        }
        Term::Round(x, n) => {
            let t = child(x)?;
            require(t.0 == Base::Decimal && *n <= 18)?;
            fallible = true;
            t
        }
    };
    if fallible {
        failure = failure.join(&label)
    }
    if let Term::Un(Unary::ValidateToken, x) = &e.4
        && !ty.1
    {
        label.1 = x.2.1;
    }
    origins.sort_by_cached_key(Wire::render);
    origins.dedup();
    Ok((ty, label, failure, ColGrain(risk, origins)))
}

fn children(e: &mut Expr) -> Vec<&mut Expr> {
    match &mut e.4 {
        Term::Lit(_) | Term::Field(_) => vec![],
        Term::If(c, a, b) => vec![c, a, b],
        Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => vec![a],
        Term::Bin(_, a, b) => vec![a, b],
        Term::Interpolate(_, parts) => parts.iter_mut().map(|p| &mut p.0).collect(),
    }
}
pub fn annotate(e: &mut Expr, fields: &[Field]) -> Parsed<()> {
    for x in children(e) {
        annotate(x, fields)?
    }
    (e.0, e.1, e.2, e.3) = infer(e, fields)?;
    Ok(())
}
pub fn check_expr(e: &Expr, fields: &[Field]) -> Parsed<()> {
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let (t, l, f, g) = infer(x, fields)?;
        require((t, &l, &f, &g) == (x.0, &x.1, &x.2, &x.3))?;
        match &x.4 {
            Term::Lit(_) | Term::Field(_) => (),
            Term::If(c, a, b) => todo.extend([c.as_ref(), a, b]),
            Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => todo.push(a),
            Term::Bin(_, a, b) => todo.extend([a.as_ref(), b]),
            Term::Interpolate(_, parts) => todo.extend(parts.iter().map(|p| &p.0)),
        }
    }
    Ok(())
}
