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
        if x.3
            .1
            .iter()
            .any(|o| origins.iter().any(|prior: &Origin| prior.0 == o.0))
        {
            risk = Risk::NonAdditive;
        }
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

fn children(e: &Expr) -> Vec<&Expr> {
    match &e.4 {
        Term::Lit(_) | Term::Field(_) => vec![],
        Term::If(c, a, b) => vec![c, a, b],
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
        let term = match &x.4 {
            Term::Lit(v) => Term::Lit(v.clone()),
            Term::Field(n) => Term::Field(n.clone()),
            Term::If(..) => Term::If(
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
                Box::new(args.remove(0)),
            ),
            Term::Un(op, _) => Term::Un(*op, Box::new(args.remove(0))),
            Term::Bin(op, ..) => Term::Bin(*op, Box::new(args.remove(0)), Box::new(args.remove(0))),
            Term::Bucket(_, n) => Term::Bucket(Box::new(args.remove(0)), *n),
            Term::Round(_, n) => Term::Round(Box::new(args.remove(0)), *n),
            Term::Interpolate(s, parts) => Term::Interpolate(
                s.clone(),
                args.into_iter()
                    .zip(parts.iter().map(|p| p.1.clone()))
                    .collect(),
            ),
        };
        let mut node = Expr(x.0, x.1.clone(), x.2.clone(), x.3.clone(), term);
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
        (x.0, x.1, x.2, x.3) = infer(x, fields)?;
        Ok::<_, Code>(())
    })?;
    Ok(())
}

pub fn check_expr(e: &Expr, fields: &[Field]) -> Parsed<()> {
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let (t, l, f, g) = infer(x, fields)?;
        require((t, &l, &f, &g) == (x.0, &x.1, &x.2, &x.3))?;
        todo.extend(children(x))
    }
    Ok(())
}
