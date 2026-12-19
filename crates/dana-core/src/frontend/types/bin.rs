#![forbid(unsafe_code)]
use super::budget::LowerBudget;
use super::{LowerEnv, LowerErr, lower_res, make_expr};
use crate::frontend::{
    Diagnostic, Span,
    ast::{BinOp, Expr},
};
use crate::ir::{Base, Binary, Expr as IrExpr, ScalarTy, Term};

pub(super) fn lower_pair(
    a: &Expr,
    b: &Expr,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<(IrExpr, IrExpr), LowerErr> {
    if let Some(base) = ctx_base {
        let la = lower_res(a, Some(base), env, budget)?;
        let lb = lower_res(b, Some(base), env, budget)?;
        return Ok((la, lb));
    }
    match lower_res(a, None, env, budget) {
        Ok(la) => {
            let lb = lower_res(b, Some(la.ty.base), env, budget)?;
            Ok((la, lb))
        }
        Err(LowerErr::AmbiguousNone(_)) => {
            let lb = lower_res(b, None, env, budget)?;
            let la = lower_res(a, Some(lb.ty.base), env, budget)?;
            Ok((la, lb))
        }
        Err(err) => Err(err),
    }
}

pub(super) fn lower_bin(
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    match op {
        BinOp::And | BinOp::Or => lower_bool_bin(op, a, b, span, env, budget),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            lower_cmp_bin(op, a, b, span, env, budget)
        }
        BinOp::Add => lower_add(a, b, span, ctx_base, env, budget),
        BinOp::Sub => lower_sub(a, b, span, ctx_base, env, budget),
        BinOp::Mul | BinOp::Div => lower_mul_div(op, a, b, span, ctx_base, env, budget),
        BinOp::Mod => lower_mod(a, b, span, ctx_base, env, budget),
        BinOp::Coalesce => lower_coalesce(a, b, span, ctx_base, env, budget),
    }
}

fn lower_bool_bin(
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let la = lower_res(a, Some(Base::Bool), env, budget)?;
    let lb = lower_res(b, Some(Base::Bool), env, budget)?;
    if la.ty != ScalarTy::required(Base::Bool) || lb.ty != ScalarTy::required(Base::Bool) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            "boolean connectives require required Bool operands",
        )));
    }
    let ir_op = if op == BinOp::And {
        Binary::And
    } else {
        Binary::Or
    };
    Ok(make_expr(
        ScalarTy::required(Base::Bool),
        Term::Bin(ir_op, Box::new(la), Box::new(lb)),
    ))
}

fn lower_cmp_bin(
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let (la, lb) = lower_pair(a, b, None, env, budget)?;
    if la.ty.base != lb.ty.base {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            format!("cannot compare {:?} and {:?}", la.ty.base, lb.ty.base),
        )));
    }
    let ir_op = match op {
        BinOp::Eq => Binary::Eq,
        BinOp::Ne => Binary::Ne,
        BinOp::Lt => Binary::Lt,
        BinOp::Le => Binary::Le,
        BinOp::Gt => Binary::Gt,
        _ => Binary::Ge,
    };
    let nullable = match op {
        BinOp::Eq | BinOp::Ne => false,
        _ => la.ty.nullable || lb.ty.nullable,
    };
    Ok(make_expr(
        ScalarTy {
            base: Base::Bool,
            nullable,
        },
        Term::Bin(ir_op, Box::new(la), Box::new(lb)),
    ))
}

fn lower_mul_div(
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let hint = ctx_base.filter(|base| matches!(base, Base::Int | Base::Decimal | Base::Float));
    let (la, lb) = lower_pair(a, b, hint, env, budget)?;
    if !matches!(la.ty.base, Base::Int | Base::Decimal | Base::Float) || la.ty.base != lb.ty.base {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            format!(
                "arithmetic requires matching numeric types, found {:?} and {:?}",
                la.ty.base, lb.ty.base
            ),
        )));
    }
    let ir_op = if op == BinOp::Mul {
        Binary::Mul
    } else {
        Binary::Div
    };
    Ok(make_expr(
        ScalarTy {
            base: la.ty.base,
            nullable: la.ty.nullable || lb.ty.nullable,
        },
        Term::Bin(ir_op, Box::new(la), Box::new(lb)),
    ))
}

fn lower_mod(
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let hint = ctx_base.filter(|base| matches!(base, Base::Int | Base::Decimal));
    let (la, lb) = lower_pair(a, b, hint, env, budget)?;
    if !matches!(la.ty.base, Base::Int | Base::Decimal) || la.ty.base != lb.ty.base {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            format!(
                "'%' requires matching Int or Decimal operands, found {:?} and {:?}",
                la.ty.base, lb.ty.base
            ),
        )));
    }
    Ok(make_expr(
        ScalarTy {
            base: la.ty.base,
            nullable: la.ty.nullable || lb.ty.nullable,
        },
        Term::Bin(Binary::Mod, Box::new(la), Box::new(lb)),
    ))
}

fn lower_coalesce(
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let (la, lb) = lower_pair(a, b, ctx_base, env, budget)?;
    if !la.ty.nullable {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(a.span),
            "left operand of '??' must be optional",
        )));
    }
    if la.ty.base != lb.ty.base {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            format!(
                "'??' operands must have matching base types, found {:?} and {:?}",
                la.ty.base, lb.ty.base
            ),
        )));
    }
    Ok(make_expr(
        lb.ty,
        Term::Bin(Binary::Default, Box::new(la), Box::new(lb)),
    ))
}

fn lower_add(
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let (la, lb) = match ctx_base {
        Some(
            out @ (Base::Int
            | Base::Decimal
            | Base::Float
            | Base::Date
            | Base::Timestamp
            | Base::Duration),
        ) => {
            let b_hint = match out {
                Base::Date => Base::Int,
                Base::Timestamp => Base::Duration,
                x => x,
            };
            (
                lower_res(a, Some(out), env, budget)?,
                lower_res(b, Some(b_hint), env, budget)?,
            )
        }
        _ => match lower_res(a, None, env, budget) {
            Ok(la) => {
                let b_hint = match la.ty.base {
                    Base::Date => Some(Base::Int),
                    Base::Timestamp => Some(Base::Duration),
                    x => Some(x),
                };
                let lb = lower_res(b, b_hint, env, budget)?;
                (la, lb)
            }
            Err(LowerErr::AmbiguousNone(_)) => {
                let lb = lower_res(b, None, env, budget)?;
                let la = lower_res(a, Some(lb.ty.base), env, budget)?;
                (la, lb)
            }
            Err(err) => return Err(err),
        },
    };
    let out_base = match (la.ty.base, lb.ty.base) {
        (Base::Int, Base::Int) => Base::Int,
        (Base::Decimal, Base::Decimal) => Base::Decimal,
        (Base::Float, Base::Float) => Base::Float,
        (Base::Date, Base::Int) => Base::Date,
        (Base::Timestamp, Base::Duration) => Base::Timestamp,
        (Base::Duration, Base::Duration) => Base::Duration,
        (x, y) => {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(span),
                format!("unsupported '+' operands {x:?} and {y:?}"),
            )));
        }
    };
    Ok(make_expr(
        ScalarTy {
            base: out_base,
            nullable: la.ty.nullable || lb.ty.nullable,
        },
        Term::Bin(Binary::Add, Box::new(la), Box::new(lb)),
    ))
}

fn lower_sub(
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let (la, lb) = match ctx_base {
        Some(out @ (Base::Decimal | Base::Float)) => (
            lower_res(a, Some(out), env, budget)?,
            lower_res(b, Some(out), env, budget)?,
        ),
        Some(Base::Date) => (
            lower_res(a, Some(Base::Date), env, budget)?,
            lower_res(b, Some(Base::Int), env, budget)?,
        ),
        Some(Base::Timestamp) => (
            lower_res(a, Some(Base::Timestamp), env, budget)?,
            lower_res(b, Some(Base::Duration), env, budget)?,
        ),
        _ => match lower_res(a, None, env, budget) {
            Ok(la) => {
                let b_hint = match (la.ty.base, ctx_base) {
                    (Base::Date, Some(Base::Int)) => Some(Base::Date),
                    (Base::Date, _) => None,
                    (Base::Timestamp, Some(Base::Duration)) => Some(Base::Timestamp),
                    (Base::Timestamp, _) => None,
                    (x, _) => Some(x),
                };
                let lb = lower_res(b, b_hint, env, budget)?;
                (la, lb)
            }
            Err(LowerErr::AmbiguousNone(_)) => {
                let lb = lower_res(b, None, env, budget)?;
                let la = lower_res(a, Some(lb.ty.base), env, budget)?;
                (la, lb)
            }
            Err(err) => return Err(err),
        },
    };
    let out_base = match (la.ty.base, lb.ty.base) {
        (Base::Int, Base::Int) | (Base::Date, Base::Date) => Base::Int,
        (Base::Decimal, Base::Decimal) => Base::Decimal,
        (Base::Float, Base::Float) => Base::Float,
        (Base::Date, Base::Int) => Base::Date,
        (Base::Timestamp, Base::Duration) => Base::Timestamp,
        (Base::Timestamp, Base::Timestamp) | (Base::Duration, Base::Duration) => Base::Duration,
        (x, y) => {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(span),
                format!("unsupported '-' operands {x:?} and {y:?}"),
            )));
        }
    };
    Ok(make_expr(
        ScalarTy {
            base: out_base,
            nullable: la.ty.nullable || lb.ty.nullable,
        },
        Term::Bin(Binary::Sub, Box::new(la), Box::new(lb)),
    ))
}
