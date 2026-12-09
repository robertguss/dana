#![forbid(unsafe_code)]
use super::budget::{LowerBudget, LoweredArg};
use super::{ExprLowerCtx, LowerErr, default_payload, lift_opt, lower_res, make_expr};
use crate::frontend::{
    Diagnostic, Span,
    ast::{Expr, MethodKind, RawNum},
    literal::{parse_pos_usize, parse_usize},
};
use crate::ir::{Base, Binary, Expr as IrExpr, Payload, ScalarTy, Term, Unary, Value};
use std::collections::BTreeMap;

pub(super) fn lower_bucket(
    inner: &Expr,
    w: &RawNum,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let width = parse_pos_usize(&w.raw, Some(w.span))?;
    let x = lower_res(inner, Some(Base::Int), ctx, budget)?;
    if x.ty.base != Base::Int {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "bucket requires Int input",
        )));
    }
    Ok(make_expr(x.ty, Term::Bucket(Box::new(x), width)))
}

pub(super) fn lower_coarsen(
    inner: &Expr,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Date), ctx, budget)?;
    if x.ty.base != Base::Date {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "coarsen requires Date input",
        )));
    }
    Ok(make_expr(x.ty, Term::Un(Unary::Coarsen, Box::new(x))))
}

pub(super) fn lower_validate_token(
    inner: &Expr,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Text), ctx, budget)?;
    if x.ty.base != Base::Text {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "validate_token requires Text input",
        )));
    }
    Ok(make_expr(x.ty, Term::Un(Unary::ValidateToken, Box::new(x))))
}

pub(super) fn lower_to_decimal(
    inner: &Expr,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Int), ctx, budget)?;
    if x.ty.base != Base::Int {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "to_decimal requires Int input",
        )));
    }
    Ok(make_expr(
        ScalarTy {
            base: Base::Decimal,
            nullable: x.ty.nullable,
        },
        Term::Un(Unary::ToDecimal, Box::new(x)),
    ))
}

pub(super) fn lower_call(
    name: &str,
    args: &[Expr],
    span: Span,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let f = ctx.fns.get(name).copied().ok_or_else(|| {
        LowerErr::Diag(Diagnostic::new(
            "E0101",
            Some(span),
            format!("unknown helper '{name}'"),
        ))
    })?;
    if f.params.len() != args.len() {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0101",
            Some(span),
            format!(
                "helper '{name}' expects {} arguments, got {}",
                f.params.len(),
                args.len()
            ),
        )));
    }
    let mut arg_map = BTreeMap::new();
    for (param, arg) in f.params.iter().zip(args) {
        let mut val = lower_res(arg, Some(param.ty.base), ctx, budget)?;
        if val.ty.base != param.ty.base {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(arg.span),
                format!(
                    "argument '{}' expected {:?}, found {:?}",
                    param.name.name, param.ty.base, val.ty.base
                ),
            )));
        }
        if val.ty.nullable && !param.ty.nullable {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(arg.span),
                format!(
                    "optional argument passed to required parameter '{}'",
                    param.name.name
                ),
            )));
        }
        if param.ty.nullable && !val.ty.nullable {
            budget.charge(ctx.ir_budget, 3, arg.span)?;
            val = lift_opt(val);
        }
        arg_map.insert(param.name.name.clone(), LoweredArg::new(val, arg.span)?);
    }
    if budget.modular_fn_check {
        let payload = if f.ret.nullable {
            Payload::None
        } else {
            default_payload(f.ret.base)
        };
        return Ok(make_expr(f.ret, Term::Lit(Value(f.ret, payload))));
    }
    let sub_ctx = ExprLowerCtx {
        fields: ctx.fields,
        vars: &arg_map,
        fns: ctx.fns,
        ir_budget: ctx.ir_budget,
    };
    let mut body = lower_res(&f.body, Some(f.ret.base), &sub_ctx, budget)?;
    if body.ty.base != f.ret.base || (body.ty.nullable && !f.ret.nullable) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(f.body.span),
            format!("helper '{}' return type mismatch", f.name.name),
        )));
    }
    if f.ret.nullable && !body.ty.nullable {
        budget.charge(ctx.ir_budget, 3, span)?;
        body = lift_opt(body);
    }
    Ok(body)
}

pub(super) fn lower_method(
    recv: &Expr,
    method: &MethodKind,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    match method {
        MethodKind::Trim | MethodKind::Lower | MethodKind::Empty => {
            let r = lower_res(recv, Some(Base::Text), ctx, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    "method requires Text receiver",
                )));
            }
            let (op, out_base) = match method {
                MethodKind::Trim => (Unary::Trim, Base::Text),
                MethodKind::Lower => (Unary::Lower, Base::Text),
                _ => (Unary::Empty, Base::Bool),
            };
            Ok(make_expr(
                ScalarTy {
                    base: out_base,
                    nullable: r.ty.nullable,
                },
                Term::Un(op, Box::new(r)),
            ))
        }
        MethodKind::Contains(arg) => {
            let r = lower_res(recv, Some(Base::Text), ctx, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".contains requires Text receiver",
                )));
            }
            let sub = lower_res(arg, Some(Base::Text), ctx, budget)?;
            if sub.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(arg.span),
                    ".contains requires Text argument",
                )));
            }
            Ok(make_expr(
                ScalarTy {
                    base: Base::Bool,
                    nullable: r.ty.nullable || sub.ty.nullable,
                },
                Term::Bin(Binary::Contains, Box::new(r), Box::new(sub)),
            ))
        }
        MethodKind::RoundTo(n) => {
            let r = lower_res(recv, Some(Base::Decimal), ctx, budget)?;
            if r.ty.base != Base::Decimal {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".round_to requires Decimal receiver",
                )));
            }
            let scale = parse_usize(&n.raw, Some(n.span))?;
            if scale > 18 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(n.span),
                    ".round_to scale must be between 0 and 18",
                )));
            }
            Ok(make_expr(r.ty, Term::Round(Box::new(r), scale)))
        }
    }
}
