#![forbid(unsafe_code)]
use super::budget::{LowerBudget, LoweredArg};
use super::{
    ExprLowerCtx, LowerEnv, LowerErr, VarScope, default_payload, lift_opt, lower_res, make_expr,
};
use crate::frontend::{
    Diagnostic, Span,
    ast::{Expr, ExprKind, MethodKind, RawNum},
    literal::{parse_pos_usize, parse_usize},
};
use crate::ir::{Base, Binary, Expr as IrExpr, Payload, ScalarTy, Term, Ternary, Unary, Value};
use std::collections::BTreeMap;

pub(super) fn lower_let(
    mut expr: &Expr,
    ctx_base: Option<Base>,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let mut frame: BTreeMap<String, LoweredArg> = BTreeMap::new();
    let mut first = true;
    while let ExprKind::Let(ident, val, body) = &expr.kind {
        if !first {
            budget.charge(env.ctx.ir_budget, 1, expr.span)?;
        }
        first = false;
        let step_scope = VarScope::Frame {
            parent: env.scope,
            bindings: &frame,
        };
        let step_env = LowerEnv {
            ctx: env.ctx,
            scope: &step_scope,
        };
        let lowered_val = lower_res(val, None, step_env, budget)?;
        let arg = LoweredArg::new(lowered_val, val.span)?;
        frame.insert(ident.name.clone(), arg);
        expr = body;
    }
    let body_scope = VarScope::Frame {
        parent: env.scope,
        bindings: &frame,
    };
    let body_env = LowerEnv {
        ctx: env.ctx,
        scope: &body_scope,
    };
    lower_res(expr, ctx_base, body_env, budget)
}

pub(super) fn lower_bucket(
    inner: &Expr,
    w: &RawNum,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let width = parse_pos_usize(&w.raw, Some(w.span))?;
    let x = lower_res(inner, Some(Base::Int), env, budget)?;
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
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Date), env, budget)?;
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
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Text), env, budget)?;
    if x.ty.base != Base::Text {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "validate_token requires Text input",
        )));
    }
    Ok(make_expr(x.ty, Term::Un(Unary::ValidateToken, Box::new(x))))
}

pub(super) fn lower_validate_pattern(
    inner: &Expr,
    pat: &str,
    span: Span,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Text), env, budget)?;
    if x.ty.base != Base::Text {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "validate_pattern requires Text input",
        )));
    }
    if !crate::ir::pattern::valid_pattern(pat) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(span),
            "invalid or over-budget regular pattern in validate_pattern",
        )));
    }
    Ok(make_expr(
        x.ty,
        Term::Un(Unary::ValidatePattern(pat.to_owned()), Box::new(x)),
    ))
}

pub(super) fn lower_to_decimal(
    inner: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Int), env, budget)?;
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

pub(super) fn lower_to_int(
    inner: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, None, env, budget)?;
    if !matches!(x.ty.base, Base::Decimal | Base::Float) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "to_int requires Decimal or Float input",
        )));
    }
    Ok(make_expr(
        ScalarTy {
            base: Base::Int,
            nullable: x.ty.nullable,
        },
        Term::Un(Unary::ToInt, Box::new(x)),
    ))
}

pub(super) fn lower_to_float(
    inner: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, None, env, budget)?;
    if !matches!(x.ty.base, Base::Int | Base::Decimal) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "to_float requires Int or Decimal input",
        )));
    }
    Ok(make_expr(
        ScalarTy {
            base: Base::Float,
            nullable: x.ty.nullable,
        },
        Term::Un(Unary::ToFloat, Box::new(x)),
    ))
}

pub(super) fn lower_try_parse(
    target: Base,
    inner: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let x = lower_res(inner, Some(Base::Text), env, budget)?;
    if x.ty.base != Base::Text {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(inner.span),
            "try_parse_* requires Text input",
        )));
    }
    let op = match target {
        Base::Int => Unary::TryParseInt,
        Base::Decimal => Unary::TryParseDecimal,
        Base::Float => Unary::TryParseFloat,
        Base::Bool => Unary::TryParseBool,
        Base::Date => Unary::TryParseDate,
        _ => Unary::TryParseTimestamp,
    };
    Ok(make_expr(
        ScalarTy::optional(target),
        Term::Un(op, Box::new(x)),
    ))
}

pub(super) fn lower_call(
    name: &str,
    args: &[Expr],
    span: Span,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let ctx = env.ctx;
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
        let mut val = lower_res(arg, Some(param.ty.base), env, budget)?;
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
    let sub_scope = VarScope::Root(&arg_map);
    let sub_env = LowerEnv {
        ctx: &sub_ctx,
        scope: &sub_scope,
    };
    let mut body = lower_res(&f.body, Some(f.ret.base), sub_env, budget)?;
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
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    match method {
        MethodKind::Trim
        | MethodKind::Lower
        | MethodKind::Upper
        | MethodKind::Len
        | MethodKind::Empty => {
            let r = lower_res(recv, Some(Base::Text), env, budget)?;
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
                MethodKind::Upper => (Unary::Upper, Base::Text),
                MethodKind::Len => (Unary::Len, Base::Int),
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
        MethodKind::Year | MethodKind::Month | MethodKind::Day | MethodKind::Dow => {
            let r = lower_res(recv, None, env, budget)?;
            if !matches!(r.ty.base, Base::Date | Base::Timestamp) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    "temporal part requires Date or Timestamp receiver",
                )));
            }
            let op = match method {
                MethodKind::Year => Unary::Year,
                MethodKind::Month => Unary::Month,
                MethodKind::Day => Unary::Day,
                _ => Unary::Dow,
            };
            Ok(make_expr(
                ScalarTy {
                    base: Base::Int,
                    nullable: r.ty.nullable,
                },
                Term::Un(op, Box::new(r)),
            ))
        }
        MethodKind::Hour | MethodKind::DatePart => {
            let r = lower_res(recv, Some(Base::Timestamp), env, budget)?;
            if r.ty.base != Base::Timestamp {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    "method requires Timestamp receiver",
                )));
            }
            let (op, out_base) = match method {
                MethodKind::Hour => (Unary::Hour, Base::Int),
                _ => (Unary::ToDate, Base::Date),
            };
            Ok(make_expr(
                ScalarTy {
                    base: out_base,
                    nullable: r.ty.nullable,
                },
                Term::Un(op, Box::new(r)),
            ))
        }
        MethodKind::Abs => {
            let r = lower_res(recv, None, env, budget)?;
            if !matches!(r.ty.base, Base::Int | Base::Decimal | Base::Float) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".abs requires Int, Decimal, or Float receiver",
                )));
            }
            Ok(make_expr(r.ty, Term::Un(Unary::Abs, Box::new(r))))
        }
        MethodKind::Floor | MethodKind::Ceil => {
            let r = lower_res(recv, None, env, budget)?;
            if !matches!(r.ty.base, Base::Decimal | Base::Float) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".floor/.ceil requires Decimal or Float receiver",
                )));
            }
            let op = if matches!(method, MethodKind::Floor) {
                Unary::Floor
            } else {
                Unary::Ceil
            };
            Ok(make_expr(r.ty, Term::Un(op, Box::new(r))))
        }
        MethodKind::Contains(arg) | MethodKind::StartsWith(arg) | MethodKind::EndsWith(arg) => {
            let r = lower_res(recv, Some(Base::Text), env, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    "string predicate requires Text receiver",
                )));
            }
            let sub = lower_res(arg, Some(Base::Text), env, budget)?;
            if sub.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(arg.span),
                    "string predicate requires Text argument",
                )));
            }
            let op = match method {
                MethodKind::Contains(_) => Binary::Contains,
                MethodKind::StartsWith(_) => Binary::StartsWith,
                _ => Binary::EndsWith,
            };
            Ok(make_expr(
                ScalarTy {
                    base: Base::Bool,
                    nullable: r.ty.nullable || sub.ty.nullable,
                },
                Term::Bin(op, Box::new(r), Box::new(sub)),
            ))
        }
        MethodKind::Replace(a, b) => {
            let r = lower_res(recv, Some(Base::Text), env, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".replace requires Text receiver",
                )));
            }
            let old = lower_res(a, Some(Base::Text), env, budget)?;
            if old.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(a.span),
                    ".replace requires Text pattern argument",
                )));
            }
            let rep = lower_res(b, Some(Base::Text), env, budget)?;
            if rep.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(b.span),
                    ".replace requires Text replacement argument",
                )));
            }
            Ok(make_expr(
                ScalarTy {
                    base: Base::Text,
                    nullable: r.ty.nullable || old.ty.nullable || rep.ty.nullable,
                },
                Term::Ter(Ternary::Replace, Box::new(r), Box::new(old), Box::new(rep)),
            ))
        }
        MethodKind::Slice(a, b) => {
            let r = lower_res(recv, Some(Base::Text), env, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".slice requires Text receiver",
                )));
            }
            let start = lower_res(a, Some(Base::Int), env, budget)?;
            if start.ty.base != Base::Int {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(a.span),
                    ".slice start must be Int",
                )));
            }
            let len = lower_res(b, Some(Base::Int), env, budget)?;
            if len.ty.base != Base::Int {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(b.span),
                    ".slice length must be Int",
                )));
            }
            Ok(make_expr(
                ScalarTy {
                    base: Base::Text,
                    nullable: r.ty.nullable || start.ty.nullable || len.ty.nullable,
                },
                Term::Ter(Ternary::Slice, Box::new(r), Box::new(start), Box::new(len)),
            ))
        }
        MethodKind::Split(a, b) => {
            let r = lower_res(recv, Some(Base::Text), env, budget)?;
            if r.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".split requires Text receiver",
                )));
            }
            let sep = lower_res(a, Some(Base::Text), env, budget)?;
            if sep.ty.base != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(a.span),
                    ".split separator must be Text",
                )));
            }
            let idx = lower_res(b, Some(Base::Int), env, budget)?;
            if idx.ty.base != Base::Int {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(b.span),
                    ".split index must be Int",
                )));
            }
            Ok(make_expr(
                ScalarTy::optional(Base::Text),
                Term::Ter(Ternary::Split, Box::new(r), Box::new(sep), Box::new(idx)),
            ))
        }
        MethodKind::RoundTo(n) => {
            let r = lower_res(recv, Some(Base::Decimal), env, budget)?;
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
