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

fn require_base(
    expr: &Expr,
    base: Base,
    msg: &str,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let lowered = lower_res(expr, Some(base), env, budget)?;
    if lowered.ty.base != base {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(expr.span),
            msg,
        )));
    }
    Ok(lowered)
}

fn lower_text_unary_method(
    recv: &Expr,
    method: &MethodKind,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Text,
        "method requires Text receiver",
        env,
        budget,
    )?;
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

fn lower_temporal_method(
    recv: &Expr,
    method: &MethodKind,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    if matches!(method, MethodKind::Hour | MethodKind::DatePart) {
        let r = require_base(
            recv,
            Base::Timestamp,
            "method requires Timestamp receiver",
            env,
            budget,
        )?;
        let (op, out_base) = match method {
            MethodKind::Hour => (Unary::Hour, Base::Int),
            _ => (Unary::ToDate, Base::Date),
        };
        return Ok(make_expr(
            ScalarTy {
                base: out_base,
                nullable: r.ty.nullable,
            },
            Term::Un(op, Box::new(r)),
        ));
    }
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

fn lower_abs_method(
    recv: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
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

fn lower_floor_ceil_method(
    recv: &Expr,
    op: Unary,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = lower_res(recv, None, env, budget)?;
    if !matches!(r.ty.base, Base::Decimal | Base::Float) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(recv.span),
            ".floor/.ceil requires Decimal or Float receiver",
        )));
    }
    Ok(make_expr(r.ty, Term::Un(op, Box::new(r))))
}

fn lower_round_to_method(
    recv: &Expr,
    n: &RawNum,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Decimal,
        ".round_to requires Decimal receiver",
        env,
        budget,
    )?;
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

fn lower_text_pred_method(
    recv: &Expr,
    arg: &Expr,
    op: Binary,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Text,
        "string predicate requires Text receiver",
        env,
        budget,
    )?;
    let sub = require_base(
        arg,
        Base::Text,
        "string predicate requires Text argument",
        env,
        budget,
    )?;
    Ok(make_expr(
        ScalarTy {
            base: Base::Bool,
            nullable: r.ty.nullable || sub.ty.nullable,
        },
        Term::Bin(op, Box::new(r), Box::new(sub)),
    ))
}

fn lower_replace_method(
    recv: &Expr,
    a: &Expr,
    b: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Text,
        ".replace requires Text receiver",
        env,
        budget,
    )?;
    let old = require_base(
        a,
        Base::Text,
        ".replace requires Text pattern argument",
        env,
        budget,
    )?;
    let rep = require_base(
        b,
        Base::Text,
        ".replace requires Text replacement argument",
        env,
        budget,
    )?;
    Ok(make_expr(
        ScalarTy {
            base: Base::Text,
            nullable: r.ty.nullable || old.ty.nullable || rep.ty.nullable,
        },
        Term::Ter(Ternary::Replace, Box::new(r), Box::new(old), Box::new(rep)),
    ))
}

fn lower_slice_method(
    recv: &Expr,
    a: &Expr,
    b: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Text,
        ".slice requires Text receiver",
        env,
        budget,
    )?;
    let start = require_base(a, Base::Int, ".slice start must be Int", env, budget)?;
    let len = require_base(b, Base::Int, ".slice length must be Int", env, budget)?;
    Ok(make_expr(
        ScalarTy {
            base: Base::Text,
            nullable: r.ty.nullable || start.ty.nullable || len.ty.nullable,
        },
        Term::Ter(Ternary::Slice, Box::new(r), Box::new(start), Box::new(len)),
    ))
}

fn lower_split_method(
    recv: &Expr,
    a: &Expr,
    b: &Expr,
    env: LowerEnv<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    let r = require_base(
        recv,
        Base::Text,
        ".split requires Text receiver",
        env,
        budget,
    )?;
    let sep = require_base(a, Base::Text, ".split separator must be Text", env, budget)?;
    let idx = require_base(b, Base::Int, ".split index must be Int", env, budget)?;
    Ok(make_expr(
        ScalarTy::optional(Base::Text),
        Term::Ter(Ternary::Split, Box::new(r), Box::new(sep), Box::new(idx)),
    ))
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
        | MethodKind::Empty => lower_text_unary_method(recv, method, env, budget),
        MethodKind::Year
        | MethodKind::Month
        | MethodKind::Day
        | MethodKind::Dow
        | MethodKind::Hour
        | MethodKind::DatePart => lower_temporal_method(recv, method, env, budget),
        MethodKind::Abs => lower_abs_method(recv, env, budget),
        MethodKind::Floor => lower_floor_ceil_method(recv, Unary::Floor, env, budget),
        MethodKind::Ceil => lower_floor_ceil_method(recv, Unary::Ceil, env, budget),
        MethodKind::RoundTo(n) => lower_round_to_method(recv, n, env, budget),
        MethodKind::Contains(arg) => {
            lower_text_pred_method(recv, arg, Binary::Contains, env, budget)
        }
        MethodKind::StartsWith(arg) => {
            lower_text_pred_method(recv, arg, Binary::StartsWith, env, budget)
        }
        MethodKind::EndsWith(arg) => {
            lower_text_pred_method(recv, arg, Binary::EndsWith, env, budget)
        }
        MethodKind::Replace(a, b) => lower_replace_method(recv, a, b, env, budget),
        MethodKind::Slice(a, b) => lower_slice_method(recv, a, b, env, budget),
        MethodKind::Split(a, b) => lower_split_method(recv, a, b, env, budget),
    }
}
