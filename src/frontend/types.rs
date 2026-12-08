#![forbid(unsafe_code)]
use super::{
    Diagnostic, Span,
    ast::*,
    literal::{
        parse_decimal_lit, parse_float_lit, parse_int_lit, parse_pos_usize, parse_typed_lit,
        parse_usize,
    },
};
use crate::ir::{
    Base, Binary, ColGrain, Expr as IrExpr, Field, Label, Payload, Risk, ScalarTy, Term, Trust,
    Unary, Value, expr::annotate,
};
use std::collections::BTreeMap;

mod budget;
pub use budget::{IrBudget, LoweredArg};
use budget::{LowerBudget, MAX_EXPR_DEPTH, expanded_metrics, term_literal_bytes};
#[cfg(test)]
use budget::{MAX_EXPR_BYTES, MAX_EXPR_NODES, MAX_PROGRAM_IR_BYTES, MAX_PROGRAM_IR_NODES};

pub struct ExprLowerCtx<'a> {
    pub fields: &'a [Field],
    pub vars: &'a BTreeMap<String, LoweredArg>,
    pub fns: &'a BTreeMap<String, &'a FnDecl>,
    pub ir_budget: &'a IrBudget,
}

fn bottom_label() -> Label {
    Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    }
}

pub fn make_expr(ty: ScalarTy, term: Term) -> IrExpr {
    IrExpr {
        ty,
        label: bottom_label(),
        failure: bottom_label(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: Vec::new(),
        },
        term,
    }
}

pub fn lift_opt(e: IrExpr) -> IrExpr {
    if e.ty.nullable {
        return e;
    }
    let opt_ty = ScalarTy {
        base: e.ty.base,
        nullable: true,
    };
    if let Term::Lit(Value(_, payload)) = &e.term {
        return make_expr(opt_ty, Term::Lit(Value(opt_ty, payload.clone())));
    }
    let cond = make_expr(
        ScalarTy::required(Base::Bool),
        Term::Lit(Value(ScalarTy::required(Base::Bool), Payload::Bool(true))),
    );
    let none_expr = make_expr(opt_ty, Term::Lit(Value(opt_ty, Payload::None)));
    make_expr(
        opt_ty,
        Term::If(Box::new(cond), Box::new(e), Box::new(none_expr)),
    )
}

pub fn check_all_fns(
    fns: &BTreeMap<String, &FnDecl>,
    ir_budget: &IrBudget,
) -> Result<(), Diagnostic> {
    let empty_fields: Vec<Field> = Vec::new();
    for f in fns.values() {
        let mut vars = BTreeMap::new();
        for p in &f.params {
            let dummy = make_expr(
                p.ty,
                Term::Lit(Value(
                    p.ty,
                    if p.ty.nullable {
                        Payload::None
                    } else {
                        default_payload(p.ty.base)
                    },
                )),
            );
            ir_budget.charge(1, p.name.span)?;
            vars.insert(p.name.name.clone(), LoweredArg::new(dummy, p.name.span)?);
        }
        let ctx = ExprLowerCtx {
            fields: &empty_fields,
            vars: &vars,
            fns,
            ir_budget,
        };
        let mut budget = LowerBudget {
            depth: 0,
            nodes: 0,
            bytes: 0,
            modular_fn_check: true,
        };
        let mut body =
            lower_res(&f.body, Some(f.ret.base), &ctx, &mut budget).map_err(Diagnostic::from)?;
        if body.ty.base != f.ret.base {
            return Err(Diagnostic::new(
                "E0102",
                Some(f.body.span),
                format!("expected {:?}, found {:?}", f.ret.base, body.ty.base),
            ));
        }
        if body.ty.nullable && !f.ret.nullable {
            return Err(Diagnostic::new(
                "E0102",
                Some(f.body.span),
                format!(
                    "optional {:?}? cannot be used where required {:?} is expected",
                    f.ret.base, f.ret.base
                ),
            ));
        }
        annotate(&mut body, ctx.fields).map_err(|_| {
            Diagnostic::new("E0102", Some(f.body.span), "expression annotation mismatch")
        })?;
    }
    Ok(())
}

fn default_payload(b: Base) -> Payload {
    match b {
        Base::Int => Payload::Int(0),
        Base::Decimal => Payload::Decimal(0),
        Base::Float => Payload::Float(0),
        Base::Bool => Payload::Bool(false),
        Base::Text => Payload::Text(String::new()),
        Base::Bytes => Payload::Bytes(Vec::new()),
        Base::Date => Payload::Date(0),
        Base::Timestamp => Payload::Timestamp(0),
        Base::Duration => Payload::Duration(0),
    }
}

pub fn check_expr_ty(
    expr: &Expr,
    expected: ScalarTy,
    ctx: &ExprLowerCtx<'_>,
) -> Result<IrExpr, Diagnostic> {
    let mut ir = lower_expr_inner(expr, Some(expected.base), ctx)?;
    if ir.ty.base != expected.base {
        return Err(Diagnostic::new(
            "E0102",
            Some(expr.span),
            format!("expected {:?}, found {:?}", expected.base, ir.ty.base),
        ));
    }
    if ir.ty.nullable && !expected.nullable {
        return Err(Diagnostic::new(
            "E0102",
            Some(expr.span),
            format!(
                "optional {:?}? cannot be used where required {:?} is expected",
                expected.base, expected.base
            ),
        ));
    }
    annotate(&mut ir, ctx.fields)
        .map_err(|_| Diagnostic::new("E0102", Some(expr.span), "expression annotation mismatch"))?;
    Ok(ir)
}

pub fn lower_expr(
    expr: &Expr,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
) -> Result<IrExpr, Diagnostic> {
    let mut ir = lower_expr_inner(expr, ctx_base, ctx)?;
    annotate(&mut ir, ctx.fields)
        .map_err(|_| Diagnostic::new("E0102", Some(expr.span), "expression annotation mismatch"))?;
    Ok(ir)
}

#[derive(Clone, Debug)]
enum LowerErr {
    AmbiguousNone(Span),
    Diag(Diagnostic),
}

impl From<LowerErr> for Diagnostic {
    fn from(e: LowerErr) -> Self {
        match e {
            LowerErr::AmbiguousNone(sp) => Diagnostic::new(
                "E0102",
                Some(sp),
                "cannot infer type of 'none' from context",
            ),
            LowerErr::Diag(d) => d,
        }
    }
}

impl From<Diagnostic> for LowerErr {
    fn from(d: Diagnostic) -> Self {
        Self::Diag(d)
    }
}

fn lower_expr_inner(
    expr: &Expr,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
) -> Result<IrExpr, Diagnostic> {
    let mut budget = LowerBudget {
        depth: 0,
        nodes: 0,
        bytes: 0,
        modular_fn_check: false,
    };
    let lowered = lower_res(expr, ctx_base, ctx, &mut budget).map_err(Diagnostic::from)?;
    expanded_metrics(&lowered, expr.span)?;
    Ok(lowered)
}

fn lower_res(
    expr: &Expr,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    if budget.depth >= MAX_EXPR_DEPTH {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(expr.span),
            "expression exceeds maximum static depth",
        )));
    }
    budget.charge(ctx.ir_budget, 1, expr.span)?;
    budget.depth += 1;
    let res = lower_res_step(expr, ctx_base, ctx, budget);
    budget.depth -= 1;
    res
}

fn lower_res_step(
    expr: &Expr,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    match &expr.kind {
        ExprKind::Paren(inner) => lower_res(inner, ctx_base, ctx, budget),
        ExprKind::Lit(lit) => {
            let ir = lower_lit(lit, false, expr.span, ctx_base)?;
            budget.charge_bytes(ctx.ir_budget, term_literal_bytes(&ir.term), expr.span)?;
            Ok(ir)
        }
        ExprKind::Var(name) => {
            let arg = ctx.vars.get(name).ok_or_else(|| {
                Diagnostic::new(
                    "E0101",
                    Some(expr.span),
                    format!("unbound variable '{name}'"),
                )
            })?;
            budget.charge(ctx.ir_budget, arg.nodes - 1, expr.span)?;
            budget.charge_bytes(ctx.ir_budget, arg.bytes, expr.span)?;
            Ok(arg.expr.clone())
        }
        ExprKind::Field(name) => {
            let f = ctx.fields.iter().find(|f| f.name == *name).ok_or_else(|| {
                LowerErr::Diag(Diagnostic::new(
                    "E0101",
                    Some(expr.span),
                    format!("unknown column '.{name}'"),
                ))
            })?;
            budget.charge_bytes(ctx.ir_budget, name.len(), expr.span)?;
            Ok(IrExpr {
                ty: f.ty,
                label: f.label.clone(),
                failure: bottom_label(),
                grain: f.grain.clone(),
                term: Term::Field(name.clone()),
            })
        }
        ExprKind::Call(name, args) => lower_call(name, args, expr.span, ctx, budget),
        ExprKind::If(c, a, b) => {
            let cond = lower_res(c, Some(Base::Bool), ctx, budget)?;
            if cond.ty != (ScalarTy::required(Base::Bool)) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(c.span),
                    "if condition must be required Bool",
                )));
            }
            let (then_e, else_e) = lower_pair(a, b, ctx_base, ctx, budget)?;
            if then_e.ty.base != else_e.ty.base {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(expr.span),
                    format!(
                        "incompatible if branch types {:?} and {:?}",
                        then_e.ty.base, else_e.ty.base
                    ),
                )));
            }
            let ty = ScalarTy {
                base: then_e.ty.base,
                nullable: then_e.ty.nullable || else_e.ty.nullable,
            };
            Ok(make_expr(
                ty,
                Term::If(Box::new(cond), Box::new(then_e), Box::new(else_e)),
            ))
        }
        ExprKind::Interpolate(prefix, parts) => {
            let text_bytes = parts.iter().fold(prefix.len(), |acc, (_, suffix)| {
                acc.saturating_add(suffix.len())
            });
            budget.charge_bytes(ctx.ir_budget, text_bytes, expr.span)?;
            let mut ir_parts = Vec::with_capacity(parts.len());
            for (e, suffix) in parts {
                let lowered = lower_res(e, None, ctx, budget)?;
                ir_parts.push((lowered, suffix.clone()));
            }
            Ok(make_expr(
                ScalarTy::required(Base::Text),
                Term::Interpolate(prefix.clone(), ir_parts),
            ))
        }
        ExprKind::Bucket(inner, w) => {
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
        ExprKind::Coarsen(inner) => {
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
        ExprKind::ValidateToken(inner) => {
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
        ExprKind::ToDecimal(inner) => {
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
        ExprKind::Method(recv, method) => lower_method(recv, method, ctx, budget),
        ExprKind::Un(UnOp::Neg, inner) => {
            let hint =
                ctx_base.filter(|base| matches!(base, Base::Int | Base::Decimal | Base::Float));
            if let ExprKind::Lit(lit @ (Lit::Int(_) | Lit::Decimal(_) | Lit::Float(_))) =
                &inner.kind
            {
                return lower_lit(lit, true, expr.span, hint);
            }
            let x = lower_res(inner, hint, ctx, budget)?;
            if !matches!(x.ty.base, Base::Int | Base::Decimal | Base::Float) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "unary '-' requires Int, Decimal, or Float",
                )));
            }
            Ok(make_expr(x.ty, Term::Un(Unary::Neg, Box::new(x))))
        }
        ExprKind::Un(UnOp::Not, inner) => {
            let x = lower_res(inner, Some(Base::Bool), ctx, budget)?;
            if x.ty.base != Base::Bool {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "'not' requires Bool operand",
                )));
            }
            Ok(make_expr(x.ty, Term::Un(Unary::Not, Box::new(x))))
        }
        ExprKind::Bin(op, a, b) => lower_bin(*op, a, b, expr.span, ctx_base, ctx, budget),
    }
}

fn lower_call(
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

fn lower_method(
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

fn lower_lit(lit: &Lit, neg: bool, span: Span, ctx_base: Option<Base>) -> Result<IrExpr, LowerErr> {
    let val = match lit {
        Lit::Int(raw) => Value(
            ScalarTy::required(Base::Int),
            Payload::Int(parse_int_lit(raw, neg, Some(span))?),
        ),
        Lit::Decimal(raw) => Value(
            ScalarTy::required(Base::Decimal),
            Payload::Decimal(parse_decimal_lit(raw, neg, Some(span))?),
        ),
        Lit::Float(raw) => Value(
            ScalarTy::required(Base::Float),
            Payload::Float(parse_float_lit(raw, neg, Some(span))?),
        ),
        Lit::Str(s) => Value(ScalarTy::required(Base::Text), Payload::Text(s.clone())),
        Lit::Bool(b) => Value(ScalarTy::required(Base::Bool), Payload::Bool(*b)),
        Lit::None => {
            let Some(base) = ctx_base else {
                return Err(LowerErr::AmbiguousNone(span));
            };
            Value(
                ScalarTy {
                    base,
                    nullable: true,
                },
                Payload::None,
            )
        }
        Lit::Typed(base, s) => parse_typed_lit(*base, s, Some(span))?,
    };
    Ok(make_expr(val.0, Term::Lit(val)))
}

fn lower_pair(
    a: &Expr,
    b: &Expr,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<(IrExpr, IrExpr), LowerErr> {
    if let Some(base) = ctx_base {
        let la = lower_res(a, Some(base), ctx, budget)?;
        let lb = lower_res(b, Some(base), ctx, budget)?;
        return Ok((la, lb));
    }
    match lower_res(a, None, ctx, budget) {
        Ok(la) => {
            let lb = lower_res(b, Some(la.ty.base), ctx, budget)?;
            Ok((la, lb))
        }
        Err(LowerErr::AmbiguousNone(_)) => {
            let lb = lower_res(b, None, ctx, budget)?;
            let la = lower_res(a, Some(lb.ty.base), ctx, budget)?;
            Ok((la, lb))
        }
        Err(err) => Err(err),
    }
}

fn lower_bin(
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    ctx_base: Option<Base>,
    ctx: &ExprLowerCtx<'_>,
    budget: &mut LowerBudget,
) -> Result<IrExpr, LowerErr> {
    match op {
        BinOp::And | BinOp::Or => {
            let la = lower_res(a, Some(Base::Bool), ctx, budget)?;
            let lb = lower_res(b, Some(Base::Bool), ctx, budget)?;
            if la.ty != (ScalarTy::required(Base::Bool))
                || lb.ty != (ScalarTy::required(Base::Bool))
            {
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
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (la, lb) = lower_pair(a, b, None, ctx, budget)?;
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
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
            let hint =
                ctx_base.filter(|base| matches!(base, Base::Int | Base::Decimal | Base::Float));
            let (la, lb) = lower_pair(a, b, hint, ctx, budget)?;
            if !matches!(la.ty.base, Base::Int | Base::Decimal | Base::Float)
                || la.ty.base != lb.ty.base
            {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!(
                        "arithmetic requires matching numeric types, found {:?} and {:?}",
                        la.ty.base, lb.ty.base
                    ),
                )));
            }
            let ir_op = match op {
                BinOp::Add => Binary::Add,
                BinOp::Sub => Binary::Sub,
                BinOp::Mul => Binary::Mul,
                _ => Binary::Div,
            };
            Ok(make_expr(
                ScalarTy {
                    base: la.ty.base,
                    nullable: la.ty.nullable || lb.ty.nullable,
                },
                Term::Bin(ir_op, Box::new(la), Box::new(lb)),
            ))
        }
        BinOp::Coalesce => {
            let (la, lb) = lower_pair(a, b, ctx_base, ctx, budget)?;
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
    }
}

#[cfg(test)]
#[path = "types_budget_tests.rs"]
mod tests;
