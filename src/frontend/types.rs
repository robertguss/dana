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
use std::{cell::Cell, collections::BTreeMap};

const MAX_EXPR_DEPTH: usize = 40;
const MAX_EXPR_NODES: usize = 16_384;
const MAX_PROGRAM_IR_NODES: usize = 262_144;

#[derive(Default)]
pub struct IrBudget(Cell<usize>);

impl IrBudget {
    pub(crate) fn charge(&self, cost: usize, span: Span) -> Result<(), Diagnostic> {
        let nodes = self
            .0
            .get()
            .checked_add(cost)
            .filter(|&n| n <= MAX_PROGRAM_IR_NODES)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "program exceeds maximum IR node budget",
                )
            })?;
        self.0.set(nodes);
        Ok(())
    }
}

pub struct LoweredArg {
    expr: IrExpr,
    nodes: usize,
}

impl LoweredArg {
    fn new(expr: IrExpr, span: Span) -> Result<Self, Diagnostic> {
        let nodes = expanded_size(&expr, span)?;
        Ok(Self { expr, nodes })
    }
}

pub struct ExprLowerCtx<'a> {
    pub fields: &'a [Field],
    pub vars: &'a BTreeMap<String, LoweredArg>,
    pub fns: &'a BTreeMap<String, &'a FnDecl>,
    pub ir_budget: &'a IrBudget,
}

struct LowerBudget {
    depth: usize,
    nodes: usize,
    modular_fn_check: bool,
}

impl LowerBudget {
    fn charge(&mut self, program: &IrBudget, cost: usize, span: Span) -> Result<(), Diagnostic> {
        let nodes = self
            .nodes
            .checked_add(cost)
            .filter(|&n| n <= MAX_EXPR_NODES)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "inlined expression exceeds maximum static complexity budget",
                )
            })?;
        program.charge(cost, span)?;
        self.nodes = nodes;
        Ok(())
    }
}

fn expanded_size(expr: &IrExpr, span: Span) -> Result<usize, Diagnostic> {
    let mut nodes = 0;
    let mut pending = vec![(expr, 1)];
    while let Some((node, depth)) = pending.pop() {
        if depth > MAX_EXPR_DEPTH {
            return Err(Diagnostic::new(
                "E0102",
                Some(span),
                "expanded expression exceeds maximum static depth",
            ));
        }
        nodes += 1;
        let next = depth + 1;
        match &node.4 {
            Term::Lit(_) | Term::Field(_) => (),
            Term::If(c, a, b) => pending.extend([(c.as_ref(), next), (a, next), (b, next)]),
            Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => pending.push((a, next)),
            Term::Bin(_, a, b) => pending.extend([(a.as_ref(), next), (b, next)]),
            Term::Interpolate(_, parts) => pending.extend(parts.iter().map(|p| (&p.0, next))),
        }
    }
    Ok(nodes)
}

fn bottom_label() -> Label {
    Label(Vec::new(), Trust::Trusted)
}

pub fn make_expr(ty: ScalarTy, term: Term) -> IrExpr {
    IrExpr(
        ty,
        bottom_label(),
        bottom_label(),
        ColGrain(Risk::Current, Vec::new()),
        term,
    )
}

pub fn lift_opt(e: IrExpr) -> IrExpr {
    if e.0.1 {
        return e;
    }
    let opt_ty = ScalarTy(e.0.0, true);
    if let Term::Lit(Value(_, payload)) = &e.4 {
        return make_expr(opt_ty, Term::Lit(Value(opt_ty, payload.clone())));
    }
    let cond = make_expr(
        ScalarTy(Base::Bool, false),
        Term::Lit(Value(ScalarTy(Base::Bool, false), Payload::Bool(true))),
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
                    if p.ty.1 {
                        Payload::None
                    } else {
                        default_payload(p.ty.0)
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
            modular_fn_check: true,
        };
        let mut body =
            lower_res(&f.body, Some(f.ret.0), &ctx, &mut budget).map_err(Diagnostic::from)?;
        if body.0.0 != f.ret.0 {
            return Err(Diagnostic::new(
                "E0102",
                Some(f.body.span),
                format!("expected {:?}, found {:?}", f.ret.0, body.0.0),
            ));
        }
        if body.0.1 && !f.ret.1 {
            return Err(Diagnostic::new(
                "E0102",
                Some(f.body.span),
                format!(
                    "optional {:?}? cannot be used where required {:?} is expected",
                    f.ret.0, f.ret.0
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
    let mut ir = lower_expr_inner(expr, Some(expected.0), ctx)?;
    if ir.0.0 != expected.0 {
        return Err(Diagnostic::new(
            "E0102",
            Some(expr.span),
            format!("expected {:?}, found {:?}", expected.0, ir.0.0),
        ));
    }
    if ir.0.1 && !expected.1 {
        return Err(Diagnostic::new(
            "E0102",
            Some(expr.span),
            format!(
                "optional {:?}? cannot be used where required {:?} is expected",
                expected.0, expected.0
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
        modular_fn_check: false,
    };
    let lowered = lower_res(expr, ctx_base, ctx, &mut budget).map_err(Diagnostic::from)?;
    expanded_size(&lowered, expr.span)?;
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
        ExprKind::Lit(lit) => lower_lit(lit, false, expr.span, ctx_base),
        ExprKind::Var(name) => {
            let arg = ctx.vars.get(name).ok_or_else(|| {
                Diagnostic::new(
                    "E0101",
                    Some(expr.span),
                    format!("unbound variable '{name}'"),
                )
            })?;
            budget.charge(ctx.ir_budget, arg.nodes - 1, expr.span)?;
            Ok(arg.expr.clone())
        }
        ExprKind::Field(name) => {
            let f = ctx.fields.iter().find(|f| f.0 == *name).ok_or_else(|| {
                LowerErr::Diag(Diagnostic::new(
                    "E0101",
                    Some(expr.span),
                    format!("unknown column '.{name}'"),
                ))
            })?;
            Ok(IrExpr(
                f.1,
                f.2.clone(),
                bottom_label(),
                f.3.clone(),
                Term::Field(name.clone()),
            ))
        }
        ExprKind::Call(name, args) => lower_call(name, args, expr.span, ctx, budget),
        ExprKind::If(c, a, b) => {
            let cond = lower_res(c, Some(Base::Bool), ctx, budget)?;
            if cond.0 != ScalarTy(Base::Bool, false) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(c.span),
                    "if condition must be required Bool",
                )));
            }
            let (then_e, else_e) = lower_pair(a, b, ctx_base, ctx, budget)?;
            if then_e.0.0 != else_e.0.0 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(expr.span),
                    format!(
                        "incompatible if branch types {:?} and {:?}",
                        then_e.0.0, else_e.0.0
                    ),
                )));
            }
            let ty = ScalarTy(then_e.0.0, then_e.0.1 || else_e.0.1);
            Ok(make_expr(
                ty,
                Term::If(Box::new(cond), Box::new(then_e), Box::new(else_e)),
            ))
        }
        ExprKind::Interpolate(prefix, parts) => {
            let mut ir_parts = Vec::with_capacity(parts.len());
            for (e, suffix) in parts {
                let lowered = lower_res(e, None, ctx, budget)?;
                ir_parts.push((lowered, suffix.clone()));
            }
            Ok(make_expr(
                ScalarTy(Base::Text, false),
                Term::Interpolate(prefix.clone(), ir_parts),
            ))
        }
        ExprKind::Bucket(inner, w) => {
            let width = parse_pos_usize(&w.raw, Some(w.span))?;
            let x = lower_res(inner, Some(Base::Int), ctx, budget)?;
            if x.0.0 != Base::Int {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "bucket requires Int input",
                )));
            }
            Ok(make_expr(x.0, Term::Bucket(Box::new(x), width)))
        }
        ExprKind::Coarsen(inner) => {
            let x = lower_res(inner, Some(Base::Date), ctx, budget)?;
            if x.0.0 != Base::Date {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "coarsen requires Date input",
                )));
            }
            Ok(make_expr(x.0, Term::Un(Unary::Coarsen, Box::new(x))))
        }
        ExprKind::ValidateToken(inner) => {
            let x = lower_res(inner, Some(Base::Text), ctx, budget)?;
            if x.0.0 != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "validate_token requires Text input",
                )));
            }
            Ok(make_expr(x.0, Term::Un(Unary::ValidateToken, Box::new(x))))
        }
        ExprKind::ToDecimal(inner) => {
            let x = lower_res(inner, Some(Base::Int), ctx, budget)?;
            if x.0.0 != Base::Int {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "to_decimal requires Int input",
                )));
            }
            Ok(make_expr(
                ScalarTy(Base::Decimal, x.0.1),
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
            if !matches!(x.0.0, Base::Int | Base::Decimal | Base::Float) {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "unary '-' requires Int, Decimal, or Float",
                )));
            }
            Ok(make_expr(x.0, Term::Un(Unary::Neg, Box::new(x))))
        }
        ExprKind::Un(UnOp::Not, inner) => {
            let x = lower_res(inner, Some(Base::Bool), ctx, budget)?;
            if x.0.0 != Base::Bool {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(inner.span),
                    "'not' requires Bool operand",
                )));
            }
            Ok(make_expr(x.0, Term::Un(Unary::Not, Box::new(x))))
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
        let mut val = lower_res(arg, Some(param.ty.0), ctx, budget)?;
        if val.0.0 != param.ty.0 {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(arg.span),
                format!(
                    "argument '{}' expected {:?}, found {:?}",
                    param.name.name, param.ty.0, val.0.0
                ),
            )));
        }
        if val.0.1 && !param.ty.1 {
            return Err(LowerErr::Diag(Diagnostic::new(
                "E0102",
                Some(arg.span),
                format!(
                    "optional argument passed to required parameter '{}'",
                    param.name.name
                ),
            )));
        }
        if param.ty.1 && !val.0.1 {
            budget.charge(ctx.ir_budget, 3, arg.span)?;
            val = lift_opt(val);
        }
        arg_map.insert(param.name.name.clone(), LoweredArg::new(val, arg.span)?);
    }
    if budget.modular_fn_check {
        let payload = if f.ret.1 {
            Payload::None
        } else {
            default_payload(f.ret.0)
        };
        return Ok(make_expr(f.ret, Term::Lit(Value(f.ret, payload))));
    }
    let sub_ctx = ExprLowerCtx {
        fields: ctx.fields,
        vars: &arg_map,
        fns: ctx.fns,
        ir_budget: ctx.ir_budget,
    };
    let mut body = lower_res(&f.body, Some(f.ret.0), &sub_ctx, budget)?;
    if body.0.0 != f.ret.0 || (body.0.1 && !f.ret.1) {
        return Err(LowerErr::Diag(Diagnostic::new(
            "E0102",
            Some(f.body.span),
            format!("helper '{}' return type mismatch", f.name.name),
        )));
    }
    if f.ret.1 && !body.0.1 {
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
            if r.0.0 != Base::Text {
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
                ScalarTy(out_base, r.0.1),
                Term::Un(op, Box::new(r)),
            ))
        }
        MethodKind::Contains(arg) => {
            let r = lower_res(recv, Some(Base::Text), ctx, budget)?;
            if r.0.0 != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(recv.span),
                    ".contains requires Text receiver",
                )));
            }
            let sub = lower_res(arg, Some(Base::Text), ctx, budget)?;
            if sub.0.0 != Base::Text {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(arg.span),
                    ".contains requires Text argument",
                )));
            }
            Ok(make_expr(
                ScalarTy(Base::Bool, r.0.1 || sub.0.1),
                Term::Bin(Binary::Contains, Box::new(r), Box::new(sub)),
            ))
        }
        MethodKind::RoundTo(n) => {
            let r = lower_res(recv, Some(Base::Decimal), ctx, budget)?;
            if r.0.0 != Base::Decimal {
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
            Ok(make_expr(r.0, Term::Round(Box::new(r), scale)))
        }
    }
}

fn lower_lit(lit: &Lit, neg: bool, span: Span, ctx_base: Option<Base>) -> Result<IrExpr, LowerErr> {
    let val = match lit {
        Lit::Int(raw) => Value(
            ScalarTy(Base::Int, false),
            Payload::Int(parse_int_lit(raw, neg, Some(span))?),
        ),
        Lit::Decimal(raw) => Value(
            ScalarTy(Base::Decimal, false),
            Payload::Decimal(parse_decimal_lit(raw, neg, Some(span))?),
        ),
        Lit::Float(raw) => Value(
            ScalarTy(Base::Float, false),
            Payload::Float(parse_float_lit(raw, neg, Some(span))?),
        ),
        Lit::Str(s) => Value(ScalarTy(Base::Text, false), Payload::Text(s.clone())),
        Lit::Bool(b) => Value(ScalarTy(Base::Bool, false), Payload::Bool(*b)),
        Lit::None => {
            let Some(base) = ctx_base else {
                return Err(LowerErr::AmbiguousNone(span));
            };
            Value(ScalarTy(base, true), Payload::None)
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
            let lb = lower_res(b, Some(la.0.0), ctx, budget)?;
            Ok((la, lb))
        }
        Err(LowerErr::AmbiguousNone(_)) => {
            let lb = lower_res(b, None, ctx, budget)?;
            let la = lower_res(a, Some(lb.0.0), ctx, budget)?;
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
            if la.0 != ScalarTy(Base::Bool, false) || lb.0 != ScalarTy(Base::Bool, false) {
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
                ScalarTy(Base::Bool, false),
                Term::Bin(ir_op, Box::new(la), Box::new(lb)),
            ))
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (la, lb) = lower_pair(a, b, None, ctx, budget)?;
            if la.0.0 != lb.0.0 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!("cannot compare {:?} and {:?}", la.0.0, lb.0.0),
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
                _ => la.0.1 || lb.0.1,
            };
            Ok(make_expr(
                ScalarTy(Base::Bool, nullable),
                Term::Bin(ir_op, Box::new(la), Box::new(lb)),
            ))
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
            let hint =
                ctx_base.filter(|base| matches!(base, Base::Int | Base::Decimal | Base::Float));
            let (la, lb) = lower_pair(a, b, hint, ctx, budget)?;
            if !matches!(la.0.0, Base::Int | Base::Decimal | Base::Float) || la.0.0 != lb.0.0 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!(
                        "arithmetic requires matching numeric types, found {:?} and {:?}",
                        la.0.0, lb.0.0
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
                ScalarTy(la.0.0, la.0.1 || lb.0.1),
                Term::Bin(ir_op, Box::new(la), Box::new(lb)),
            ))
        }
        BinOp::Coalesce => {
            let (la, lb) = lower_pair(a, b, ctx_base, ctx, budget)?;
            if !la.0.1 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(a.span),
                    "left operand of '??' must be optional",
                )));
            }
            if la.0.0 != lb.0.0 {
                return Err(LowerErr::Diag(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!(
                        "'??' operands must have matching base types, found {:?} and {:?}",
                        la.0.0, lb.0.0
                    ),
                )));
            }
            Ok(make_expr(
                lb.0,
                Term::Bin(Binary::Default, Box::new(la), Box::new(lb)),
            ))
        }
    }
}

#[cfg(test)]
#[path = "types_budget_tests.rs"]
mod tests;
