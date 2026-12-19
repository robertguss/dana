#![forbid(unsafe_code)]
use super::fmt_str_inner;
use crate::frontend::ast::*;
use crate::ir::{Base, Payload};

fn strip_parens(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    e
}

fn prec(e: &Expr) -> u8 {
    match &strip_parens(e).kind {
        ExprKind::Let(..) => 0,
        ExprKind::Bin(op, ..) => match op {
            BinOp::Coalesce => 0,
            BinOp::Or => 1,
            BinOp::And => 2,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
            BinOp::Add | BinOp::Sub => 4,
            BinOp::Mul | BinOp::Div | BinOp::Mod => 5,
        },
        ExprKind::Un(UnOp::Not, _) => 7,
        ExprKind::Un(UnOp::Neg, _) => 8,
        ExprKind::Method(..) => 9,
        _ => 10,
    }
}

pub(crate) fn fmt_expr(e: &Expr) -> String {
    let mut out = String::new();
    write_expr_min(e, 0, &mut out);
    out
}

enum Step<'a> {
    Visit(&'a Expr, u8),
    Raw(&'a str),
    Owned(String),
    Esc(&'a str),
}

fn push_lit_steps<'a>(lit: &'a Lit, stack: &mut Vec<Step<'a>>) {
    match lit {
        Lit::Int(s) | Lit::Decimal(s) => stack.push(Step::Raw(s)),
        Lit::Float(s) => {
            stack.push(Step::Raw("f"));
            stack.push(Step::Raw(s));
        }
        Lit::Str(s) => {
            stack.push(Step::Raw("\""));
            stack.push(Step::Esc(s));
            stack.push(Step::Raw("\""));
        }
        Lit::Bool(true) => stack.push(Step::Raw("true")),
        Lit::Bool(false) => stack.push(Step::Raw("false")),
        Lit::None => stack.push(Step::Raw("none")),
        Lit::Typed(base, payload) => {
            let name = match base {
                Base::Bytes => "Bytes",
                Base::Date => "Date",
                Base::Timestamp => "Timestamp",
                Base::Duration => "Duration",
                _ => "",
            };
            stack.push(Step::Raw("\")"));
            stack.push(Step::Esc(payload));
            stack.push(Step::Raw("(\""));
            stack.push(Step::Raw(name));
        }
    }
}

fn push_method_steps<'a>(m: &'a MethodKind, stack: &mut Vec<Step<'a>>) {
    match m {
        MethodKind::Trim => stack.push(Step::Raw(".trim")),
        MethodKind::Lower => stack.push(Step::Raw(".lower")),
        MethodKind::Upper => stack.push(Step::Raw(".upper")),
        MethodKind::Len => stack.push(Step::Raw(".len")),
        MethodKind::Empty => stack.push(Step::Raw(".empty")),
        MethodKind::Year => stack.push(Step::Raw(".year")),
        MethodKind::Month => stack.push(Step::Raw(".month")),
        MethodKind::Day => stack.push(Step::Raw(".day")),
        MethodKind::Hour => stack.push(Step::Raw(".hour")),
        MethodKind::Dow => stack.push(Step::Raw(".dow")),
        MethodKind::DatePart => stack.push(Step::Raw(".date")),
        MethodKind::Abs => stack.push(Step::Raw(".abs")),
        MethodKind::Floor => stack.push(Step::Raw(".floor")),
        MethodKind::Ceil => stack.push(Step::Raw(".ceil")),
        MethodKind::Contains(arg) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(arg, 0));
            stack.push(Step::Raw(".contains("));
        }
        MethodKind::StartsWith(arg) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(arg, 0));
            stack.push(Step::Raw(".starts_with("));
        }
        MethodKind::EndsWith(arg) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(arg, 0));
            stack.push(Step::Raw(".ends_with("));
        }
        MethodKind::Replace(a, b) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(b, 0));
            stack.push(Step::Raw(", "));
            stack.push(Step::Visit(a, 0));
            stack.push(Step::Raw(".replace("));
        }
        MethodKind::Slice(a, b) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(b, 0));
            stack.push(Step::Raw(", "));
            stack.push(Step::Visit(a, 0));
            stack.push(Step::Raw(".slice("));
        }
        MethodKind::Split(a, b) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Visit(b, 0));
            stack.push(Step::Raw(", "));
            stack.push(Step::Visit(a, 0));
            stack.push(Step::Raw(".split("));
        }
        MethodKind::RoundTo(s) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Raw(&s.raw));
            stack.push(Step::Raw(".round_to("));
        }
    }
}

fn push_unary_builtin_steps<'a>(kind: &'a ExprKind, stack: &mut Vec<Step<'a>>) {
    let (prefix, x) = match kind {
        ExprKind::Coarsen(x) => ("coarsen(", x.as_ref()),
        ExprKind::ValidateToken(x) => ("validate_token(", x.as_ref()),
        ExprKind::ToDecimal(x) => ("to_decimal(", x.as_ref()),
        ExprKind::ToInt(x) => ("to_int(", x.as_ref()),
        ExprKind::ToFloat(x) => ("to_float(", x.as_ref()),
        ExprKind::TryParse(base, x) => {
            let name = match base {
                Base::Int => "try_parse_int(",
                Base::Decimal => "try_parse_decimal(",
                Base::Float => "try_parse_float(",
                Base::Bool => "try_parse_bool(",
                Base::Date => "try_parse_date(",
                _ => "try_parse_timestamp(",
            };
            (name, x.as_ref())
        }
        _ => return,
    };
    stack.push(Step::Raw(")"));
    stack.push(Step::Visit(x, 0));
    stack.push(Step::Raw(prefix));
}

fn push_bin_steps<'a>(op: BinOp, a: &'a Expr, b: &'a Expr, stack: &mut Vec<Step<'a>>) {
    let (sym, l_min, r_min) = match op {
        BinOp::Coalesce => (" ?? ", 1, 0),
        BinOp::Or => (" or ", 1, 2),
        BinOp::And => (" and ", 2, 3),
        BinOp::Eq => (" == ", 4, 4),
        BinOp::Ne => (" != ", 4, 4),
        BinOp::Lt => (" < ", 4, 4),
        BinOp::Le => (" <= ", 4, 4),
        BinOp::Gt => (" > ", 4, 4),
        BinOp::Ge => (" >= ", 4, 4),
        BinOp::Add => (" + ", 4, 5),
        BinOp::Sub => (" - ", 4, 5),
        BinOp::Mul => (" * ", 5, 7),
        BinOp::Div => (" / ", 5, 7),
        BinOp::Mod => (" % ", 5, 7),
    };
    stack.push(Step::Visit(b, r_min));
    stack.push(Step::Raw(sym));
    stack.push(Step::Visit(a, l_min));
}

fn push_neg_steps<'a>(x: &'a Expr, stack: &mut Vec<Step<'a>>) {
    let neg_paren = matches!(x.kind, ExprKind::Paren(_))
        && matches!(
            strip_parens(x).kind,
            ExprKind::Lit(Lit::Int(_) | Lit::Decimal(_) | Lit::Float(_))
        );
    if neg_paren {
        stack.push(Step::Raw(")"));
        stack.push(Step::Visit(x, 9));
        stack.push(Step::Raw("-("));
    } else {
        stack.push(Step::Visit(x, 9));
        stack.push(Step::Raw("-"));
    }
}

fn push_call_or_control_steps<'a>(kind: &'a ExprKind, stack: &mut Vec<Step<'a>>) {
    match kind {
        ExprKind::Call(name, args) => {
            stack.push(Step::Raw(")"));
            for (idx, arg) in args.iter().enumerate().rev() {
                stack.push(Step::Visit(arg, 0));
                if idx > 0 {
                    stack.push(Step::Raw(", "));
                }
            }
            stack.push(Step::Raw("("));
            stack.push(Step::Raw(name));
        }
        ExprKind::If(c, a, b) => {
            if matches!(strip_parens(b).kind, ExprKind::If(..)) {
                stack.push(Step::Visit(b, 0));
                stack.push(Step::Raw(" \x7d else "));
            } else {
                stack.push(Step::Raw(" \x7d"));
                stack.push(Step::Visit(b, 0));
                stack.push(Step::Raw(" \x7d else \x7b "));
            }
            stack.push(Step::Visit(a, 0));
            stack.push(Step::Raw(" \x7b "));
            stack.push(Step::Visit(c, 0));
            stack.push(Step::Raw("if "));
        }
        ExprKind::Let(name, val, body) => {
            stack.push(Step::Visit(body, 0));
            stack.push(Step::Raw(" in "));
            stack.push(Step::Visit(val, 0));
            stack.push(Step::Raw(" = "));
            stack.push(Step::Raw(&name.name));
            stack.push(Step::Raw("let "));
        }
        ExprKind::Interpolate(prefix, parts) => {
            stack.push(Step::Raw("\""));
            for (x, suffix) in parts.iter().rev() {
                stack.push(Step::Esc(suffix));
                stack.push(Step::Raw("\x7d"));
                stack.push(Step::Visit(x, 0));
                stack.push(Step::Raw("$\x7b"));
            }
            stack.push(Step::Esc(prefix));
            stack.push(Step::Raw("\""));
        }
        _ => {}
    }
}

fn push_expr_steps<'a>(core: &'a Expr, stack: &mut Vec<Step<'a>>) {
    match &core.kind {
        ExprKind::Lit(lit) => push_lit_steps(lit, stack),
        ExprKind::Const(val) => match &val.1 {
            Payload::Text(s) => {
                stack.push(Step::Raw("\""));
                stack.push(Step::Esc(s));
                stack.push(Step::Raw("\""));
            }
            p => stack.push(Step::Owned(crate::oracle::scalar::display(p))),
        },
        ExprKind::Var(n) => stack.push(Step::Raw(n)),
        ExprKind::Field(n) => {
            stack.push(Step::Raw(n));
            stack.push(Step::Raw("."));
        }
        ExprKind::Paren(_) => {}
        ExprKind::Call(..) | ExprKind::If(..) | ExprKind::Let(..) | ExprKind::Interpolate(..) => {
            push_call_or_control_steps(&core.kind, stack)
        }
        ExprKind::Bucket(x, w) => {
            stack.push(Step::Raw(")"));
            stack.push(Step::Raw(&w.raw));
            stack.push(Step::Raw(", "));
            stack.push(Step::Visit(x, 0));
            stack.push(Step::Raw("bucket("));
        }
        ExprKind::ValidatePattern(x, pat) => {
            stack.push(Step::Raw("\")"));
            stack.push(Step::Esc(pat));
            stack.push(Step::Raw(", \""));
            stack.push(Step::Visit(x, 0));
            stack.push(Step::Raw("validate_pattern("));
        }
        ExprKind::Coarsen(_)
        | ExprKind::ValidateToken(_)
        | ExprKind::ToDecimal(_)
        | ExprKind::ToInt(_)
        | ExprKind::ToFloat(_)
        | ExprKind::TryParse(..) => push_unary_builtin_steps(&core.kind, stack),
        ExprKind::Method(recv, m) => {
            push_method_steps(m, stack);
            stack.push(Step::Visit(recv, 9));
        }
        ExprKind::Un(UnOp::Neg, x) => push_neg_steps(x, stack),
        ExprKind::Un(UnOp::Not, x) => {
            stack.push(Step::Visit(x, 7));
            stack.push(Step::Raw("not "));
        }
        ExprKind::Bin(op, a, b) => push_bin_steps(*op, a, b, stack),
    }
}

fn write_expr_min(root: &Expr, root_min_prec: u8, out: &mut String) {
    let mut stack = vec![Step::Visit(root, root_min_prec)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Raw(s) => out.push_str(s),
            Step::Owned(s) => out.push_str(&s),
            Step::Esc(s) => fmt_str_inner(s, out),
            Step::Visit(e, min_prec) => {
                let core = strip_parens(e);
                let wrap = prec(core) < min_prec;
                if wrap {
                    stack.push(Step::Raw(")"));
                }
                push_expr_steps(core, &mut stack);
                if wrap {
                    stack.push(Step::Raw("("));
                }
            }
        }
    }
}
