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

fn write_expr_min(root: &Expr, root_min_prec: u8, out: &mut String) {
    enum Step<'a> {
        Visit(&'a Expr, u8),
        Raw(&'a str),
        Owned(String),
        Esc(&'a str),
    }
    let mut stack = vec![Step::Visit(root, root_min_prec)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Raw(s) => out.push_str(s),
            Step::Owned(s) => out.push_str(&s),
            Step::Esc(s) => fmt_str_inner(s, out),
            Step::Visit(e, min_prec) => {
                let core = strip_parens(e);
                let p = prec(core);
                let wrap = p < min_prec;
                if wrap {
                    stack.push(Step::Raw(")"));
                }
                match &core.kind {
                    ExprKind::Lit(lit) => match lit {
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
                    },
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
                            stack.push(Step::Raw(" } else "));
                        } else {
                            stack.push(Step::Raw(" }"));
                            stack.push(Step::Visit(b, 0));
                            stack.push(Step::Raw(" } else { "));
                        }
                        stack.push(Step::Visit(a, 0));
                        stack.push(Step::Raw(" { "));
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
                            stack.push(Step::Raw("}"));
                            stack.push(Step::Visit(x, 0));
                            stack.push(Step::Raw("${"));
                        }
                        stack.push(Step::Esc(prefix));
                        stack.push(Step::Raw("\""));
                    }
                    ExprKind::Bucket(x, w) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Raw(&w.raw));
                        stack.push(Step::Raw(", "));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("bucket("));
                    }
                    ExprKind::Coarsen(x) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("coarsen("));
                    }
                    ExprKind::ValidateToken(x) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("validate_token("));
                    }
                    ExprKind::ValidatePattern(x, pat) => {
                        stack.push(Step::Raw("\")"));
                        stack.push(Step::Esc(pat));
                        stack.push(Step::Raw(", \""));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("validate_pattern("));
                    }
                    ExprKind::ToDecimal(x) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("to_decimal("));
                    }
                    ExprKind::ToInt(x) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("to_int("));
                    }
                    ExprKind::ToFloat(x) => {
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw("to_float("));
                    }
                    ExprKind::TryParse(base, x) => {
                        let name = match base {
                            Base::Int => "try_parse_int(",
                            Base::Decimal => "try_parse_decimal(",
                            Base::Float => "try_parse_float(",
                            Base::Bool => "try_parse_bool(",
                            Base::Date => "try_parse_date(",
                            _ => "try_parse_timestamp(",
                        };
                        stack.push(Step::Raw(")"));
                        stack.push(Step::Visit(x, 0));
                        stack.push(Step::Raw(name));
                    }
                    ExprKind::Method(recv, m) => {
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
                        stack.push(Step::Visit(recv, 9));
                    }
                    ExprKind::Un(UnOp::Neg, x) => {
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
                    ExprKind::Un(UnOp::Not, x) => {
                        stack.push(Step::Visit(x, 7));
                        stack.push(Step::Raw("not "));
                    }
                    ExprKind::Bin(op, a, b) => {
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
                }
                if wrap {
                    stack.push(Step::Raw("("));
                }
            }
        }
    }
}
