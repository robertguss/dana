#![forbid(unsafe_code)]
use super::{Diagnostic, Span};
use crate::ir::{ColGrain, Destination, Expr, Op, Risk, Term};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub enum RiskCause {
    LockNonAdditive {
        col: String,
    },
    JoinedFanOut {
        verb: &'static str,
        span: Span,
        dedupe_hint: Option<String>,
    },
    UnionFanOut {
        span: Span,
    },
    LongerFanOut {
        span: Span,
    },
    SummarizeNonAdditive {
        span: Span,
    },
    WindowNonAdditive {
        span: Span,
    },
    ExprNonAdditive {
        span: Span,
        reason: &'static str,
    },
}

pub fn line_hint(src: Option<&str>, span: Span) -> String {
    if let Some(s) = src {
        let (line, col) = super::line_col(s, span.start);
        format!("at {line}:{col}")
    } else {
        format!("at byte {}", span.start)
    }
}

pub fn first_expr_cause(
    parent_idx: usize,
    expr: &Expr,
    causes: &BTreeMap<(usize, String), RiskCause>,
) -> Option<RiskCause> {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.4 {
            Term::Field(n) => {
                if let Some(c) = causes.get(&(parent_idx, n.clone())) {
                    return Some(c.clone());
                }
            }
            Term::If(c, a, b) => stack.extend([b.as_ref(), a.as_ref(), c.as_ref()]),
            Term::Un(_, x) | Term::Bucket(x, _) | Term::Round(x, _) => stack.push(x),
            Term::Bin(_, a, b) => stack.extend([b.as_ref(), a.as_ref()]),
            Term::Interpolate(_, parts) => {
                for (x, _) in parts.iter().rev() {
                    stack.push(x);
                }
            }
            Term::Lit(_) => (),
        }
    }
    None
}

pub fn explain_non_additive_expr(expr: &Expr) -> &'static str {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.4 {
            Term::Bin(op, a, b) => {
                if matches!(op, crate::ir::Binary::Div) && !matches!(b.4, Term::Lit(_)) {
                    return "nonlinear division by variable operand";
                }
                if matches!(op, crate::ir::Binary::Mul)
                    && !matches!(a.4, Term::Lit(_))
                    && !matches!(b.4, Term::Lit(_))
                {
                    return "nonlinear product of variable operands";
                }
                if a.3.1.iter().any(|o| b.3.1.iter().any(|p| p.0 == o.0)) {
                    return "combining operands from overlapping source origin";
                }
                stack.extend([b.as_ref(), a.as_ref()]);
            }
            Term::If(c, a, b) => stack.extend([b.as_ref(), a.as_ref(), c.as_ref()]),
            Term::Un(_, x) | Term::Bucket(x, _) | Term::Round(x, _) => stack.push(x),
            Term::Interpolate(_, parts) => {
                for (x, _) in parts.iter().rev() {
                    stack.push(x);
                }
            }
            Term::Lit(_) | Term::Field(_) => (),
        }
    }
    "non-additive expression dependency"
}

pub fn emit_e0205(
    src_text: &str,
    consume_span: Span,
    op_name: &str,
    parent_idx: usize,
    expr: &Expr,
    grain: &ColGrain,
    causes: &BTreeMap<(usize, String), RiskCause>,
) -> Diagnostic {
    let cause = first_expr_cause(parent_idx, expr, causes);
    let (step_desc, repair) = match cause {
        Some(RiskCause::JoinedFanOut {
            verb,
            span,
            dedupe_hint,
        }) => {
            let loc = line_hint(Some(src_text), span);
            let step = format!("first expanding step was {verb} {loc}");
            let hint = if let Some(k) = dedupe_hint {
                format!(
                    "aggregate this measure before {verb}, or restore uniqueness with dedupe_by({k}) on the retained certified key"
                )
            } else {
                format!(
                    "aggregate this measure before {verb}, or retain a certified unique key and apply dedupe_by(...) before reducing"
                )
            };
            (step, hint)
        }
        Some(RiskCause::UnionFanOut { span }) => (
            format!("first expanding step was union {}", line_hint(Some(src_text), span)),
            "aggregate disjoint inputs before union, or dedupe on a certified unique origin key before reducing".to_owned(),
        ),
        Some(RiskCause::LongerFanOut { span }) => (
            format!(
                "first expanding/non-additive step was pivot_longer {}",
                line_hint(Some(src_text), span)
            ),
            "aggregate before pivot_longer, or use repetition-tolerant count_distinct/min/max".to_owned(),
        ),
        Some(RiskCause::SummarizeNonAdditive { span }) => (
            format!(
                "first non-additive step was summarize {}",
                line_hint(Some(src_text), span)
            ),
            "to combine means or ratios across groups, carry disjoint sums and counts and divide their totals".to_owned(),
        ),
        Some(RiskCause::WindowNonAdditive { span }) => (
            format!(
                "first non-additive step was window {}",
                line_hint(Some(src_text), span)
            ),
            "window outputs are non-additive; avoid re-aggregating window measures with repetition-sensitive reductions".to_owned(),
        ),
        Some(RiskCause::LockNonAdditive { col }) => (
            format!("column '{col}' is marked non_additive in schema.lock"),
            "use repetition-tolerant count_distinct, min, or max instead of summing or averaging a non_additive measure".to_owned(),
        ),
        Some(RiskCause::ExprNonAdditive { span, reason }) => (
            format!("first non-additive step was {reason} {}", line_hint(Some(src_text), span)),
            "avoid combining same-origin measures or variable products/ratios before repetition-sensitive aggregation".to_owned(),
        ),
        None => match grain.0 {
            Risk::FannedOut => (
                "input dependency has fanned-out grain".to_owned(),
                "aggregate before expanding joins/unions, dedupe on a certified unique key, or carry sums and counts separately".to_owned(),
            ),
            _ => {
                let reason = explain_non_additive_expr(expr);
                (
                    format!("expression has {reason}"),
                    "avoid combining same-origin measures or variable products/ratios before repetition-sensitive aggregation".to_owned(),
                )
            }
        },
    };
    Diagnostic::new(
        "E0205",
        Some(consume_span),
        format!(
            "repetition-sensitive reduction '{op_name}' cannot consume non-current measure; {step_desc}"
        ),
    )
    .with_hint(repair)
}

pub fn check(
    program: &crate::ir::Program,
    meta: &super::lower::PlanMeta,
) -> Result<(), Diagnostic> {
    for (idx, s) in program.3.iter().enumerate() {
        if let Destination::DbUpsert(conn, table, keys) = &s.1.0 {
            let input_ty = &s.1.1;
            if !input_ty.3.covers(keys) {
                let key_str = keys
                    .iter()
                    .map(|k| format!(".{k}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(Diagnostic::new(
                    "E0204",
                    meta.sink_spans.get(idx).copied(),
                    format!(
                        "db_upsert into {conn}.\"{table}\" requires input grain covering key({key_str})"
                    ),
                )
                .with_hint(format!(
                    "ensure upstream keys survive or apply dedupe_by({key_str}) before db_upsert"
                )));
            }
        }
    }
    for (idx, plan) in program.2.iter().enumerate() {
        if let Op::Join(kind, a, b, on) = &plan.1
            && !matches!(kind, crate::ir::Kind::Semi | crate::ir::Kind::Anti)
        {
            let left = &program.2[*a].0;
            let right = &program.2[*b].0;
            let l_ok = left.3.covers(on);
            let r_ok = right.3.covers(on);
            let ok = match kind {
                crate::ir::Kind::One | crate::ir::Kind::LeftOne => l_ok && r_ok,
                crate::ir::Kind::Many | crate::ir::Kind::LeftMany => l_ok,
                _ => r_ok,
            };
            if !ok {
                return Err(Diagnostic::new(
                    "E0204",
                    meta.plan_spans.get(idx).copied(),
                    "join uniqueness requirement is not satisfied by input grain",
                ));
            }
        }
    }
    Ok(())
}
