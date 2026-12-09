#![forbid(unsafe_code)]
use super::{Diagnostic, SourceMap, Span};
use crate::ir::{ColGrain, Expr, Risk, Term};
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

pub fn line_hint_in(sources: &SourceMap, span: Span) -> String {
    if let Some(f) = sources.get(span.file) {
        let (line, col) = super::line_col(&f.text, span.start);
        match &f.name {
            Some(name) => format!("at {}:{line}:{col}", crate::host::sanitize_display(name)),
            None => format!("at {line}:{col}"),
        }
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
        match &e.term {
            Term::Field(n) => {
                if let Some(c) = causes.get(&(parent_idx, n.clone())) {
                    return Some(c.clone());
                }
            }
            Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                stack.extend([b.as_ref(), a.as_ref(), c.as_ref()])
            }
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
        match &e.term {
            Term::Bin(op, a, b) => {
                if matches!(op, crate::ir::Binary::Div) && !matches!(b.term, Term::Lit(_)) {
                    return "nonlinear division by variable operand";
                }
                let mut combined = a.grain.origins.clone();
                combined.extend_from_slice(&b.grain.origins);
                if !crate::ir::grain::coherent_origins(&combined) {
                    return "combining operands from conflicting source streams";
                }
                stack.extend([b.as_ref(), a.as_ref()]);
            }
            Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                let mut combined = c.grain.origins.clone();
                combined.extend_from_slice(&a.grain.origins);
                combined.extend_from_slice(&b.grain.origins);
                if !crate::ir::grain::coherent_origins(&combined) {
                    return "combining operands from conflicting source streams";
                }
                stack.extend([b.as_ref(), a.as_ref(), c.as_ref()]);
            }
            Term::Un(_, x) | Term::Bucket(x, _) | Term::Round(x, _) => {
                if !crate::ir::grain::coherent_origins(&x.grain.origins) {
                    return "combining operands from conflicting source streams";
                }
                stack.push(x);
            }
            Term::Interpolate(_, parts) => {
                let mut combined = Vec::new();
                for (x, _) in parts {
                    combined.extend_from_slice(&x.grain.origins);
                }
                if !crate::ir::grain::coherent_origins(&combined) {
                    return "combining operands from conflicting source streams";
                }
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
    sources: &SourceMap,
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
            let loc = line_hint_in(sources, span);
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
            format!("first expanding step was union {}", line_hint_in(sources, span)),
            "aggregate disjoint inputs before union, or dedupe on a certified unique origin key before reducing".to_owned(),
        ),
        Some(RiskCause::LongerFanOut { span }) => (
            format!(
                "first expanding/non-additive step was pivot_longer {}",
                line_hint_in(sources, span)
            ),
            "aggregate before pivot_longer, or use repetition-tolerant count_distinct/min/max".to_owned(),
        ),
        Some(RiskCause::SummarizeNonAdditive { span }) => (
            format!(
                "first non-additive step was summarize {}",
                line_hint_in(sources, span)
            ),
            "to combine means or ratios across groups, carry disjoint sums and counts and divide their totals".to_owned(),
        ),
        Some(RiskCause::WindowNonAdditive { span }) => (
            format!(
                "first non-additive step was window {}",
                line_hint_in(sources, span)
            ),
            "window outputs are non-additive; avoid re-aggregating window measures with repetition-sensitive reductions".to_owned(),
        ),
        Some(RiskCause::LockNonAdditive { col }) => (
            format!("column '{col}' is marked non_additive in schema.lock"),
            "use repetition-tolerant count_distinct, min, or max instead of summing or averaging a non_additive measure".to_owned(),
        ),
        Some(RiskCause::ExprNonAdditive { span, reason }) => (
            format!("first non-additive step was {reason} {}", line_hint_in(sources, span)),
            "avoid combining conflicting streams from the same source or dividing by variable operands before repetition-sensitive aggregation".to_owned(),
        ),
        None => match grain.risk {
            Risk::FannedOut => (
                "input dependency has fanned-out grain".to_owned(),
                "aggregate before expanding joins/unions, dedupe on a certified unique key, or carry sums and counts separately".to_owned(),
            ),
            _ => {
                let reason = explain_non_additive_expr(expr);
                (
                    format!("expression has {reason}"),
                    "avoid combining conflicting streams from the same source or dividing by variable operands before repetition-sensitive aggregation".to_owned(),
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
