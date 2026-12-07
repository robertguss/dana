#![forbid(unsafe_code)]
use super::{Diagnostic, IrExpr, Span, Term};
use std::cell::Cell;

pub(super) const MAX_EXPR_DEPTH: usize = 40;
pub(super) const MAX_EXPR_NODES: usize = 16_384;
pub(super) const MAX_PROGRAM_IR_NODES: usize = 262_144;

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
    pub(super) expr: IrExpr,
    pub(super) nodes: usize,
}

impl LoweredArg {
    pub(super) fn new(expr: IrExpr, span: Span) -> Result<Self, Diagnostic> {
        let nodes = expanded_size(&expr, span)?;
        Ok(Self { expr, nodes })
    }
}

pub(super) struct LowerBudget {
    pub(super) depth: usize,
    pub(super) nodes: usize,
    pub(super) modular_fn_check: bool,
}

impl LowerBudget {
    pub(super) fn charge(
        &mut self,
        program: &IrBudget,
        cost: usize,
        span: Span,
    ) -> Result<(), Diagnostic> {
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

pub(super) fn expanded_size(expr: &IrExpr, span: Span) -> Result<usize, Diagnostic> {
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
        match &node.term {
            Term::Lit(_) | Term::Field(_) => (),
            Term::If(c, a, b) => pending.extend([(c.as_ref(), next), (a, next), (b, next)]),
            Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => pending.push((a, next)),
            Term::Bin(_, a, b) => pending.extend([(a.as_ref(), next), (b, next)]),
            Term::Interpolate(_, parts) => pending.extend(parts.iter().map(|p| (&p.0, next))),
        }
    }
    Ok(nodes)
}
