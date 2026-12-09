#![forbid(unsafe_code)]
use super::{Diagnostic, IrExpr, Payload, Span, Term, Value};
use std::cell::Cell;

pub(super) const MAX_EXPR_DEPTH: usize = 40;
pub(super) const MAX_EXPR_NODES: usize = 16_384;
pub(super) const MAX_PROGRAM_IR_NODES: usize = 262_144;
pub(super) const MAX_EXPR_BYTES: usize = 1024 * 1024;
pub(super) const MAX_PROGRAM_IR_BYTES: usize = 8 * 1024 * 1024;
pub(crate) const MAX_PIPELINE_CALLS: usize = 4096;

#[derive(Default)]
pub struct IrBudget {
    nodes: Cell<usize>,
    bytes: Cell<usize>,
    pipeline_calls: Cell<usize>,
}

impl IrBudget {
    pub(crate) fn charge(&self, cost: usize, span: Span) -> Result<(), Diagnostic> {
        let nodes = self
            .nodes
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
        self.nodes.set(nodes);
        Ok(())
    }

    pub(crate) fn charge_bytes(&self, cost: usize, span: Span) -> Result<(), Diagnostic> {
        if cost == 0 {
            return Ok(());
        }
        let bytes = self
            .bytes
            .get()
            .checked_add(cost)
            .filter(|&n| n <= MAX_PROGRAM_IR_BYTES)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "program exceeds maximum IR literal byte budget",
                )
            })?;
        self.bytes.set(bytes);
        Ok(())
    }

    pub(crate) fn charge_pipeline_call(&self, span: Span) -> Result<(), Diagnostic> {
        let calls = self
            .pipeline_calls
            .get()
            .checked_add(1)
            .filter(|&n| n <= MAX_PIPELINE_CALLS)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "program exceeds maximum pipeline call expansion budget",
                )
            })?;
        self.charge(1, span)?;
        self.pipeline_calls.set(calls);
        Ok(())
    }
}

pub struct LoweredArg {
    pub(super) expr: IrExpr,
    pub(super) nodes: usize,
    pub(super) bytes: usize,
}

impl LoweredArg {
    pub(super) fn new(expr: IrExpr, span: Span) -> Result<Self, Diagnostic> {
        let (nodes, bytes) = expanded_metrics(&expr, span)?;
        Ok(Self { expr, nodes, bytes })
    }
}

pub(super) struct LowerBudget {
    pub(super) depth: usize,
    pub(super) nodes: usize,
    pub(super) bytes: usize,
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

    pub(super) fn charge_bytes(
        &mut self,
        program: &IrBudget,
        cost: usize,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if cost == 0 {
            return Ok(());
        }
        let bytes = self
            .bytes
            .checked_add(cost)
            .filter(|&n| n <= MAX_EXPR_BYTES)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "inlined expression exceeds maximum literal byte budget",
                )
            })?;
        program.charge_bytes(cost, span)?;
        self.bytes = bytes;
        Ok(())
    }
}

pub(super) fn term_literal_bytes(term: &Term) -> usize {
    match term {
        Term::Lit(Value(_, Payload::Text(s))) => s.len(),
        Term::Lit(Value(_, Payload::Bytes(b))) => b.len(),
        Term::Interpolate(prefix, parts) => parts.iter().fold(prefix.len(), |acc, (_, suffix)| {
            acc.saturating_add(suffix.len())
        }),
        Term::Field(name) => name.len(),
        _ => 0,
    }
}

pub(super) fn expanded_metrics(expr: &IrExpr, span: Span) -> Result<(usize, usize), Diagnostic> {
    let mut nodes = 0usize;
    let mut bytes = 0usize;
    let mut pending = vec![(expr, 1usize)];
    while let Some((node, depth)) = pending.pop() {
        if depth > MAX_EXPR_DEPTH {
            return Err(Diagnostic::new(
                "E0102",
                Some(span),
                "expanded expression exceeds maximum static depth",
            ));
        }
        nodes += 1;
        bytes = bytes
            .checked_add(term_literal_bytes(&node.term))
            .filter(|&n| n <= MAX_EXPR_BYTES)
            .ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(span),
                    "expanded expression exceeds maximum literal byte budget",
                )
            })?;
        let next = depth + 1;
        match &node.term {
            Term::Lit(_) | Term::Field(_) => (),
            Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                pending.extend([(c.as_ref(), next), (a, next), (b, next)])
            }
            Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => pending.push((a, next)),
            Term::Bin(_, a, b) => pending.extend([(a.as_ref(), next), (b, next)]),
            Term::Interpolate(_, parts) => pending.extend(parts.iter().map(|p| (&p.0, next))),
        }
    }
    Ok((nodes, bytes))
}
