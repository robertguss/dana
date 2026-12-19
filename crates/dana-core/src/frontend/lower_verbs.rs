#![forbid(unsafe_code)]
#[path = "lower_meta.rs"]
mod lower_meta;
#[path = "lower_verbs_extra.rs"]
mod lower_verbs_extra;

use super::LowerState;
use crate::{
    frontend::{
        Diagnostic, Span,
        ast::*,
        literal::parse_usize,
        types::{ExprLowerCtx, lower_expr},
    },
    ir::{Base, Kind, Op, Order, Plan, ScalarTy, plan},
};
pub(super) use lower_meta::check_pipeline_arg_matches_schema;
use lower_meta::{check_cols_unique, join_kw};
use std::collections::{BTreeMap, BTreeSet};

impl<'a> LowerState<'a> {
    fn lower_where_verb(&self, parent: usize, e: &Expr) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &pt.fields,
            vars: &vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        let ir_e = lower_expr(e, Some(Base::Bool), &ctx)?;
        if ir_e.ty != ScalarTy::required(Base::Bool) {
            return Err(Diagnostic::new(
                "E0102",
                Some(e.span),
                "where predicate must have required Bool type",
            ));
        }
        Ok(Op::Where(parent, ir_e))
    }

    fn lower_rename_verb(
        &self,
        parent: usize,
        pairs: &[(Ident, Ident)],
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let mut olds = Vec::with_capacity(pairs.len());
        let mut news = BTreeSet::new();
        let mut ir_pairs = Vec::with_capacity(pairs.len());
        for (new, old) in pairs {
            if !news.insert(new.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(new.span),
                    format!("duplicate target name '{}' in rename", new.name),
                ));
            }
            olds.push(old.clone());
            ir_pairs.push((new.name.clone(), old.name.clone()));
        }
        check_cols_unique(pt, &olds)?;
        let mut out_names = BTreeSet::new();
        for f in &pt.fields {
            let next = ir_pairs
                .iter()
                .find(|(_, o)| *o == f.name)
                .map_or(f.name.as_str(), |(n, _)| n.as_str());
            if !out_names.insert(next) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(span),
                    format!("rename collides with existing column '{next}'"),
                ));
            }
        }
        Ok(Op::Rename(parent, ir_pairs))
    }

    fn lower_derive_verb(&self, parent: usize, binds: &[(Ident, Expr)]) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let mut seen = BTreeSet::new();
        let vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &pt.fields,
            vars: &vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        let mut ir_binds = Vec::with_capacity(binds.len());
        for (name, e) in binds {
            if !seen.insert(name.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(name.span),
                    format!("duplicate derive target '{}'", name.name),
                ));
            }
            let ir_e = lower_expr(e, None, &ctx)?;
            ir_binds.push((name.name.clone(), ir_e));
        }
        Ok(Op::Derive(parent, ir_binds))
    }

    fn lower_join_verb(
        &self,
        parent: usize,
        kind: Kind,
        on_cols: &[Ident],
        right: Option<usize>,
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let right = right
            .ok_or_else(|| Diagnostic::new("E0102", Some(span), "missing right join input"))?;
        let left_ty = &self.program.plans[parent].0;
        let right_ty = &self.program.plans[right].0;
        let on = check_cols_unique(left_ty, on_cols)?;
        check_cols_unique(right_ty, on_cols)?;
        for k in &on {
            let lf = left_ty.field(k).map_err(|_| {
                Diagnostic::new("E0101", Some(span), format!("unknown left join key '.{k}'"))
            })?;
            let rf = right_ty.field(k).map_err(|_| {
                Diagnostic::new(
                    "E0101",
                    Some(span),
                    format!("unknown right join key '.{k}'"),
                )
            })?;
            if lf.ty.base != rf.ty.base {
                return Err(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!(
                        "join key '.{k}' type mismatch: {:?}{} vs {:?}{}",
                        lf.ty.base,
                        if lf.ty.nullable { "?" } else { "" },
                        rf.ty.base,
                        if rf.ty.nullable { "?" } else { "" }
                    ),
                ));
            }
        }
        if !matches!(kind, Kind::Semi | Kind::Anti) {
            for g in &right_ty.fields {
                if !on.contains(&g.name) && left_ty.field(&g.name).is_ok() {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(span),
                        format!(
                            "join column collision on non-key column '.{}'; rename it before joining",
                            g.name
                        ),
                    ));
                }
            }
            let l_ok = left_ty.grain.covers(&on);
            let r_ok = right_ty.grain.covers(&on);
            let ok = match kind {
                Kind::One | Kind::LeftOne => l_ok && r_ok,
                Kind::Many | Kind::LeftMany => l_ok,
                _ => r_ok,
            };
            if !ok {
                let key_str = on
                    .iter()
                    .map(|k| format!(".{k}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(Diagnostic::new(
                    "E0204",
                    Some(span),
                    format!("{} requires proven uniqueness on join key ({key_str})", join_kw(kind)),
                )
                .with_hint("add key(...) to the schema, dedupe_by(...), or use a matching join cardinality"));
            }
        }
        Ok(Op::Join(kind, parent, right, on))
    }

    fn lower_union_verb(
        &self,
        parent: usize,
        right: Option<usize>,
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let right = right
            .ok_or_else(|| Diagnostic::new("E0102", Some(span), "missing right union input"))?;
        let left_ty = &self.program.plans[parent].0;
        let right_ty = &self.program.plans[right].0;
        if left_ty.names() != right_ty.names() {
            return Err(Diagnostic::new(
                "E0102",
                Some(span),
                "union inputs must have identical ordered column names",
            ));
        }
        for (lf, rf) in left_ty.fields.iter().zip(&right_ty.fields) {
            if lf.ty != rf.ty {
                return Err(Diagnostic::new(
                    "E0102",
                    Some(span),
                    format!("union column '.{}' type mismatch", lf.name),
                ));
            }
        }
        Ok(Op::Union(parent, right))
    }

    pub(crate) fn lower_verb(
        &mut self,
        parent: usize,
        verb: &'a Verb,
        right: Option<usize>,
    ) -> Result<usize, Diagnostic> {
        let span = verb.span;
        let op = match &verb.kind {
            VerbKind::Where(e) => self.lower_where_verb(parent, e)?,
            VerbKind::Select(cols) => Op::Select(
                parent,
                check_cols_unique(&self.program.plans[parent].0, cols)?,
            ),
            VerbKind::Drop(cols) => {
                let pt = &self.program.plans[parent].0;
                let names = check_cols_unique(pt, cols)?;
                if names.len() >= pt.fields.len() {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(span),
                        "drop cannot remove all columns from table",
                    ));
                }
                Op::Drop(parent, names)
            }
            VerbKind::Rename(pairs) => self.lower_rename_verb(parent, pairs, span)?,
            VerbKind::Derive(binds) => self.lower_derive_verb(parent, binds)?,
            VerbKind::Sort(orders) => {
                let pt = &self.program.plans[parent].0;
                let cols: Vec<Ident> = orders.iter().map(|o| o.col.clone()).collect();
                check_cols_unique(pt, &cols)?;
                let ir_orders = orders
                    .iter()
                    .map(|o| {
                        if o.desc {
                            Order::Desc(o.col.name.clone())
                        } else {
                            Order::Asc(o.col.name.clone())
                        }
                    })
                    .collect();
                Op::Sort(parent, ir_orders)
            }
            VerbKind::Limit(n) => Op::Limit(parent, parse_usize(&n.raw, Some(n.span))?),
            VerbKind::Distinct => Op::Distinct(parent),
            VerbKind::DedupeBy(cols) => Op::Dedupe(
                parent,
                check_cols_unique(&self.program.plans[parent].0, cols)?,
            ),
            VerbKind::Join(kind, _, on_cols) => {
                self.lower_join_verb(parent, *kind, on_cols, right, span)?
            }
            VerbKind::Union(_) => self.lower_union_verb(parent, right, span)?,
            VerbKind::Summarize(groups, aggs) => self.lower_summarize_verb(parent, groups, aggs)?,
            VerbKind::Window(part, orders, wins) => {
                self.lower_window_verb(parent, part, orders, wins)?
            }
            VerbKind::PivotWider {
                names,
                values,
                columns,
            } => self.lower_pivot_wider_verb(parent, names, values, columns, span)?,
            VerbKind::PivotLonger {
                cols,
                names,
                values,
            } => self.lower_pivot_longer_verb(parent, cols, names, values, span)?,
            VerbKind::Redact(_)
            | VerbKind::Pseudonymize { .. }
            | VerbKind::SuppressSmallGroups { .. }
            | VerbKind::SuppressSmallCells { .. }
            | VerbKind::Shuffle
            | VerbKind::Declassify { .. } => self.lower_privacy_verb(parent, &verb.kind, span)?,
        };

        self.ensure_plan_budget(span)?;
        let new_idx = self.program.plans.len();
        let ty = plan::infer(&self.program, new_idx, &op)
            .map_err(|_| Diagnostic::new("E0102", Some(span), "invalid pipeline step"))?;
        self.record_risk_causes(new_idx, &op, &ty, span);
        self.program.plans.push(Plan(ty, op));
        self.meta.plan_spans.push(span);
        Ok(new_idx)
    }
}
