#![forbid(unsafe_code)]
use super::lower_meta::{check_cols_unique, check_suppression_base};
use crate::{
    frontend::{
        Diagnostic, Span,
        ast::*,
        grain::emit_e0205,
        literal::{parse_decimal_lit, parse_pos_usize},
        lower::LowerState,
        types::{ExprLowerCtx, lower_expr},
    },
    ir::{Agg, Base, Mode, Op, Order, Risk, ScalarTy, Win},
};
use std::collections::{BTreeMap, BTreeSet};

impl<'a> LowerState<'a> {
    fn lower_agg_spec(
        &self,
        parent: usize,
        name: &Ident,
        agg_spec: &AggSpec,
        ctx: &ExprLowerCtx<'_>,
    ) -> Result<Agg, Diagnostic> {
        let (ir_agg, arg_span, agg_name) = match agg_spec {
            AggSpec::Count => (Agg::Count, name.span, "count"),
            AggSpec::CountDistinct(e) => (
                Agg::CountDistinct(lower_expr(e, None, ctx)?),
                e.span,
                "count_distinct",
            ),
            AggSpec::CountIf(e) => {
                let ir_e = lower_expr(e, Some(Base::Bool), ctx)?;
                if ir_e.ty.base != Base::Bool {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "count_if requires Bool expression",
                    ));
                }
                (Agg::CountIf(ir_e), e.span, "count_if")
            }
            AggSpec::Min(e) => (Agg::Min(lower_expr(e, None, ctx)?), e.span, "min"),
            AggSpec::Max(e) => (Agg::Max(lower_expr(e, None, ctx)?), e.span, "max"),
            AggSpec::Sum(e)
            | AggSpec::Mean(e)
            | AggSpec::Stddev(e)
            | AggSpec::Variance(e)
            | AggSpec::Median(e) => {
                let ir_e = lower_expr(e, None, ctx)?;
                if !matches!(ir_e.ty.base, Base::Int | Base::Decimal | Base::Float) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "numeric aggregate requires Int, Decimal, or Float",
                    ));
                }
                let (a, label) = match agg_spec {
                    AggSpec::Sum(_) => (Agg::Sum(ir_e), "sum"),
                    AggSpec::Mean(_) => (Agg::Mean(ir_e), "mean"),
                    AggSpec::Stddev(_) => (Agg::Stddev(ir_e), "stddev"),
                    AggSpec::Variance(_) => (Agg::Variance(ir_e), "variance"),
                    _ => (Agg::Median(ir_e), "median"),
                };
                (a, e.span, label)
            }
            AggSpec::Percentile(e, p) => {
                let ir_e = lower_expr(e, None, ctx)?;
                if !matches!(ir_e.ty.base, Base::Int | Base::Decimal | Base::Float) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "percentile requires numeric expression",
                    ));
                }
                let dec = parse_decimal_lit(&p.raw, false, Some(p.span))?;
                if !(0..=1_000_000_000_000_000_000).contains(&dec) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(p.span),
                        "percentile p must be within [0.0, 1.0]",
                    ));
                }
                (Agg::Percentile(ir_e, dec), e.span, "percentile")
            }
        };
        if let Some(arg) = ir_agg.arg()
            && !matches!(
                ir_agg,
                Agg::Min(_) | Agg::Max(_) | Agg::CountDistinct(_) | Agg::CountIf(_)
            )
            && arg.grain.risk != Risk::Current
        {
            return Err(emit_e0205(
                self.src_text,
                arg_span,
                agg_name,
                parent,
                arg,
                &arg.grain,
                &self.meta.risk_causes,
            ));
        }
        Ok(ir_agg)
    }

    pub(super) fn lower_summarize_verb(
        &self,
        parent: usize,
        groups: &[Ident],
        aggs: &[(Ident, AggSpec)],
    ) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let group_names = if groups.is_empty() {
            Vec::new()
        } else {
            check_cols_unique(pt, groups)?
        };
        let mut agg_names = BTreeSet::new();
        let vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &pt.fields,
            vars: &vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        let mut ir_aggs = Vec::with_capacity(aggs.len());
        for (name, agg_spec) in aggs {
            if group_names.contains(&name.name) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(name.span),
                    format!("aggregate name '{}' collides with group_by key", name.name),
                ));
            }
            if !agg_names.insert(name.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(name.span),
                    format!("duplicate aggregate name '{}'", name.name),
                ));
            }
            let ir_agg = self.lower_agg_spec(parent, name, agg_spec, &ctx)?;
            ir_aggs.push((name.name.clone(), ir_agg));
        }
        Ok(Op::Summarize(parent, group_names, ir_aggs))
    }

    fn lower_win_spec(
        &self,
        parent: usize,
        w_spec: &WinSpec,
        ctx: &ExprLowerCtx<'_>,
    ) -> Result<Win, Diagnostic> {
        match w_spec {
            WinSpec::RowNumber => Ok(Win::RowNumber),
            WinSpec::Rank => Ok(Win::Rank),
            WinSpec::Lag(e) => Ok(Win::Lag(lower_expr(e, None, ctx)?)),
            WinSpec::Lead(e) => Ok(Win::Lead(lower_expr(e, None, ctx)?)),
            WinSpec::RunningSum(e) => {
                let ir_e = lower_expr(e, None, ctx)?;
                if !matches!(ir_e.ty.base, Base::Int | Base::Decimal | Base::Float) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "running_sum requires numeric expression",
                    ));
                }
                if ir_e.grain.risk != Risk::Current {
                    return Err(emit_e0205(
                        self.src_text,
                        e.span,
                        "running_sum",
                        parent,
                        &ir_e,
                        &ir_e.grain,
                        &self.meta.risk_causes,
                    ));
                }
                Ok(Win::RunningSum(ir_e))
            }
            WinSpec::RollingMean(e, n) => {
                let count = parse_pos_usize(&n.raw, Some(n.span))?;
                let ir_e = lower_expr(e, None, ctx)?;
                if !matches!(ir_e.ty.base, Base::Int | Base::Decimal | Base::Float) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "rolling_mean requires numeric expression",
                    ));
                }
                if ir_e.grain.risk != Risk::Current {
                    return Err(emit_e0205(
                        self.src_text,
                        e.span,
                        "rolling_mean",
                        parent,
                        &ir_e,
                        &ir_e.grain,
                        &self.meta.risk_causes,
                    ));
                }
                Ok(Win::RollingMean(ir_e, count))
            }
        }
    }

    pub(super) fn lower_window_verb(
        &self,
        parent: usize,
        part: &[Ident],
        orders: &[OrderSpec],
        wins: &[(Ident, WinSpec)],
    ) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let part_names = if part.is_empty() {
            Vec::new()
        } else {
            check_cols_unique(pt, part)?
        };
        let order_cols: Vec<Ident> = orders.iter().map(|o| o.col.clone()).collect();
        check_cols_unique(pt, &order_cols)?;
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
        let mut win_names = BTreeSet::new();
        let vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &pt.fields,
            vars: &vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        let mut ir_wins = Vec::with_capacity(wins.len());
        for (name, w_spec) in wins {
            if pt.field(&name.name).is_ok() {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(name.span),
                    format!(
                        "window output '{}' collides with existing column",
                        name.name
                    ),
                ));
            }
            if !win_names.insert(name.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(name.span),
                    format!("duplicate window output '{}'", name.name),
                ));
            }
            let ir_win = self.lower_win_spec(parent, w_spec, &ctx)?;
            ir_wins.push((name.name.clone(), ir_win));
        }
        Ok(Op::Window(parent, part_names, ir_orders, ir_wins))
    }

    pub(super) fn lower_pivot_wider_verb(
        &self,
        parent: usize,
        names: &Ident,
        values: &Ident,
        columns: &[Ident],
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let nf = pt.field(&names.name).map_err(|_| {
            Diagnostic::new(
                "E0101",
                Some(names.span),
                format!("unknown column '.{}'", names.name),
            )
        })?;
        if pt.field(&values.name).is_err() {
            return Err(Diagnostic::new(
                "E0101",
                Some(values.span),
                format!("unknown column '.{}'", values.name),
            ));
        }
        if names.name == values.name {
            return Err(Diagnostic::new(
                "E0101",
                Some(span),
                "pivot_wider names and values columns must be distinct",
            ));
        }
        if nf.ty != ScalarTy::required(Base::Text) {
            return Err(Diagnostic::new(
                "E0102",
                Some(names.span),
                "pivot_wider names column must be required Text",
            ));
        }
        let mut seen = BTreeSet::new();
        let mut col_names = Vec::with_capacity(columns.len());
        for c in columns {
            if !seen.insert(c.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(c.span),
                    format!("duplicate column '{}' in pivot_wider", c.name),
                ));
            }
            if pt
                .fields
                .iter()
                .any(|f| f.name == c.name && f.name != names.name && f.name != values.name)
            {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(c.span),
                    format!(
                        "pivot_wider column '{}' collides with grouping column",
                        c.name
                    ),
                ));
            }
            col_names.push(c.name.clone());
        }
        Ok(Op::Wider(
            parent,
            names.name.clone(),
            values.name.clone(),
            col_names,
        ))
    }

    pub(super) fn lower_pivot_longer_verb(
        &self,
        parent: usize,
        cols: &[Ident],
        names: &Ident,
        values: &Ident,
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let pt = &self.program.plans[parent].0;
        let col_names = check_cols_unique(pt, cols)?;
        let first_ty = pt
            .field(&col_names[0])
            .map_err(|_| Diagnostic::new("E0101", Some(span), "unknown column in pivot_longer"))?
            .ty;
        for c in &col_names {
            let f = pt.field(c).map_err(|_| {
                Diagnostic::new("E0101", Some(span), "unknown column in pivot_longer")
            })?;
            if f.ty != first_ty {
                return Err(Diagnostic::new(
                    "E0102",
                    Some(span),
                    "pivot_longer columns must all have identical scalar types",
                ));
            }
        }
        if names.name == values.name {
            return Err(Diagnostic::new(
                "E0101",
                Some(span),
                "pivot_longer names and values outputs must be distinct",
            ));
        }
        for out_name in [&names.name, &values.name] {
            if pt
                .fields
                .iter()
                .any(|f| f.name == *out_name && !col_names.contains(&f.name))
            {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(span),
                    format!("pivot_longer output '{out_name}' collides with remaining column"),
                ));
            }
        }
        Ok(Op::Longer(
            parent,
            col_names,
            names.name.clone(),
            values.name.clone(),
        ))
    }

    fn lower_suppress_cells_verb(
        &self,
        parent: usize,
        min: &RawNum,
        distinct_by: &Ident,
        columns: &[Ident],
        span: Span,
    ) -> Result<Op, Diagnostic> {
        let (k, aggs) =
            check_suppression_base(self, parent, min, distinct_by, span, "suppress_small_cells")?;
        let pt = &self.program.plans[parent].0;
        let col_names = check_cols_unique(pt, columns)?;
        for c in &col_names {
            if !aggs.iter().any(|(a, _)| a == c) {
                return Err(Diagnostic::new(
                    "E0201",
                    Some(span),
                    format!("suppress_small_cells column '.{c}' must be a summary aggregate"),
                ));
            }
        }
        Ok(Op::Cells(parent, k, distinct_by.name.clone(), col_names))
    }

    pub(super) fn lower_privacy_verb(
        &self,
        parent: usize,
        kind: &VerbKind,
        span: Span,
    ) -> Result<Op, Diagnostic> {
        match kind {
            VerbKind::Redact(cols) => Ok(Op::Redact(
                parent,
                check_cols_unique(&self.program.plans[parent].0, cols)?,
            )),
            VerbKind::Pseudonymize { col, key, version } => {
                let pt = &self.program.plans[parent].0;
                let f = pt.field(&col.name).map_err(|_| {
                    Diagnostic::new(
                        "E0101",
                        Some(col.span),
                        format!("unknown column '.{}'", col.name),
                    )
                })?;
                if f.ty.nullable || !matches!(f.ty.base, Base::Text | Base::Bytes | Base::Int) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(col.span),
                        "pseudonymize requires non-nullable Text, Bytes, or Int column",
                    ));
                }
                let ver = parse_pos_usize(&version.raw, Some(version.span))?;
                Ok(Op::Pseudonymize(parent, col.name.clone(), key.clone(), ver))
            }
            VerbKind::SuppressSmallGroups {
                min,
                distinct_by,
                mode,
            } => {
                let (k, _) = check_suppression_base(
                    self,
                    parent,
                    min,
                    distinct_by,
                    span,
                    "suppress_small_groups",
                )?;
                Ok(Op::Groups(
                    parent,
                    k,
                    distinct_by.name.clone(),
                    mode.unwrap_or(Mode::Drop),
                ))
            }
            VerbKind::SuppressSmallCells {
                min,
                distinct_by,
                columns,
            } => self.lower_suppress_cells_verb(parent, min, distinct_by, columns, span),
            VerbKind::Shuffle => Ok(Op::Shuffle(parent)),
            VerbKind::Declassify { col, reason } => {
                if self.program.plans[parent].0.field(&col.name).is_err() {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(col.span),
                        format!("unknown column '.{}' in declassify", col.name),
                    ));
                }
                if reason.trim().is_empty() {
                    return Err(Diagnostic::new(
                        "E0201",
                        Some(span),
                        "declassify reason cannot be blank",
                    ));
                }
                Ok(Op::Declassify(parent, col.name.clone(), reason.clone()))
            }
            _ => Err(Diagnostic::new(
                "E0102",
                Some(span),
                "invalid pipeline step",
            )),
        }
    }
}
