#![forbid(unsafe_code)]
#[path = "lower_meta.rs"]
mod lower_meta;

use super::LowerState;
use crate::{
    frontend::{
        Diagnostic,
        ast::*,
        grain::emit_e0205,
        literal::{parse_decimal_lit, parse_pos_usize, parse_usize},
        types::{ExprLowerCtx, lower_expr},
    },
    ir::{Agg, Base, Kind, Mode, Op, Order, Plan, Risk, ScalarTy, Win, plan},
};
pub(super) use lower_meta::check_pipeline_arg_matches_schema;
use lower_meta::{check_cols_unique, check_suppression_base, join_kw};
use std::collections::{BTreeMap, BTreeSet};

impl<'a> LowerState<'a> {
    pub(crate) fn lower_verb(
        &mut self,
        parent: usize,
        verb: &'a Verb,
        right: Option<usize>,
    ) -> Result<usize, Diagnostic> {
        let span = verb.span;
        let op = match &verb.kind {
            VerbKind::Where(e) => {
                let pt = &self.program.plans[parent].0;
                let vars = BTreeMap::new();
                let ctx = ExprLowerCtx {
                    fields: &pt.fields,
                    vars: &vars,
                    fns: self.fns,
                    ir_budget: self.ir_budget,
                };
                let ir_e = lower_expr(e, Some(Base::Bool), &ctx)?;
                if ir_e.ty != (ScalarTy::required(Base::Bool)) {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(e.span),
                        "where predicate must have required Bool type",
                    ));
                }
                Op::Where(parent, ir_e)
            }
            VerbKind::Select(cols) => {
                let names = check_cols_unique(&self.program.plans[parent].0, cols)?;
                Op::Select(parent, names)
            }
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
            VerbKind::Rename(pairs) => {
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
                Op::Rename(parent, ir_pairs)
            }
            VerbKind::Derive(binds) => {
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
                Op::Derive(parent, ir_binds)
            }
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
            VerbKind::DedupeBy(cols) => {
                let names = check_cols_unique(&self.program.plans[parent].0, cols)?;
                Op::Dedupe(parent, names)
            }
            VerbKind::Join(kind, _, on_cols) => {
                let right = right.ok_or_else(|| {
                    Diagnostic::new("E0102", Some(span), "missing right join input")
                })?;
                let left_ty = &self.program.plans[parent].0;
                let right_ty = &self.program.plans[right].0;
                let on = check_cols_unique(left_ty, on_cols)?;
                check_cols_unique(right_ty, on_cols)?;
                for k in &on {
                    let lf = left_ty.field(k).map_err(|_| {
                        Diagnostic::new(
                            "E0101",
                            Some(span),
                            format!("unknown left join key '.{k}'"),
                        )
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
                            format!("{} requires proven uniqueness on join key ({key_str})", join_kw(*kind)),
                        )
                        .with_hint("add key(...) to the schema, dedupe_by(...), or use a matching join cardinality"));
                    }
                }
                Op::Join(*kind, parent, right, on)
            }
            VerbKind::Union(_) => {
                let right = right.ok_or_else(|| {
                    Diagnostic::new("E0102", Some(span), "missing right union input")
                })?;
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
                Op::Union(parent, right)
            }
            VerbKind::Summarize(groups, aggs) => {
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
                    let (ir_agg, arg_span, agg_name) = match agg_spec {
                        AggSpec::Count => (Agg::Count, name.span, "count"),
                        AggSpec::CountDistinct(e) => (
                            Agg::CountDistinct(lower_expr(e, None, &ctx)?),
                            e.span,
                            "count_distinct",
                        ),
                        AggSpec::CountIf(e) => {
                            let ir_e = lower_expr(e, Some(Base::Bool), &ctx)?;
                            if ir_e.ty.base != Base::Bool {
                                return Err(Diagnostic::new(
                                    "E0102",
                                    Some(e.span),
                                    "count_if requires Bool expression",
                                ));
                            }
                            (Agg::CountIf(ir_e), e.span, "count_if")
                        }
                        AggSpec::Min(e) => (Agg::Min(lower_expr(e, None, &ctx)?), e.span, "min"),
                        AggSpec::Max(e) => (Agg::Max(lower_expr(e, None, &ctx)?), e.span, "max"),
                        AggSpec::Sum(e)
                        | AggSpec::Mean(e)
                        | AggSpec::Stddev(e)
                        | AggSpec::Variance(e)
                        | AggSpec::Median(e) => {
                            let ir_e = lower_expr(e, None, &ctx)?;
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
                            let ir_e = lower_expr(e, None, &ctx)?;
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
                        && !matches!(ir_agg, Agg::Min(_) | Agg::Max(_) | Agg::CountDistinct(_))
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
                    ir_aggs.push((name.name.clone(), ir_agg));
                }
                Op::Summarize(parent, group_names, ir_aggs)
            }
            VerbKind::Window(part, orders, wins) => {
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
                    let (ir_win, arg_span, win_name) = match w_spec {
                        WinSpec::RowNumber => (Win::RowNumber, name.span, "row_number"),
                        WinSpec::Rank => (Win::Rank, name.span, "rank"),
                        WinSpec::Lag(e) => (Win::Lag(lower_expr(e, None, &ctx)?), e.span, "lag"),
                        WinSpec::Lead(e) => (Win::Lead(lower_expr(e, None, &ctx)?), e.span, "lead"),
                        WinSpec::RunningSum(e) => {
                            let ir_e = lower_expr(e, None, &ctx)?;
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
                            (Win::RunningSum(ir_e), e.span, "running_sum")
                        }
                        WinSpec::RollingMean(e, n) => {
                            let count = parse_pos_usize(&n.raw, Some(n.span))?;
                            let ir_e = lower_expr(e, None, &ctx)?;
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
                            (Win::RollingMean(ir_e, count), e.span, "rolling_mean")
                        }
                    };
                    let _ = (arg_span, win_name);
                    ir_wins.push((name.name.clone(), ir_win));
                }
                Op::Window(parent, part_names, ir_orders, ir_wins)
            }
            VerbKind::PivotWider {
                names,
                values,
                columns,
            } => {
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
                if nf.ty != (ScalarTy::required(Base::Text)) {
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
                Op::Wider(parent, names.name.clone(), values.name.clone(), col_names)
            }
            VerbKind::PivotLonger {
                cols,
                names,
                values,
            } => {
                let pt = &self.program.plans[parent].0;
                let col_names = check_cols_unique(pt, cols)?;
                let first_ty = pt
                    .field(&col_names[0])
                    .map_err(|_| {
                        Diagnostic::new("E0101", Some(span), "unknown column in pivot_longer")
                    })?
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
                            format!(
                                "pivot_longer output '{out_name}' collides with remaining column"
                            ),
                        ));
                    }
                }
                Op::Longer(parent, col_names, names.name.clone(), values.name.clone())
            }
            VerbKind::Redact(cols) => {
                let names = check_cols_unique(&self.program.plans[parent].0, cols)?;
                Op::Redact(parent, names)
            }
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
                Op::Pseudonymize(parent, col.name.clone(), key.clone(), ver)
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
                Op::Groups(
                    parent,
                    k,
                    distinct_by.name.clone(),
                    mode.unwrap_or(Mode::Drop),
                )
            }
            VerbKind::SuppressSmallCells {
                min,
                distinct_by,
                columns,
            } => {
                let (k, aggs) = check_suppression_base(
                    self,
                    parent,
                    min,
                    distinct_by,
                    span,
                    "suppress_small_cells",
                )?;
                let pt = &self.program.plans[parent].0;
                let col_names = check_cols_unique(pt, columns)?;
                for c in &col_names {
                    if !aggs.iter().any(|(a, _)| a == c) {
                        return Err(Diagnostic::new(
                            "E0201",
                            Some(span),
                            format!(
                                "suppress_small_cells column '.{c}' must be a summary aggregate"
                            ),
                        ));
                    }
                }
                Op::Cells(parent, k, distinct_by.name.clone(), col_names)
            }
            VerbKind::Shuffle => Op::Shuffle(parent),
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
                Op::Declassify(parent, col.name.clone(), reason.clone())
            }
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
