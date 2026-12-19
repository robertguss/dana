#![forbid(unsafe_code)]

use crate::db::{SqlDialect, quote_sql_ident};
use crate::plan::pushdown::expr_can_fail;
use crate::plan::sql_expr::{ORD_COL, PgColKind, SqlGen};
use dana_core::ir::{Agg, Base, Op, Order, Program, TableTy, Win};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const OK_PREFIX: &str = "__dana$ok";

#[derive(Clone, Debug)]
pub(crate) struct OrderItem {
    pub col: String,
    pub base: Base,
    pub kind: Option<PgColKind>,
    pub desc: bool,
}

pub(crate) struct GroupSchedule {
    pub needs_materialize: BTreeSet<usize>,
    pub need_ord_out: BTreeSet<usize>,
}

pub(crate) fn analyze_group_schedule(
    program: &Program,
    pushed_steps: &[usize],
    root_step: usize,
    dialect: SqlDialect,
) -> GroupSchedule {
    let mut children: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut step_fallible_out: BTreeSet<usize> = BTreeSet::new();
    let mut step_fallible_expr: BTreeSet<usize> = BTreeSet::new();
    let mut has_filter: BTreeSet<usize> = BTreeSet::new();
    let mut need_ord_out: BTreeSet<usize> = BTreeSet::new();

    for &s in pushed_steps {
        let op = &program.plans[s].1;
        for p in op.parents() {
            children.entry(p).or_default().push(s);
        }
        if step_has_fallible_output(op, dialect) {
            step_fallible_out.insert(s);
        }
        if step_has_fallible_row_expr(op, dialect) {
            step_fallible_expr.insert(s);
        }
        let filtered = match op {
            Op::Read(..) => false,
            Op::Where(..)
            | Op::Limit(..)
            | Op::Distinct(..)
            | Op::Dedupe(..)
            | Op::Join(..)
            | Op::Summarize(..) => true,
            Op::Select(j, _)
            | Op::Drop(j, _)
            | Op::Rename(j, _)
            | Op::Derive(j, _)
            | Op::Sort(j, _)
            | Op::Window(j, ..) => has_filter.contains(j),
            _ => false,
        };
        if filtered {
            has_filter.insert(s);
        }
        if require_ord_on_input(op) {
            for p in op.parents() {
                need_ord_out.insert(p);
            }
        }
    }

    let mut needs_materialize = BTreeSet::new();
    for &s in pushed_steps {
        if s == root_step {
            continue;
        }
        let child_fallible_expr = children
            .get(&s)
            .is_some_and(|cs| cs.iter().any(|c| step_fallible_expr.contains(c)));
        if step_fallible_out.contains(&s) || (has_filter.contains(&s) && child_fallible_expr) {
            needs_materialize.insert(s);
        }
    }

    GroupSchedule {
        needs_materialize,
        need_ord_out,
    }
}

fn require_ord_on_input(op: &Op) -> bool {
    match op {
        Op::Distinct(_) | Op::Dedupe(..) | Op::Join(..) | Op::Window(..) => true,
        Op::Summarize(_, keys, _) => !keys.is_empty(),
        _ => false,
    }
}

fn step_has_fallible_row_expr(op: &Op, dialect: SqlDialect) -> bool {
    match op {
        Op::Where(_, pred) => expr_can_fail(pred, dialect),
        Op::Derive(_, assigns) => assigns.iter().any(|(_, e)| expr_can_fail(e, dialect)),
        Op::Summarize(_, _, aggs) => aggs
            .iter()
            .any(|(_, a)| a.arg().is_some_and(|e| expr_can_fail(e, dialect))),
        Op::Window(_, _, _, wins) => wins
            .iter()
            .any(|(_, w)| w.arg().is_some_and(|e| expr_can_fail(e, dialect))),
        _ => false,
    }
}

fn step_has_fallible_output(op: &Op, dialect: SqlDialect) -> bool {
    if step_has_fallible_row_expr(op, dialect) {
        return true;
    }
    match op {
        Op::Summarize(_, _, aggs) => aggs.iter().any(|(_, a)| matches!(a, Agg::Sum(_))),
        Op::Window(_, _, _, wins) => wins.iter().any(|(_, w)| matches!(w, Win::RunningSum(_))),
        _ => false,
    }
}

pub(crate) fn read_order_items(
    program: &Program,
    src_idx: usize,
    read_kinds: &BTreeMap<String, PgColKind>,
) -> Result<Vec<OrderItem>, String> {
    let source = &program.sources[src_idx];
    let order_logical = source
        .keys
        .first()
        .cloned()
        .unwrap_or_else(|| source.columns.iter().map(|c| c.name.clone()).collect());
    let mut items = Vec::with_capacity(order_logical.len());
    for logical in &order_logical {
        let col = source
            .columns
            .iter()
            .find(|c| c.name == *logical)
            .ok_or_else(|| format!("missing key column '{logical}'"))?;
        items.push(OrderItem {
            col: col.name.clone(),
            base: col.ty.base,
            kind: read_kinds.get(&col.name).copied(),
            desc: false,
        });
    }
    Ok(items)
}

pub(crate) fn format_order_items(g: &SqlGen, items: &[OrderItem]) -> Result<Vec<String>, String> {
    let mut parts = Vec::with_capacity(items.len());
    for item in items {
        let expr = g.col_with_collate_kind(&item.col, item.base, None, item.kind)?;
        let dir = if item.desc { "DESC" } else { "ASC" };
        parts.push(format!("{expr} {dir} NULLS LAST"));
    }
    Ok(parts)
}

pub(crate) fn mint_ord_expr(g: &SqlGen, items: &[OrderItem]) -> Result<String, String> {
    if items.is_empty() {
        return Ok(format!("1 AS {ORD_COL}"));
    }
    let parts = format_order_items(g, items)?;
    Ok(format!(
        "ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL}",
        parts.join(", ")
    ))
}

pub(crate) fn forward_synthetic_cols(items: &[OrderItem]) -> Result<Vec<String>, String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for item in items {
        if item.col.starts_with(OK_PREFIX) && seen.insert(item.col.as_str()) {
            out.push(quote_sql_ident(&item.col)?);
        }
    }
    Ok(out)
}

pub(crate) fn join_select_extras(base: &str, extras: &[String]) -> String {
    if extras.is_empty() {
        base.to_owned()
    } else {
        format!("{base}, {}", extras.join(", "))
    }
}

pub(crate) fn preserve_order_cols(
    parent_order: &[OrderItem],
    needs_alias: impl Fn(&str) -> bool,
    next_ok: &mut usize,
) -> Result<(Vec<OrderItem>, Vec<String>), String> {
    let mut seen_synth = BTreeSet::new();
    let mut alias_map: BTreeMap<String, String> = BTreeMap::new();
    let mut extras = Vec::new();
    let mut out = Vec::with_capacity(parent_order.len());
    for item in parent_order {
        if item.col.starts_with(OK_PREFIX) {
            if seen_synth.insert(item.col.clone()) {
                extras.push(quote_sql_ident(&item.col)?);
            }
            out.push(item.clone());
        } else if needs_alias(&item.col) {
            let alias = if let Some(existing) = alias_map.get(&item.col) {
                existing.clone()
            } else {
                let a = format!("{OK_PREFIX}{}", *next_ok);
                *next_ok += 1;
                extras.push(format!(
                    "{} AS {}",
                    quote_sql_ident(&item.col)?,
                    quote_sql_ident(&a)?
                ));
                alias_map.insert(item.col.clone(), a.clone());
                a
            };
            out.push(OrderItem {
                col: alias,
                base: item.base,
                kind: item.kind,
                desc: item.desc,
            });
        } else {
            out.push(item.clone());
        }
    }
    Ok((out, extras))
}

pub(crate) fn rename_order_cols(
    parent_order: &[OrderItem],
    pairs: &[(String, String)],
) -> Result<(Vec<OrderItem>, Vec<String>), String> {
    let extras = forward_synthetic_cols(parent_order)?;
    let mut out = Vec::with_capacity(parent_order.len());
    for item in parent_order {
        if item.col.starts_with(OK_PREFIX) {
            out.push(item.clone());
        } else {
            let new_col = pairs
                .iter()
                .find(|(_, old_n)| *old_n == item.col)
                .map_or_else(|| item.col.clone(), |(new_n, _)| new_n.clone());
            out.push(OrderItem {
                col: new_col,
                base: item.base,
                kind: item.kind,
                desc: item.desc,
            });
        }
    }
    Ok((out, extras))
}

pub(crate) fn prepend_sort_order(
    ty: &TableTy,
    parent_kinds: &BTreeMap<String, PgColKind>,
    orders: &[Order],
    parent_order: &[OrderItem],
) -> Result<Vec<OrderItem>, String> {
    let mut combined = Vec::with_capacity(orders.len() + parent_order.len());
    let mut seen = BTreeSet::new();
    for ord in orders {
        let (name, desc) = match ord {
            Order::Asc(n) => (n.as_str(), false),
            Order::Desc(n) => (n.as_str(), true),
        };
        if !seen.insert(name.to_owned()) {
            continue;
        }
        let base = ty
            .fields
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.ty.base)
            .ok_or_else(|| format!("order column '{name}' missing"))?;
        combined.push(OrderItem {
            col: name.to_owned(),
            base,
            kind: parent_kinds.get(name).copied(),
            desc,
        });
    }
    for item in parent_order {
        if seen.insert(item.col.clone()) {
            combined.push(item.clone());
        }
    }
    Ok(combined)
}

#[cfg(test)]
mod tests {
    use crate::plan::{PlanAnalysis, analyze_program};
    use dana_core::frontend::check_source;
    use dana_core::host::lock::parse_lock;
    use dana_core::host::policy::parse_policy;

    fn analyze_pg_index_fixture() -> Result<PlanAnalysis, Box<dyn std::error::Error>> {
        let lock = parse_lock(
            br#"database Pg postgres
table "items" {
  row []
  order []
  id: integer []
  small_v: smallint []
  grp: text [trusted]
  opt_a: integer ? []
  opt_b: integer ? []
  key(.id)
}
"#,
        )?;
        let policy = parse_policy(br#"allow read db Pg "items" []"#)?;
        let src = r#"schema Item {
  id: Int
  small_v: Int
  grp: Text
  opt_a: Int?
  opt_b: Int?
  key(.id)
}
source items = db(Pg, "items") as Item
pipeline pk_lookup = items |> where(.id == 42)
pipeline pk_proj_lim = items |> where(.id == 42) |> select(.grp) |> limit(5)
pipeline ungrouped_agg = items |> where(.id > 10) |> summarize(n: count(), tot: sum(.small_v))
pipeline dedup_after_where = items |> where(.id > 10) |> dedupe_by(.grp)
pipeline safe_div = items |> where(.small_v != 0) |> derive(q: 100 / .small_v, neg: -.small_v)
pipeline nullable_eq = items |> where(.opt_a == .opt_b)
sink s1 = stdout from pk_lookup
sink s2 = stdout from pk_proj_lim
sink s3 = stdout from ungrouped_agg
sink s4 = stdout from dedup_after_where
sink s5 = stdout from safe_div
sink s6 = stdout from nullable_eq
"#;
        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
        Ok(analyze_program(&unit.program, Some(&lock)))
    }

    fn assert_dedup_and_fallible_groups(
        g4: &str,
        g5: &str,
        g6: &str,
    ) -> Result<(), Box<dyn std::error::Error>> {
        assert!(!g4.contains("AS MATERIALIZED"), "dedup_after_where: {g4}");
        let read_end = g4.find("), \"__dana$s").ok_or("missing read cte end")?;
        let read_cte = &g4[..read_end];
        assert!(
            !read_cte.contains("ROW_NUMBER()"),
            "base read must not have ROW_NUMBER: {read_cte}"
        );
        assert!(
            g4[read_end..].contains("ROW_NUMBER() OVER (ORDER BY \"id\" ASC NULLS LAST)"),
            "ROW_NUMBER must be emitted after Where: {g4}"
        );

        let read_end5 = g5.find("), \"__dana$s").ok_or("missing read cte end")?;
        assert!(
            !g5[..read_end5].contains("AS MATERIALIZED"),
            "base read must not be materialized: {g5}"
        );
        assert!(
            g5[read_end5..].contains("AS MATERIALIZED"),
            "where before fallible derive must be materialized: {g5}"
        );
        assert!(
            g5.contains("CAST((\"small_v\") AS BIGINT)"),
            "int2 arithmetic must cast to BIGINT: {g5}"
        );
        assert!(
            g5.contains("(-(CAST((\"small_v\") AS BIGINT)))"),
            "int2 neg must cast to BIGINT: {g5}"
        );

        assert!(
            g6.contains("IS NOT DISTINCT FROM"),
            "nullable-vs-nullable equality must keep IS NOT DISTINCT FROM: {g6}"
        );
        Ok(())
    }

    #[test]
    fn pg_index_pushdown_omits_row_number_materialized_and_read_bigint_cast()
    -> Result<(), Box<dyn std::error::Error>> {
        let plan = analyze_pg_index_fixture()?;
        assert_eq!(plan.groups.len(), 6);

        let g1 = &plan.groups[0].sql;
        assert!(!g1.contains("ROW_NUMBER()"), "pk_lookup: {g1}");
        assert!(!g1.contains("AS MATERIALIZED"), "pk_lookup: {g1}");
        assert!(!g1.contains("CAST(\"id\" AS BIGINT)"), "pk_lookup: {g1}");
        assert!(!g1.contains("IS NOT DISTINCT FROM"), "pk_lookup: {g1}");
        assert!(g1.contains("((\"id\") = ($1::bigint))"), "pk_lookup: {g1}");
        assert!(
            g1.ends_with("ORDER BY \"id\" ASC NULLS LAST"),
            "pk_lookup: {g1}"
        );

        let g2 = &plan.groups[1].sql;
        assert!(!g2.contains("ROW_NUMBER()"), "pk_proj_lim: {g2}");
        assert!(!g2.contains("AS MATERIALIZED"), "pk_proj_lim: {g2}");
        assert!(g2.contains("__dana$ok0"), "pk_proj_lim: {g2}");
        assert!(g2.contains("LIMIT $2::bigint"), "pk_proj_lim: {g2}");

        let g3 = &plan.groups[2].sql;
        assert!(!g3.contains("ROW_NUMBER()"), "ungrouped_agg: {g3}");
        assert!(!g3.contains("AS MATERIALIZED"), "ungrouped_agg: {g3}");
        assert!(!g3.contains("ORDER BY"), "ungrouped_agg: {g3}");
        assert!(
            g3.contains("SUM(CAST((\"small_v\") AS BIGINT))"),
            "ungrouped_agg: {g3}"
        );

        assert_dedup_and_fallible_groups(
            &plan.groups[3].sql,
            &plan.groups[4].sql,
            &plan.groups[5].sql,
        )
    }
}
