#![forbid(unsafe_code)]

use crate::db::{SqlDialect, SqlParam, quote_pg_table_ref, quote_sql_ident};
use crate::plan::SqlGroup;
use crate::plan::sql_agg::{compile_summarize, compile_window, select_quoted_cols};
use crate::plan::sql_expr::{DEDUP_ALIAS, ORD_COL, PgColKind, RN_COL, SqlGen};
use crate::plan::sql_order::{
    OrderItem, analyze_group_schedule, format_order_items, forward_synthetic_cols,
    join_select_extras, mint_ord_expr, prepend_sort_order, preserve_order_cols, read_order_items,
    rename_order_cols,
};
use crate::plan::window_post::WindowPostOp;
use dana_core::host::lock::{NativeType, SchemaLock};
use dana_core::ir::{Adapter, Base, Kind, Op, Program, ScalarTy};
use std::collections::{BTreeMap, BTreeSet};

pub struct SqlGroupSpec<'a> {
    pub program: &'a Program,
    pub root_step: usize,
    pub db_conn: &'a str,
    pub dialect: SqlDialect,
    pub lock: Option<&'a SchemaLock>,
    pub tables: &'a [(String, usize)],
    pub pushed_steps: &'a [usize],
    pub has_fallible: bool,
}

pub fn compile_sql_group(spec: &SqlGroupSpec<'_>) -> Result<SqlGroup, String> {
    let SqlGroupSpec {
        program,
        root_step,
        db_conn,
        dialect,
        lock,
        tables,
        pushed_steps,
        has_fallible,
    } = *spec;
    for &step in pushed_steps {
        for f in &program.plans[step].0.fields {
            if f.name.contains('$') {
                return Err(format!(
                    "logical column '{}' collides with internal SQL sentinel namespace",
                    f.name
                ));
            }
        }
    }

    let schedule = analyze_group_schedule(program, pushed_steps, root_step, dialect);
    let mut g = SqlGen::new(dialect);
    let mut ctes: Vec<String> = Vec::with_capacity(pushed_steps.len());
    let mut final_sql_cols: Vec<String> = Vec::new();
    let mut sql_col_tys: Vec<ScalarTy> = Vec::new();
    let mut post_ops: Vec<WindowPostOp> = Vec::new();
    let mut step_kinds: BTreeMap<usize, BTreeMap<String, PgColKind>> = BTreeMap::new();
    let mut step_has_ord: BTreeSet<usize> = BTreeSet::new();
    let mut step_order: BTreeMap<usize, Vec<OrderItem>> = BTreeMap::new();
    let mut next_ok = 0usize;

    for &step in pushed_steps {
        let plan = &program.plans[step];
        let is_root = step == root_step;
        let must_emit_ord = schedule.need_ord_out.contains(&step);
        let mut out_kinds: BTreeMap<String, PgColKind> = BTreeMap::new();
        let cte_body = match &plan.1 {
            Op::Read(src_idx, _) => {
                out_kinds = pg_read_col_kinds(dialect, program, *src_idx, lock);
                let body = compile_read(&g, program, *src_idx, &out_kinds, must_emit_ord)?;
                if must_emit_ord {
                    step_has_ord.insert(step);
                } else {
                    step_order.insert(step, read_order_items(program, *src_idx, &out_kinds)?);
                }
                body
            }
            Op::Where(j, pred) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                let cols = select_quoted_cols(&plan.0)?;
                let sp = g.compile_expr(pred)?;
                out_kinds = parent_kinds;
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    format!(
                        "SELECT {cols}, {ORD_COL} FROM {} WHERE ({sp})",
                        SqlGen::cte_name(*j)
                    )
                } else if must_emit_ord {
                    step_has_ord.insert(step);
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let ord_expr = mint_ord_expr(&g, p_ord)?;
                    format!(
                        "SELECT {cols}, {ord_expr} FROM {} WHERE ({sp})",
                        SqlGen::cte_name(*j)
                    )
                } else {
                    let p_ord = step_order.get(j).cloned().unwrap_or_default();
                    let extras = forward_synthetic_cols(&p_ord)?;
                    let sel = join_select_extras(&cols, &extras);
                    step_order.insert(step, p_ord);
                    format!("SELECT {sel} FROM {} WHERE ({sp})", SqlGen::cte_name(*j))
                }
            }
            Op::Select(j, _) | Op::Drop(j, _) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                for f in &plan.0.fields {
                    if let Some(&k) = parent_kinds.get(&f.name) {
                        out_kinds.insert(f.name.clone(), k);
                    }
                }
                let cols = select_quoted_cols(&plan.0)?;
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    format!("SELECT {cols}, {ORD_COL} FROM {}", SqlGen::cte_name(*j))
                } else if must_emit_ord {
                    step_has_ord.insert(step);
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let ord_expr = mint_ord_expr(&g, p_ord)?;
                    format!("SELECT {cols}, {ord_expr} FROM {}", SqlGen::cte_name(*j))
                } else {
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let keep: BTreeSet<&str> =
                        plan.0.fields.iter().map(|f| f.name.as_str()).collect();
                    let (out_ord, extras) =
                        preserve_order_cols(p_ord, |c| !keep.contains(c), &mut next_ok)?;
                    let sel = join_select_extras(&cols, &extras);
                    step_order.insert(step, out_ord);
                    format!("SELECT {sel} FROM {}", SqlGen::cte_name(*j))
                }
            }
            Op::Rename(j, pairs) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                let mut proj = Vec::with_capacity(plan.0.fields.len());
                for f in &plan.0.fields {
                    let old_name = pairs
                        .iter()
                        .find(|(new_n, _)| *new_n == f.name)
                        .map_or(f.name.as_str(), |(_, old_n)| old_n.as_str());
                    if let Some(&k) = parent_kinds.get(old_name) {
                        out_kinds.insert(f.name.clone(), k);
                    }
                    let q_old = quote_sql_ident(old_name)?;
                    let q_new = quote_sql_ident(&f.name)?;
                    if old_name == f.name {
                        proj.push(q_new);
                    } else {
                        proj.push(format!("{q_old} AS {q_new}"));
                    }
                }
                let proj_sql = proj.join(", ");
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    format!("SELECT {proj_sql}, {ORD_COL} FROM {}", SqlGen::cte_name(*j))
                } else if must_emit_ord {
                    step_has_ord.insert(step);
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let ord_expr = mint_ord_expr(&g, p_ord)?;
                    format!(
                        "SELECT {proj_sql}, {ord_expr} FROM {}",
                        SqlGen::cte_name(*j)
                    )
                } else {
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let (out_ord, extras) = rename_order_cols(p_ord, pairs)?;
                    let sel = join_select_extras(&proj_sql, &extras);
                    step_order.insert(step, out_ord);
                    format!("SELECT {sel} FROM {}", SqlGen::cte_name(*j))
                }
            }
            Op::Derive(j, assigns) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                let mut proj = Vec::with_capacity(plan.0.fields.len());
                for f in &plan.0.fields {
                    let q = quote_sql_ident(&f.name)?;
                    if let Some((_, expr)) = assigns.iter().find(|(n, _)| *n == f.name) {
                        let se = g.compile_expr(expr)?;
                        proj.push(format!("({se}) AS {q}"));
                    } else {
                        if let Some(&k) = parent_kinds.get(&f.name) {
                            out_kinds.insert(f.name.clone(), k);
                        }
                        proj.push(q);
                    }
                }
                let proj_sql = proj.join(", ");
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    format!("SELECT {proj_sql}, {ORD_COL} FROM {}", SqlGen::cte_name(*j))
                } else if must_emit_ord {
                    step_has_ord.insert(step);
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let ord_expr = mint_ord_expr(&g, p_ord)?;
                    format!(
                        "SELECT {proj_sql}, {ord_expr} FROM {}",
                        SqlGen::cte_name(*j)
                    )
                } else {
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let overwritten: BTreeSet<&str> =
                        assigns.iter().map(|(n, _)| n.as_str()).collect();
                    let (out_ord, extras) =
                        preserve_order_cols(p_ord, |c| overwritten.contains(c), &mut next_ok)?;
                    let sel = join_select_extras(&proj_sql, &extras);
                    step_order.insert(step, out_ord);
                    format!("SELECT {sel} FROM {}", SqlGen::cte_name(*j))
                }
            }
            Op::Sort(j, orders) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                let cols = select_quoted_cols(&plan.0)?;
                out_kinds = parent_kinds.clone();
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    let mut parts = g.format_orders(&program.plans[*j].0, orders)?;
                    parts.push(format!("{ORD_COL} ASC"));
                    format!(
                        "SELECT {cols}, ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL} FROM {}",
                        parts.join(", "),
                        SqlGen::cte_name(*j)
                    )
                } else {
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let combined =
                        prepend_sort_order(&program.plans[*j].0, &parent_kinds, orders, p_ord)?;
                    if must_emit_ord {
                        step_has_ord.insert(step);
                        let ord_expr = mint_ord_expr(&g, &combined)?;
                        format!("SELECT {cols}, {ord_expr} FROM {}", SqlGen::cte_name(*j))
                    } else {
                        let extras = forward_synthetic_cols(&combined)?;
                        let sel = join_select_extras(&cols, &extras);
                        step_order.insert(step, combined);
                        format!("SELECT {sel} FROM {}", SqlGen::cte_name(*j))
                    }
                }
            }
            Op::Limit(j, n_val) => {
                out_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                let cols = select_quoted_cols(&plan.0)?;
                let lim_i64 = i64::try_from(*n_val).map_err(|_| "limit overflow".to_owned())?;
                let lim_param = g.bind(SqlParam::Int(lim_i64), ScalarTy::required(Base::Int), true);
                if step_has_ord.contains(j) {
                    step_has_ord.insert(step);
                    format!(
                        "SELECT {cols}, {ORD_COL} FROM {} ORDER BY {ORD_COL} ASC LIMIT {lim_param}",
                        SqlGen::cte_name(*j)
                    )
                } else if must_emit_ord {
                    step_has_ord.insert(step);
                    let p_ord = step_order.get(j).map_or(&[][..], Vec::as_slice);
                    let ord_expr = mint_ord_expr(&g, p_ord)?;
                    if p_ord.is_empty() {
                        format!(
                            "SELECT {cols}, {ord_expr} FROM {} LIMIT {lim_param}",
                            SqlGen::cte_name(*j)
                        )
                    } else {
                        let ord_sql = format_order_items(&g, p_ord)?.join(", ");
                        format!(
                            "SELECT {cols}, {ord_expr} FROM {} ORDER BY {ord_sql} LIMIT {lim_param}",
                            SqlGen::cte_name(*j)
                        )
                    }
                } else {
                    let p_ord = step_order.get(j).cloned().unwrap_or_default();
                    let extras = forward_synthetic_cols(&p_ord)?;
                    let sel = join_select_extras(&cols, &extras);
                    let body = if p_ord.is_empty() {
                        format!(
                            "SELECT {sel} FROM {} LIMIT {lim_param}",
                            SqlGen::cte_name(*j)
                        )
                    } else {
                        let ord_sql = format_order_items(&g, &p_ord)?.join(", ");
                        format!(
                            "SELECT {sel} FROM {} ORDER BY {ord_sql} LIMIT {lim_param}",
                            SqlGen::cte_name(*j)
                        )
                    };
                    step_order.insert(step, p_ord);
                    body
                }
            }
            Op::Distinct(j) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                let cols = select_quoted_cols(&plan.0)?;
                let part_exprs: Vec<String> = plan
                    .0
                    .fields
                    .iter()
                    .map(|f| g.col_with_collate(&f.name, f.ty.base, None))
                    .collect::<Result<Vec<_>, _>>()?;
                out_kinds = parent_kinds;
                step_has_ord.insert(step);
                format!(
                    "SELECT {cols}, {ORD_COL} FROM (\
                     SELECT {cols}, {ORD_COL}, \
                     ROW_NUMBER() OVER (PARTITION BY {} ORDER BY {ORD_COL} ASC) AS {RN_COL} \
                     FROM {}) {DEDUP_ALIAS} WHERE {RN_COL} = 1",
                    part_exprs.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Dedupe(j, key_cols) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                let cols = select_quoted_cols(&plan.0)?;
                let part_exprs: Vec<String> = key_cols
                    .iter()
                    .map(|k| {
                        let base = plan
                            .0
                            .fields
                            .iter()
                            .find(|f| f.name == *k)
                            .map(|f| f.ty.base)
                            .ok_or_else(|| format!("missing dedupe column '{k}'"))?;
                        g.col_with_collate(k, base, None)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                out_kinds = parent_kinds;
                step_has_ord.insert(step);
                format!(
                    "SELECT {cols}, {ORD_COL} FROM (\
                     SELECT {cols}, {ORD_COL}, \
                     ROW_NUMBER() OVER (PARTITION BY {} ORDER BY {ORD_COL} ASC) AS {RN_COL} \
                     FROM {}) {DEDUP_ALIAS} WHERE {RN_COL} = 1",
                    part_exprs.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Join(kind, a, b, keys) => {
                let left_kinds = step_kinds.get(a).cloned().unwrap_or_default();
                let right_kinds = step_kinds.get(b).cloned().unwrap_or_default();
                out_kinds = join_output_kinds(program, *kind, *b, keys, &left_kinds, &right_kinds);
                step_has_ord.insert(step);
                compile_join(
                    &g,
                    &JoinCompileCtx {
                        program,
                        kind: *kind,
                        a: *a,
                        b: *b,
                        keys,
                        left_kinds: &left_kinds,
                        right_kinds: &right_kinds,
                    },
                )?
            }
            Op::Summarize(j, keys, aggs) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                for k in keys {
                    if let Some(&kind) = parent_kinds.get(k) {
                        out_kinds.insert(k.clone(), kind);
                    }
                }
                let emit_ord = !keys.is_empty() || must_emit_ord;
                let (body, sum_sql_cols, sum_sql_tys, sum_post) = compile_summarize(
                    &mut g,
                    &program.plans[*j].0,
                    &plan.0,
                    *j,
                    keys,
                    aggs,
                    emit_ord,
                )?;
                if !sum_post.is_empty() {
                    if !is_root {
                        return Err("summarize post-processing step must be group root".to_owned());
                    }
                    final_sql_cols = sum_sql_cols;
                    sql_col_tys = sum_sql_tys;
                    post_ops = sum_post;
                }
                if emit_ord {
                    step_has_ord.insert(step);
                } else {
                    step_order.insert(step, Vec::new());
                }
                body
            }
            Op::Window(j, parts, orders, wins) => {
                let parent_kinds = step_kinds.get(j).cloned().unwrap_or_default();
                g.set_pg_col_kinds(parent_kinds.clone());
                out_kinds = parent_kinds;
                let (body, win_sql_cols, win_sql_tys, win_post) = compile_window(
                    &mut g,
                    &program.plans[*j].0,
                    &plan.0,
                    *j,
                    parts,
                    orders,
                    wins,
                )?;
                if !win_post.is_empty() {
                    if !is_root {
                        return Err("window post-processing step must be group root".to_owned());
                    }
                    final_sql_cols = win_sql_cols;
                    sql_col_tys = win_sql_tys;
                    post_ops = win_post;
                }
                step_has_ord.insert(step);
                body
            }
            _ => return Err("unsupported operator in SQL group".to_owned()),
        };

        step_kinds.insert(step, out_kinds);
        let mat_kw = if schedule.needs_materialize.contains(&step) {
            "AS MATERIALIZED "
        } else {
            "AS "
        };
        ctes.push(format!("{} {mat_kw}({cte_body})", SqlGen::cte_name(step)));
    }

    let root_ty = &program.plans[root_step].0;
    let out_col_tys: Vec<ScalarTy> = root_ty.fields.iter().map(|f| f.ty).collect();
    if final_sql_cols.is_empty() {
        final_sql_cols = root_ty
            .fields
            .iter()
            .map(|f| quote_sql_ident(&f.name))
            .collect::<Result<Vec<_>, _>>()?;
        sql_col_tys = out_col_tys.clone();
    }

    let sql = if step_has_ord.contains(&root_step) {
        format!(
            "WITH {} SELECT {} FROM {} ORDER BY {ORD_COL} ASC",
            ctes.join(", "),
            final_sql_cols.join(", "),
            SqlGen::cte_name(root_step)
        )
    } else {
        let root_ord = step_order.get(&root_step).map_or(&[][..], Vec::as_slice);
        if root_ord.is_empty() {
            format!(
                "WITH {} SELECT {} FROM {}",
                ctes.join(", "),
                final_sql_cols.join(", "),
                SqlGen::cte_name(root_step)
            )
        } else {
            let ord_sql = format_order_items(&g, root_ord)?.join(", ");
            format!(
                "WITH {} SELECT {} FROM {} ORDER BY {ord_sql}",
                ctes.join(", "),
                final_sql_cols.join(", "),
                SqlGen::cte_name(root_step)
            )
        }
    };

    Ok(SqlGroup {
        root_step,
        db_conn: db_conn.to_owned(),
        dialect,
        tables: tables.to_vec(),
        pushed_steps: pushed_steps.to_vec(),
        sql,
        params: g.params,
        sql_col_tys,
        out_col_tys,
        post_ops,
        has_fallible,
    })
}

fn pg_read_col_kinds(
    dialect: SqlDialect,
    program: &Program,
    src_idx: usize,
    lock: Option<&SchemaLock>,
) -> BTreeMap<String, PgColKind> {
    let mut kinds = BTreeMap::new();
    if dialect != SqlDialect::Postgres {
        return kinds;
    }
    let Some(lock) = lock else {
        return kinds;
    };
    let source = &program.sources[src_idx];
    let Adapter::Db(conn, table) = &source.ty.0 else {
        return kinds;
    };
    let Some(entry) = lock.lookup_db(conn, table) else {
        return kinds;
    };
    for col in &source.columns {
        if let Some(col_lock) = entry.col(&col.raw) {
            match col_lock.native_type {
                NativeType::Uuid => {
                    kinds.insert(col.name.clone(), PgColKind::Uuid);
                }
                NativeType::Timestamp | NativeType::TimestampSized(_) => {
                    kinds.insert(col.name.clone(), PgColKind::NaiveTimestamp);
                }
                _ => {}
            }
        }
    }
    kinds
}

fn join_output_kinds(
    program: &Program,
    kind: Kind,
    b: usize,
    keys: &[String],
    left_kinds: &BTreeMap<String, PgColKind>,
    right_kinds: &BTreeMap<String, PgColKind>,
) -> BTreeMap<String, PgColKind> {
    let mut out = left_kinds.clone();
    if matches!(kind, Kind::Semi | Kind::Anti) {
        return out;
    }
    for f in &program.plans[b].0.fields {
        if !keys.contains(&f.name)
            && let Some(&k) = right_kinds.get(&f.name)
        {
            out.insert(f.name.clone(), k);
        }
    }
    out
}

fn compile_read(
    g: &SqlGen,
    program: &Program,
    src_idx: usize,
    read_kinds: &BTreeMap<String, PgColKind>,
    emit_ord: bool,
) -> Result<String, String> {
    let source = &program.sources[src_idx];
    let Adapter::Db(_, table) = &source.ty.0 else {
        return Err("non-DB source in compile_read".to_owned());
    };
    let quoted_table = match g.dialect {
        SqlDialect::Sqlite => quote_sql_ident(table)?,
        SqlDialect::Postgres => quote_pg_table_ref(table)?,
    };
    let mut select_parts = Vec::with_capacity(source.columns.len());
    for col in &source.columns {
        let raw_q = quote_sql_ident(&col.raw)?;
        let log_q = quote_sql_ident(&col.name)?;
        if g.dialect == SqlDialect::Postgres && col.ty.base == Base::Float {
            select_parts.push(format!("CAST({raw_q} AS DOUBLE PRECISION) AS {log_q}"));
        } else if col.raw == col.name {
            select_parts.push(raw_q);
        } else {
            select_parts.push(format!("{raw_q} AS {log_q}"));
        }
    }

    if !emit_ord {
        return Ok(format!(
            "SELECT {} FROM {quoted_table}",
            select_parts.join(", ")
        ));
    }

    let order_logical = source
        .keys
        .first()
        .cloned()
        .unwrap_or_else(|| source.columns.iter().map(|c| c.name.clone()).collect());
    let mut order_parts = Vec::with_capacity(order_logical.len());
    for logical in &order_logical {
        let col = source
            .columns
            .iter()
            .find(|c| c.name == *logical)
            .ok_or_else(|| format!("missing key column '{logical}'"))?;
        let raw_expr = g.col_with_collate_kind(
            &col.raw,
            col.ty.base,
            None,
            read_kinds.get(&col.name).copied(),
        )?;
        order_parts.push(format!("{raw_expr} ASC NULLS LAST"));
    }

    Ok(format!(
        "SELECT {}, ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL} FROM {quoted_table}",
        select_parts.join(", "),
        order_parts.join(", ")
    ))
}

struct JoinCompileCtx<'a> {
    program: &'a Program,
    kind: Kind,
    a: usize,
    b: usize,
    keys: &'a [String],
    left_kinds: &'a BTreeMap<String, PgColKind>,
    right_kinds: &'a BTreeMap<String, PgColKind>,
}

fn compile_join(g: &SqlGen, ctx: &JoinCompileCtx<'_>) -> Result<String, String> {
    let JoinCompileCtx {
        program,
        kind,
        a,
        b,
        keys,
        left_kinds,
        right_kinds,
    } = *ctx;
    let left_ty = &program.plans[a].0;
    let right_ty = &program.plans[b].0;
    let left_cte = SqlGen::cte_name(a);
    let right_cte = SqlGen::cte_name(b);

    let mut cond_parts = Vec::with_capacity(keys.len());
    for k in keys {
        let base = left_ty
            .fields
            .iter()
            .find(|f| f.name == *k)
            .map(|f| f.ty.base)
            .ok_or_else(|| format!("missing join key '{k}'"))?;
        let lk = left_kinds.get(k).copied();
        let rk = right_kinds.get(k).copied();
        let (l_expr, r_expr) = if g.dialect == SqlDialect::Postgres && lk != rk {
            let qk = quote_sql_ident(k)?;
            let format_side = |alias: &str, sk: Option<PgColKind>| match sk {
                Some(PgColKind::Uuid) => format!("CAST({alias}.{qk} AS TEXT) {}", g.collate()),
                Some(PgColKind::NaiveTimestamp) => format!("({alias}.{qk} AT TIME ZONE 'UTC')"),
                None if base == Base::Text => format!("{alias}.{qk} {}", g.collate()),
                None => format!("{alias}.{qk}"),
            };
            (format_side("l", lk), format_side("r", rk))
        } else {
            (
                g.col_with_collate_kind(k, base, Some("l"), lk)?,
                g.col_with_collate_kind(k, base, Some("r"), rk)?,
            )
        };
        cond_parts.push(format!("({l_expr} = {r_expr})"));
    }
    let cond = cond_parts.join(" AND ");

    let left_cols: Vec<String> = left_ty
        .fields
        .iter()
        .map(|f| {
            let q = quote_sql_ident(&f.name)?;
            Ok(format!("l.{q} AS {q}"))
        })
        .collect::<Result<Vec<_>, String>>()?;

    match kind {
        Kind::Semi => Ok(format!(
            "SELECT {}, l.{ORD_COL} FROM {left_cte} l \
             WHERE EXISTS (SELECT 1 FROM {right_cte} r WHERE {cond})",
            left_cols.join(", ")
        )),
        Kind::Anti => Ok(format!(
            "SELECT {}, l.{ORD_COL} FROM {left_cte} l \
             WHERE NOT EXISTS (SELECT 1 FROM {right_cte} r WHERE {cond})",
            left_cols.join(", ")
        )),
        _ => {
            let join_kw = if kind.outer() {
                "LEFT JOIN"
            } else {
                "INNER JOIN"
            };
            let mut all_cols = left_cols;
            for f in &right_ty.fields {
                if !keys.contains(&f.name) {
                    let q = quote_sql_ident(&f.name)?;
                    all_cols.push(format!("r.{q} AS {q}"));
                }
            }
            Ok(format!(
                "SELECT {}, ROW_NUMBER() OVER (ORDER BY l.{ORD_COL} ASC, r.{ORD_COL} ASC NULLS LAST) AS {ORD_COL} \
                 FROM {left_cte} l {join_kw} {right_cte} r ON {cond}",
                all_cols.join(", ")
            ))
        }
    }
}
