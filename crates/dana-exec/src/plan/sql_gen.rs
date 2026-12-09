#![forbid(unsafe_code)]

use crate::db::{SqlDialect, SqlParam, quote_pg_table_ref, quote_sql_ident};
use crate::plan::SqlGroup;
use crate::plan::sql_expr::{DEDUP_ALIAS, ORD_COL, RN_COL, SqlGen};
use crate::plan::window_post::{INT_SPLIT_RADIX, WindowPostOp};
use dana_core::ir::{Adapter, Agg, Base, Kind, Op, Order, Program, ScalarTy, TableTy, Win};
use std::fmt::Write as _;

pub fn compile_sql_group(
    program: &Program,
    root_step: usize,
    db_conn: &str,
    dialect: SqlDialect,
    tables: &[(String, usize)],
    pushed_steps: &[usize],
    materialize_ctes: bool,
) -> Result<SqlGroup, String> {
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

    let mut g = SqlGen::new(dialect);
    let mut ctes: Vec<String> = Vec::with_capacity(pushed_steps.len());
    let mut final_sql_cols: Vec<String> = Vec::new();
    let mut sql_col_tys: Vec<ScalarTy> = Vec::new();
    let mut post_ops: Vec<WindowPostOp> = Vec::new();

    for &step in pushed_steps {
        let plan = &program.plans[step];
        let is_root = step == root_step;
        let cte_body = match &plan.1 {
            Op::Read(src_idx, _) => compile_read(&g, program, *src_idx)?,
            Op::Where(j, pred) => {
                let cols = select_quoted_cols(&plan.0)?;
                let sp = g.compile_expr(pred)?;
                format!(
                    "SELECT {cols}, {ORD_COL} FROM {} WHERE ({sp})",
                    SqlGen::cte_name(*j)
                )
            }
            Op::Select(j, _) | Op::Drop(j, _) => {
                let cols = select_quoted_cols(&plan.0)?;
                format!("SELECT {cols}, {ORD_COL} FROM {}", SqlGen::cte_name(*j))
            }
            Op::Rename(j, pairs) => {
                let mut proj = Vec::with_capacity(plan.0.fields.len());
                for f in &plan.0.fields {
                    let old_name = pairs
                        .iter()
                        .find(|(new_n, _)| *new_n == f.name)
                        .map_or(f.name.as_str(), |(_, old_n)| old_n.as_str());
                    let q_old = quote_sql_ident(old_name)?;
                    let q_new = quote_sql_ident(&f.name)?;
                    if old_name == f.name {
                        proj.push(q_new);
                    } else {
                        proj.push(format!("{q_old} AS {q_new}"));
                    }
                }
                format!(
                    "SELECT {}, {ORD_COL} FROM {}",
                    proj.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Derive(j, assigns) => {
                let mut proj = Vec::with_capacity(plan.0.fields.len());
                for f in &plan.0.fields {
                    let q = quote_sql_ident(&f.name)?;
                    if let Some((_, expr)) = assigns.iter().find(|(n, _)| *n == f.name) {
                        let se = g.compile_expr(expr)?;
                        proj.push(format!("({se}) AS {q}"));
                    } else {
                        proj.push(q);
                    }
                }
                format!(
                    "SELECT {}, {ORD_COL} FROM {}",
                    proj.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Sort(j, orders) => {
                let cols = select_quoted_cols(&plan.0)?;
                let mut parts = g.format_orders(&program.plans[*j].0, orders)?;
                parts.push(format!("{ORD_COL} ASC"));
                format!(
                    "SELECT {cols}, ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL} FROM {}",
                    parts.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Limit(j, n_val) => {
                let cols = select_quoted_cols(&plan.0)?;
                let lim_i64 = i64::try_from(*n_val).map_err(|_| "limit overflow".to_owned())?;
                let lim_param = g.bind(SqlParam::Int(lim_i64), ScalarTy::required(Base::Int), true);
                format!(
                    "SELECT {cols}, {ORD_COL} FROM {} ORDER BY {ORD_COL} ASC LIMIT {lim_param}",
                    SqlGen::cte_name(*j)
                )
            }
            Op::Distinct(j) => {
                let cols = select_quoted_cols(&plan.0)?;
                let part_exprs: Vec<String> = plan
                    .0
                    .fields
                    .iter()
                    .map(|f| g.col_with_collate(&f.name, f.ty.base, None))
                    .collect::<Result<Vec<_>, _>>()?;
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
                format!(
                    "SELECT {cols}, {ORD_COL} FROM (\
                     SELECT {cols}, {ORD_COL}, \
                     ROW_NUMBER() OVER (PARTITION BY {} ORDER BY {ORD_COL} ASC) AS {RN_COL} \
                     FROM {}) {DEDUP_ALIAS} WHERE {RN_COL} = 1",
                    part_exprs.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Join(kind, a, b, keys) => compile_join(&g, program, *kind, *a, *b, keys)?,
            Op::Summarize(j, keys, aggs) => {
                let (body, sum_sql_cols, sum_sql_tys, sum_post) =
                    compile_summarize(&mut g, &program.plans[*j].0, &plan.0, *j, keys, aggs)?;
                if !sum_post.is_empty() {
                    if !is_root {
                        return Err("summarize post-processing step must be group root".to_owned());
                    }
                    final_sql_cols = sum_sql_cols;
                    sql_col_tys = sum_sql_tys;
                    post_ops = sum_post;
                }
                body
            }
            Op::Window(j, parts, orders, wins) => {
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
                body
            }
            _ => return Err("unsupported operator in SQL group".to_owned()),
        };

        let mat_kw = if materialize_ctes && !is_root {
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

    let sql = format!(
        "WITH {} SELECT {} FROM {} ORDER BY {ORD_COL} ASC",
        ctes.join(", "),
        final_sql_cols.join(", "),
        SqlGen::cte_name(root_step)
    );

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
    })
}

fn select_quoted_cols(ty: &TableTy) -> Result<String, String> {
    let cols: Vec<String> = ty
        .fields
        .iter()
        .map(|f| quote_sql_ident(&f.name))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(cols.join(", "))
}

fn compile_read(g: &SqlGen, program: &Program, src_idx: usize) -> Result<String, String> {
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
        if g.dialect == SqlDialect::Postgres && col.ty.base == Base::Int {
            select_parts.push(format!("CAST({raw_q} AS BIGINT) AS {log_q}"));
        } else if g.dialect == SqlDialect::Postgres && col.ty.base == Base::Float {
            select_parts.push(format!("CAST({raw_q} AS DOUBLE PRECISION) AS {log_q}"));
        } else if col.raw == col.name {
            select_parts.push(raw_q);
        } else {
            select_parts.push(format!("{raw_q} AS {log_q}"));
        }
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
        let raw_expr = g.col_with_collate(&col.raw, col.ty.base, None)?;
        order_parts.push(format!("{raw_expr} ASC NULLS LAST"));
    }

    Ok(format!(
        "SELECT {}, ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL} FROM {quoted_table}",
        select_parts.join(", "),
        order_parts.join(", ")
    ))
}

fn compile_join(
    g: &SqlGen,
    program: &Program,
    kind: Kind,
    a: usize,
    b: usize,
    keys: &[String],
) -> Result<String, String> {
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
        let l_expr = g.col_with_collate(k, base, Some("l"))?;
        let r_expr = g.col_with_collate(k, base, Some("r"))?;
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

type PostCompileOut = (String, Vec<String>, Vec<ScalarTy>, Vec<WindowPostOp>);

fn compile_summarize(
    g: &mut SqlGen,
    in_ty: &TableTy,
    out_ty: &TableTy,
    j: usize,
    keys: &[String],
    aggs: &[(String, Agg)],
) -> Result<PostCompileOut, String> {
    let has_sqlite_split_sum = g.dialect == SqlDialect::Sqlite
        && aggs
            .iter()
            .any(|(_, a)| matches!(a, Agg::Sum(e) if e.ty.base == Base::Int));

    let mut select_parts = Vec::with_capacity(keys.len() + aggs.len() * 2 + 1);
    let mut group_parts = Vec::with_capacity(keys.len());
    let mut final_cols = Vec::new();
    let mut sql_tys = Vec::new();
    let mut post_ops = Vec::new();

    for (ki, k) in keys.iter().enumerate() {
        let base = in_ty
            .fields
            .iter()
            .find(|f| f.name == *k)
            .map(|f| f.ty.base)
            .ok_or_else(|| format!("missing group key '{k}'"))?;
        let q = quote_sql_ident(k)?;
        let grp_expr = g.col_with_collate(k, base, None)?;
        if base == Base::Text {
            select_parts.push(format!("{grp_expr} AS {q}"));
        } else {
            select_parts.push(q.clone());
        }
        group_parts.push(grp_expr);
        if has_sqlite_split_sum {
            let sql_idx = final_cols.len();
            final_cols.push(q);
            sql_tys.push(out_ty.fields[ki].ty);
            post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
        }
    }

    for (ai, (name, agg)) in aggs.iter().enumerate() {
        let q = quote_sql_ident(name)?;
        let out_field_ty = out_ty.fields[keys.len() + ai].ty;
        if has_sqlite_split_sum && matches!(agg, Agg::Sum(e) if e.ty.base == Base::Int) {
            let arg_alias = format!("\"__dana$arg_{ai}\"");
            let hi_alias = format!("\"__dana$sum_hi_{ai}\"");
            let lo_alias = format!("\"__dana$sum_lo_{ai}\"");
            let hi_idx = final_cols.len();
            let lo_idx = hi_idx + 1;
            select_parts.push(format!(
                "COALESCE(SUM({arg_alias} / {INT_SPLIT_RADIX}), 0) AS {hi_alias}"
            ));
            select_parts.push(format!(
                "COALESCE(SUM({arg_alias} % {INT_SPLIT_RADIX}), 0) AS {lo_alias}"
            ));
            final_cols.push(hi_alias);
            sql_tys.push(ScalarTy::required(Base::Int));
            final_cols.push(lo_alias);
            sql_tys.push(ScalarTy::required(Base::Int));
            post_ops.push(WindowPostOp::SumIntSplit {
                hi_col: hi_idx,
                lo_col: lo_idx,
            });
            continue;
        }
        let expr_sql = match agg {
            Agg::Count => "COUNT(*)".to_owned(),
            Agg::CountDistinct(e) => {
                let se = g.expr_with_collate(e)?;
                format!("COUNT(DISTINCT {se})")
            }
            Agg::CountIf(e) => {
                let se = g.compile_expr(e)?;
                format!("COALESCE(SUM(CASE WHEN ({se}) THEN 1 ELSE 0 END), 0)")
            }
            Agg::Sum(e) => {
                let se = g.compile_expr(e)?;
                match (g.dialect, e.ty.base) {
                    (SqlDialect::Postgres, Base::Int) => {
                        format!("CAST(COALESCE(SUM({se}), 0) AS BIGINT)")
                    }
                    (SqlDialect::Postgres, Base::Decimal) => {
                        format!("COALESCE(SUM({se}), 0::numeric)")
                    }
                    _ => format!("COALESCE(SUM({se}), 0)"),
                }
            }
            Agg::Min(e) => {
                let se = g.expr_with_collate(e)?;
                if g.dialect == SqlDialect::Postgres && e.ty.base == Base::Bool {
                    format!("BOOL_AND({se})")
                } else {
                    format!("MIN({se})")
                }
            }
            Agg::Max(e) => {
                let se = g.expr_with_collate(e)?;
                if g.dialect == SqlDialect::Postgres && e.ty.base == Base::Bool {
                    format!("BOOL_OR({se})")
                } else {
                    format!("MAX({se})")
                }
            }
            _ => return Err("unsupported aggregate in SQL summarize".to_owned()),
        };
        select_parts.push(format!("{expr_sql} AS {q}"));
        if has_sqlite_split_sum {
            let sql_idx = final_cols.len();
            final_cols.push(q);
            sql_tys.push(out_field_ty);
            post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
        }
    }

    let from_clause = if has_sqlite_split_sum {
        let mut inner_extras = Vec::new();
        for (ai, (_, agg)) in aggs.iter().enumerate() {
            if let Agg::Sum(e) = agg
                && e.ty.base == Base::Int
            {
                let se = g.compile_expr(e)?;
                inner_extras.push(format!("({se}) AS \"__dana$arg_{ai}\""));
            }
        }
        let in_cols = select_quoted_cols(in_ty)?;
        format!(
            "(SELECT {in_cols}, {ORD_COL}, {} FROM {}) \"__dana$agg_in\"",
            inner_extras.join(", "),
            SqlGen::cte_name(j)
        )
    } else {
        SqlGen::cte_name(j)
    };

    let body = if group_parts.is_empty() {
        select_parts.push(format!("1 AS {ORD_COL}"));
        format!("SELECT {} FROM {from_clause}", select_parts.join(", "))
    } else {
        select_parts.push(format!(
            "ROW_NUMBER() OVER (ORDER BY MIN({ORD_COL}) ASC) AS {ORD_COL}"
        ));
        format!(
            "SELECT {} FROM {from_clause} GROUP BY {}",
            select_parts.join(", "),
            group_parts.join(", ")
        )
    };
    Ok((body, final_cols, sql_tys, post_ops))
}

fn compile_window(
    g: &mut SqlGen,
    in_ty: &TableTy,
    out_ty: &TableTy,
    j: usize,
    parts: &[String],
    orders: &[Order],
    wins: &[(String, Win)],
) -> Result<PostCompileOut, String> {
    let mut part_exprs = Vec::with_capacity(parts.len());
    for p in parts {
        let base = in_ty
            .fields
            .iter()
            .find(|f| f.name == *p)
            .map(|f| f.ty.base)
            .ok_or_else(|| format!("missing window partition column '{p}'"))?;
        part_exprs.push(g.col_with_collate(p, base, None)?);
    }
    let part_clause = if part_exprs.is_empty() {
        String::new()
    } else {
        format!("PARTITION BY {} ", part_exprs.join(", "))
    };
    let peer_ord = g.format_orders(in_ty, orders)?.join(", ");
    let stable_ord = format!("{peer_ord}, {ORD_COL} ASC");

    let has_rolling_mean = wins.iter().any(|(_, w)| matches!(w, Win::RollingMean(..)));
    let has_sqlite_rm = g.dialect == SqlDialect::Sqlite && has_rolling_mean;

    let mut select_parts = Vec::with_capacity(in_ty.fields.len() + wins.len() * 3 + 1);
    let mut final_cols = Vec::new();
    let mut sql_tys = Vec::new();
    let mut post_ops = Vec::new();

    for f in &in_ty.fields {
        let q = quote_sql_ident(&f.name)?;
        select_parts.push(q.clone());
        if has_rolling_mean {
            let sql_idx = final_cols.len();
            final_cols.push(q);
            sql_tys.push(f.ty);
            post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
        }
    }

    for (wi, (w_name, w)) in wins.iter().enumerate() {
        let q = quote_sql_ident(w_name)?;
        let out_field_ty = out_ty.fields[in_ty.fields.len() + wi].ty;
        match w {
            Win::RowNumber => {
                select_parts.push(format!(
                    "ROW_NUMBER() OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::Rank => {
                select_parts.push(format!(
                    "RANK() OVER ({part_clause}ORDER BY {peer_ord}) AS {q}"
                ));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::Lag(e) => {
                let se = g.compile_expr(e)?;
                select_parts.push(format!(
                    "LAG(({se}), 1) OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::Lead(e) => {
                let se = g.compile_expr(e)?;
                select_parts.push(format!(
                    "LEAD(({se}), 1) OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::RunningSum(e) => {
                let se = g.compile_expr(e)?;
                let sum_over = format!(
                    "SUM({se}) OVER ({part_clause}ORDER BY {stable_ord} ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
                );
                let expr_sql = match (g.dialect, e.ty.base) {
                    (SqlDialect::Postgres, Base::Int) => {
                        format!("CAST(COALESCE({sum_over}, 0) AS BIGINT)")
                    }
                    (SqlDialect::Postgres, Base::Decimal) => {
                        format!("COALESCE({sum_over}, 0::numeric)")
                    }
                    _ => format!("COALESCE({sum_over}, 0)"),
                };
                select_parts.push(format!("{expr_sql} AS {q}"));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::RollingMean(e, n) => {
                let mut frame = String::new();
                if *n == 1 {
                    frame.push_str("ROWS BETWEEN CURRENT ROW AND CURRENT ROW");
                } else {
                    let _ = write!(frame, "ROWS BETWEEN {} PRECEDING AND CURRENT ROW", n - 1);
                }
                match g.dialect {
                    SqlDialect::Sqlite => {
                        let arg_alias = format!("\"__dana$arg_{wi}\"");
                        let hi_alias = format!("\"__dana$rm_hi_{wi}\"");
                        let lo_alias = format!("\"__dana$rm_lo_{wi}\"");
                        let cnt_alias = format!("\"__dana$rm_cnt_{wi}\"");
                        let hi_col_idx = final_cols.len();
                        let lo_col_idx = hi_col_idx + 1;
                        let count_col_idx = hi_col_idx + 2;
                        select_parts.push(format!(
                            "SUM({arg_alias} / {INT_SPLIT_RADIX}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {hi_alias}"
                        ));
                        select_parts.push(format!(
                            "SUM({arg_alias} % {INT_SPLIT_RADIX}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {lo_alias}"
                        ));
                        select_parts.push(format!(
                            "COUNT({arg_alias}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {cnt_alias}"
                        ));
                        final_cols.push(hi_alias);
                        sql_tys.push(ScalarTy::optional(Base::Int));
                        final_cols.push(lo_alias);
                        sql_tys.push(ScalarTy::optional(Base::Int));
                        final_cols.push(cnt_alias);
                        sql_tys.push(ScalarTy::required(Base::Int));
                        post_ops.push(WindowPostOp::RollingMeanIntSplit {
                            hi_col: hi_col_idx,
                            lo_col: lo_col_idx,
                            count_col: count_col_idx,
                        });
                    }
                    SqlDialect::Postgres => {
                        let se = g.compile_expr(e)?;
                        let sum_alias = format!("\"__dana$rm_sum_{wi}\"");
                        let cnt_alias = format!("\"__dana$rm_cnt_{wi}\"");
                        let sum_col_idx = final_cols.len();
                        let count_col_idx = sum_col_idx + 1;
                        select_parts.push(format!(
                            "CAST(SUM({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS TEXT) AS {sum_alias}"
                        ));
                        select_parts.push(format!(
                            "COUNT({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {cnt_alias}"
                        ));
                        final_cols.push(sum_alias);
                        sql_tys.push(ScalarTy::optional(Base::Text));
                        final_cols.push(cnt_alias);
                        sql_tys.push(ScalarTy::required(Base::Int));
                        post_ops.push(WindowPostOp::RollingMeanNumericText {
                            sum_col: sum_col_idx,
                            count_col: count_col_idx,
                        });
                    }
                }
            }
        }
    }

    select_parts.push(ORD_COL.to_owned());
    let from_clause = if has_sqlite_rm {
        let mut inner_extras = Vec::new();
        for (wi, (_, w)) in wins.iter().enumerate() {
            if let Win::RollingMean(e, _) = w {
                let se = g.compile_expr(e)?;
                inner_extras.push(format!("({se}) AS \"__dana$arg_{wi}\""));
            }
        }
        let in_cols = select_quoted_cols(in_ty)?;
        format!(
            "(SELECT {in_cols}, {ORD_COL}, {} FROM {}) \"__dana$win_in\"",
            inner_extras.join(", "),
            SqlGen::cte_name(j)
        )
    } else {
        SqlGen::cte_name(j)
    };
    let body = format!("SELECT {} FROM {from_clause}", select_parts.join(", "));
    Ok((body, final_cols, sql_tys, post_ops))
}
