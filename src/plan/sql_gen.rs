#![forbid(unsafe_code)]

use crate::db::{SqlDialect, SqlParam, quote_pg_table_ref, quote_sql_ident};
use crate::ir::{Adapter, Agg, Base, Kind, Op, Order, Program, ScalarTy, TableTy, Win};
use crate::plan::SqlGroup;
use crate::plan::sql_expr::SqlGen;
use crate::plan::window_post::WindowPostOp;
use std::fmt::Write as _;

pub fn compile_sql_group(
    program: &Program,
    root_step: usize,
    db_conn: &str,
    dialect: SqlDialect,
    tables: &[(String, usize)],
    pushed_steps: &[usize],
) -> Result<SqlGroup, String> {
    let mut g = SqlGen::new(dialect);
    let mut ctes: Vec<String> = Vec::with_capacity(pushed_steps.len());
    let mut final_sql_cols: Vec<String> = Vec::new();
    let mut sql_col_tys: Vec<ScalarTy> = Vec::new();
    let mut post_ops: Vec<WindowPostOp> = Vec::new();

    for &step in pushed_steps {
        let plan = &program.2[step];
        let is_root = step == root_step;
        let cte_body = match &plan.1 {
            Op::Read(src_idx, _) => compile_read(&g, program, *src_idx)?,
            Op::Where(j, pred) => {
                let cols = select_quoted_cols(&plan.0)?;
                let sp = g.compile_expr(pred)?;
                format!(
                    "SELECT {cols}, \"__dana_ord\" FROM {} WHERE ({sp})",
                    SqlGen::cte_name(*j)
                )
            }
            Op::Select(j, _) | Op::Drop(j, _) => {
                let cols = select_quoted_cols(&plan.0)?;
                format!(
                    "SELECT {cols}, \"__dana_ord\" FROM {}",
                    SqlGen::cte_name(*j)
                )
            }
            Op::Rename(j, pairs) => {
                let mut proj = Vec::with_capacity(plan.0.0.len());
                for f in &plan.0.0 {
                    let old_name = pairs
                        .iter()
                        .find(|(new_n, _)| *new_n == f.0)
                        .map_or(f.0.as_str(), |(_, old_n)| old_n.as_str());
                    let q_old = quote_sql_ident(old_name)?;
                    let q_new = quote_sql_ident(&f.0)?;
                    if old_name == f.0 {
                        proj.push(q_new);
                    } else {
                        proj.push(format!("{q_old} AS {q_new}"));
                    }
                }
                format!(
                    "SELECT {}, \"__dana_ord\" FROM {}",
                    proj.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Derive(j, assigns) => {
                let mut proj = Vec::with_capacity(plan.0.0.len());
                for f in &plan.0.0 {
                    let q = quote_sql_ident(&f.0)?;
                    if let Some((_, expr)) = assigns.iter().find(|(n, _)| *n == f.0) {
                        let se = g.compile_expr(expr)?;
                        proj.push(format!("({se}) AS {q}"));
                    } else {
                        proj.push(q);
                    }
                }
                format!(
                    "SELECT {}, \"__dana_ord\" FROM {}",
                    proj.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Sort(j, orders) => {
                let cols = select_quoted_cols(&plan.0)?;
                let mut parts = g.format_orders(&program.2[*j].0, orders)?;
                parts.push("\"__dana_ord\" ASC".to_owned());
                format!(
                    "SELECT {cols}, ROW_NUMBER() OVER (ORDER BY {}) AS \"__dana_ord\" FROM {}",
                    parts.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Limit(j, n_val) => {
                let cols = select_quoted_cols(&plan.0)?;
                let lim_i64 = i64::try_from(*n_val).map_err(|_| "limit overflow".to_owned())?;
                let lim_param = g.bind(SqlParam::Int(lim_i64), ScalarTy(Base::Int, false), true);
                format!(
                    "SELECT {cols}, \"__dana_ord\" FROM {} ORDER BY \"__dana_ord\" ASC LIMIT {lim_param}",
                    SqlGen::cte_name(*j)
                )
            }
            Op::Distinct(j) => {
                let cols = select_quoted_cols(&plan.0)?;
                let part_exprs: Vec<String> = plan
                    .0
                    .0
                    .iter()
                    .map(|f| g.col_with_collate(&f.0, f.1.0, None))
                    .collect::<Result<Vec<_>, _>>()?;
                format!(
                    "SELECT {cols}, \"__dana_ord\" FROM (\
                     SELECT {cols}, \"__dana_ord\", \
                     ROW_NUMBER() OVER (PARTITION BY {} ORDER BY \"__dana_ord\" ASC) AS \"__dana_rn\" \
                     FROM {}) \"__dana_dedup\" WHERE \"__dana_rn\" = 1",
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
                            .0
                            .iter()
                            .find(|f| f.0 == *k)
                            .map(|f| f.1.0)
                            .ok_or_else(|| format!("missing dedupe column '{k}'"))?;
                        g.col_with_collate(k, base, None)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                format!(
                    "SELECT {cols}, \"__dana_ord\" FROM (\
                     SELECT {cols}, \"__dana_ord\", \
                     ROW_NUMBER() OVER (PARTITION BY {} ORDER BY \"__dana_ord\" ASC) AS \"__dana_rn\" \
                     FROM {}) \"__dana_dedup\" WHERE \"__dana_rn\" = 1",
                    part_exprs.join(", "),
                    SqlGen::cte_name(*j)
                )
            }
            Op::Join(kind, a, b, keys) => compile_join(&g, program, *kind, *a, *b, keys)?,
            Op::Summarize(j, keys, aggs) => {
                compile_summarize(&mut g, &program.2[*j].0, *j, keys, aggs)?
            }
            Op::Window(j, parts, orders, wins) => {
                let (body, win_sql_cols, win_sql_tys, win_post) =
                    compile_window(&mut g, &program.2[*j].0, &plan.0, *j, parts, orders, wins)?;
                if is_root && !win_post.is_empty() {
                    final_sql_cols = win_sql_cols;
                    sql_col_tys = win_sql_tys;
                    post_ops = win_post;
                }
                body
            }
            _ => return Err("unsupported operator in SQL group".to_owned()),
        };

        ctes.push(format!("{} AS ({cte_body})", SqlGen::cte_name(step)));
    }

    let root_ty = &program.2[root_step].0;
    let out_col_tys: Vec<ScalarTy> = root_ty.0.iter().map(|f| f.1).collect();
    if final_sql_cols.is_empty() {
        final_sql_cols = root_ty
            .0
            .iter()
            .map(|f| quote_sql_ident(&f.0))
            .collect::<Result<Vec<_>, _>>()?;
        sql_col_tys = out_col_tys.clone();
    }

    let sql = format!(
        "WITH {} SELECT {} FROM {} ORDER BY \"__dana_ord\" ASC",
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
    let cols: Vec<String> =
        ty.0.iter()
            .map(|f| quote_sql_ident(&f.0))
            .collect::<Result<Vec<_>, _>>()?;
    Ok(cols.join(", "))
}

fn compile_read(g: &SqlGen, program: &Program, src_idx: usize) -> Result<String, String> {
    let source = &program.1[src_idx];
    let Adapter::Db(_, table) = &source.1.0 else {
        return Err("non-DB source in compile_read".to_owned());
    };
    let quoted_table = match g.dialect {
        SqlDialect::Sqlite => quote_sql_ident(table)?,
        SqlDialect::Postgres => quote_pg_table_ref(table)?,
    };
    let mut select_parts = Vec::with_capacity(source.2.len());
    for col in &source.2 {
        let raw_q = quote_sql_ident(&col.1)?;
        let log_q = quote_sql_ident(&col.0)?;
        if col.1 == col.0 {
            select_parts.push(raw_q);
        } else {
            select_parts.push(format!("{raw_q} AS {log_q}"));
        }
    }

    let order_logical = source
        .3
        .first()
        .cloned()
        .unwrap_or_else(|| source.2.iter().map(|c| c.0.clone()).collect());
    let mut order_parts = Vec::with_capacity(order_logical.len());
    for logical in &order_logical {
        let col = source
            .2
            .iter()
            .find(|c| c.0 == *logical)
            .ok_or_else(|| format!("missing key column '{logical}'"))?;
        let raw_expr = g.col_with_collate(&col.1, col.2.0, None)?;
        order_parts.push(format!("{raw_expr} ASC NULLS LAST"));
    }

    Ok(format!(
        "SELECT {}, ROW_NUMBER() OVER (ORDER BY {}) AS \"__dana_ord\" FROM {quoted_table}",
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
    let left_ty = &program.2[a].0;
    let right_ty = &program.2[b].0;
    let left_cte = SqlGen::cte_name(a);
    let right_cte = SqlGen::cte_name(b);

    let mut cond_parts = Vec::with_capacity(keys.len());
    for k in keys {
        let base = left_ty
            .0
            .iter()
            .find(|f| f.0 == *k)
            .map(|f| f.1.0)
            .ok_or_else(|| format!("missing join key '{k}'"))?;
        let l_expr = g.col_with_collate(k, base, Some("l"))?;
        let r_expr = g.col_with_collate(k, base, Some("r"))?;
        cond_parts.push(format!("({l_expr} = {r_expr})"));
    }
    let cond = cond_parts.join(" AND ");

    let left_cols: Vec<String> = left_ty
        .0
        .iter()
        .map(|f| {
            let q = quote_sql_ident(&f.0)?;
            Ok(format!("l.{q} AS {q}"))
        })
        .collect::<Result<Vec<_>, String>>()?;

    match kind {
        Kind::Semi => Ok(format!(
            "SELECT {}, l.\"__dana_ord\" FROM {left_cte} l \
             WHERE EXISTS (SELECT 1 FROM {right_cte} r WHERE {cond})",
            left_cols.join(", ")
        )),
        Kind::Anti => Ok(format!(
            "SELECT {}, l.\"__dana_ord\" FROM {left_cte} l \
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
            for f in &right_ty.0 {
                if !keys.contains(&f.0) {
                    let q = quote_sql_ident(&f.0)?;
                    all_cols.push(format!("r.{q} AS {q}"));
                }
            }
            Ok(format!(
                "SELECT {}, ROW_NUMBER() OVER (ORDER BY l.\"__dana_ord\" ASC, r.\"__dana_ord\" ASC NULLS LAST) AS \"__dana_ord\" \
                 FROM {left_cte} l {join_kw} {right_cte} r ON {cond}",
                all_cols.join(", ")
            ))
        }
    }
}

fn compile_summarize(
    g: &mut SqlGen,
    in_ty: &TableTy,
    j: usize,
    keys: &[String],
    aggs: &[(String, Agg)],
) -> Result<String, String> {
    let mut select_parts = Vec::with_capacity(keys.len() + aggs.len() + 1);
    let mut group_parts = Vec::with_capacity(keys.len());
    for k in keys {
        let base = in_ty
            .0
            .iter()
            .find(|f| f.0 == *k)
            .map(|f| f.1.0)
            .ok_or_else(|| format!("missing group key '{k}'"))?;
        let q = quote_sql_ident(k)?;
        let grp_expr = g.col_with_collate(k, base, None)?;
        if base == Base::Text {
            select_parts.push(format!("{grp_expr} AS {q}"));
        } else {
            select_parts.push(q);
        }
        group_parts.push(grp_expr);
    }

    for (name, agg) in aggs {
        let q = quote_sql_ident(name)?;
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
                format!("COALESCE(SUM({se}), 0)")
            }
            Agg::Min(e) => {
                let se = g.expr_with_collate(e)?;
                if g.dialect == SqlDialect::Postgres && e.0.0 == Base::Bool {
                    format!("BOOL_AND({se})")
                } else {
                    format!("MIN({se})")
                }
            }
            Agg::Max(e) => {
                let se = g.expr_with_collate(e)?;
                if g.dialect == SqlDialect::Postgres && e.0.0 == Base::Bool {
                    format!("BOOL_OR({se})")
                } else {
                    format!("MAX({se})")
                }
            }
            _ => return Err("unsupported aggregate in SQL summarize".to_owned()),
        };
        select_parts.push(format!("{expr_sql} AS {q}"));
    }

    let from_cte = SqlGen::cte_name(j);
    if group_parts.is_empty() {
        select_parts.push("1 AS \"__dana_ord\"".to_owned());
        Ok(format!(
            "SELECT {} FROM {from_cte}",
            select_parts.join(", ")
        ))
    } else {
        select_parts.push(
            "ROW_NUMBER() OVER (ORDER BY MIN(\"__dana_ord\") ASC) AS \"__dana_ord\"".to_owned(),
        );
        Ok(format!(
            "SELECT {} FROM {from_cte} GROUP BY {}",
            select_parts.join(", "),
            group_parts.join(", ")
        ))
    }
}

type WindowCompileOut = (String, Vec<String>, Vec<ScalarTy>, Vec<WindowPostOp>);

fn compile_window(
    g: &mut SqlGen,
    in_ty: &TableTy,
    out_ty: &TableTy,
    j: usize,
    parts: &[String],
    orders: &[Order],
    wins: &[(String, Win)],
) -> Result<WindowCompileOut, String> {
    let mut part_exprs = Vec::with_capacity(parts.len());
    for p in parts {
        let base = in_ty
            .0
            .iter()
            .find(|f| f.0 == *p)
            .map(|f| f.1.0)
            .ok_or_else(|| format!("missing window partition column '{p}'"))?;
        part_exprs.push(g.col_with_collate(p, base, None)?);
    }
    let part_clause = if part_exprs.is_empty() {
        String::new()
    } else {
        format!("PARTITION BY {} ", part_exprs.join(", "))
    };
    let peer_ord = g.format_orders(in_ty, orders)?.join(", ");
    let stable_ord = format!("{peer_ord}, \"__dana_ord\" ASC");

    let has_rolling_mean = wins.iter().any(|(_, w)| matches!(w, Win::RollingMean(..)));
    let mut select_parts = Vec::with_capacity(in_ty.0.len() + wins.len() * 2 + 1);
    let mut final_cols = Vec::new();
    let mut sql_tys = Vec::new();
    let mut post_ops = Vec::new();

    for f in &in_ty.0 {
        let q = quote_sql_ident(&f.0)?;
        select_parts.push(q.clone());
        if has_rolling_mean {
            let sql_idx = final_cols.len();
            final_cols.push(q);
            sql_tys.push(f.1);
            post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
        }
    }

    for (wi, (w_name, w)) in wins.iter().enumerate() {
        let q = quote_sql_ident(w_name)?;
        let out_field_ty = out_ty.0[in_ty.0.len() + wi].1;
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
                select_parts.push(format!(
                    "COALESCE(SUM({se}) OVER ({part_clause}ORDER BY {stable_ord} ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), 0) AS {q}"
                ));
                if has_rolling_mean {
                    let sql_idx = final_cols.len();
                    final_cols.push(q);
                    sql_tys.push(out_field_ty);
                    post_ops.push(WindowPostOp::PassThrough { sql_col: sql_idx });
                }
            }
            Win::RollingMean(e, n) => {
                let se = g.compile_expr(e)?;
                let mut frame = String::new();
                if *n == 1 {
                    frame.push_str("ROWS BETWEEN CURRENT ROW AND CURRENT ROW");
                } else {
                    let _ = write!(frame, "ROWS BETWEEN {} PRECEDING AND CURRENT ROW", n - 1);
                }
                let sum_alias = format!("\"__dana_rm_sum_{wi}\"");
                let cnt_alias = format!("\"__dana_rm_cnt_{wi}\"");
                let sum_col_idx = final_cols.len();
                let count_col_idx = sum_col_idx + 1;
                match g.dialect {
                    SqlDialect::Sqlite => {
                        select_parts.push(format!(
                            "SUM({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {sum_alias}"
                        ));
                        select_parts.push(format!(
                            "COUNT({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {cnt_alias}"
                        ));
                        final_cols.push(sum_alias);
                        sql_tys.push(ScalarTy(Base::Int, true));
                        final_cols.push(cnt_alias);
                        sql_tys.push(ScalarTy(Base::Int, false));
                        post_ops.push(WindowPostOp::RollingMeanInt {
                            sum_col: sum_col_idx,
                            count_col: count_col_idx,
                        });
                    }
                    SqlDialect::Postgres => {
                        select_parts.push(format!(
                            "CAST(SUM({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS TEXT) AS {sum_alias}"
                        ));
                        select_parts.push(format!(
                            "COUNT({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {cnt_alias}"
                        ));
                        final_cols.push(sum_alias);
                        sql_tys.push(ScalarTy(Base::Text, true));
                        final_cols.push(cnt_alias);
                        sql_tys.push(ScalarTy(Base::Int, false));
                        post_ops.push(WindowPostOp::RollingMeanNumericText {
                            sum_col: sum_col_idx,
                            count_col: count_col_idx,
                        });
                    }
                }
            }
        }
    }

    select_parts.push("\"__dana_ord\"".to_owned());
    let body = format!(
        "SELECT {} FROM {}",
        select_parts.join(", "),
        SqlGen::cte_name(j)
    );
    Ok((body, final_cols, sql_tys, post_ops))
}
