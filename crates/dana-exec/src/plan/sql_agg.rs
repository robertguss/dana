#![forbid(unsafe_code)]

use crate::db::{SqlDialect, quote_sql_ident};
use crate::plan::sql_expr::{ORD_COL, PgColKind, SqlGen};
use crate::plan::window_post::{INT_SPLIT_RADIX, WindowPostOp};
use dana_core::ir::{Agg, Base, Order, ScalarTy, TableTy, Term, Win};
use std::fmt::Write as _;

pub(crate) type PostCompileOut = (String, Vec<String>, Vec<ScalarTy>, Vec<WindowPostOp>);

pub(crate) fn select_quoted_cols(ty: &TableTy) -> Result<String, String> {
    let cols: Vec<String> = ty
        .fields
        .iter()
        .map(|f| quote_sql_ident(&f.name))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(cols.join(", "))
}

pub(crate) fn compile_summarize(
    g: &mut SqlGen,
    in_ty: &TableTy,
    out_ty: &TableTy,
    j: usize,
    keys: &[String],
    aggs: &[(String, Agg)],
    emit_ord: bool,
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
        let is_pg_uuid =
            g.dialect == SqlDialect::Postgres && g.col_kind(k) == Some(PgColKind::Uuid);
        if base == Base::Text && !is_pg_uuid {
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
                if g.dialect == SqlDialect::Postgres
                    && let Term::Field(col_name) = &e.term
                    && g.col_kind(col_name).is_some()
                {
                    let qc = quote_sql_ident(col_name)?;
                    format!("COUNT(DISTINCT {qc})")
                } else {
                    let se = g.expr_with_collate(e)?;
                    format!("COUNT(DISTINCT {se})")
                }
            }
            Agg::CountIf(e) => {
                let se = g.compile_expr(e)?;
                format!("COALESCE(SUM(CASE WHEN ({se}) THEN 1 ELSE 0 END), 0)")
            }
            Agg::Sum(e) => {
                let se = g.compile_expr(e)?;
                match (g.dialect, e.ty.base) {
                    (SqlDialect::Postgres, Base::Int) => {
                        format!("CAST(COALESCE(SUM(CAST(({se}) AS BIGINT)), 0) AS BIGINT)")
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
        let ord_part = if group_parts.is_empty() {
            String::new()
        } else {
            format!(", {ORD_COL}")
        };
        format!(
            "(SELECT {in_cols}{ord_part}, {} FROM {}) \"__dana$agg_in\"",
            inner_extras.join(", "),
            SqlGen::cte_name(j)
        )
    } else {
        SqlGen::cte_name(j)
    };

    let body = if group_parts.is_empty() {
        if emit_ord {
            select_parts.push(format!("1 AS {ORD_COL}"));
        }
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

pub(crate) fn compile_window(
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
                let sum_arg = if g.dialect == SqlDialect::Postgres && e.ty.base == Base::Int {
                    format!("CAST(({se}) AS BIGINT)")
                } else {
                    se
                };
                let sum_over = format!(
                    "SUM({sum_arg}) OVER ({part_clause}ORDER BY {stable_ord} ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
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
                        let sum_arg = if e.ty.base == Base::Int {
                            format!("CAST(({se}) AS BIGINT)")
                        } else {
                            se.clone()
                        };
                        let sum_alias = format!("\"__dana$rm_sum_{wi}\"");
                        let cnt_alias = format!("\"__dana$rm_cnt_{wi}\"");
                        let sum_col_idx = final_cols.len();
                        let count_col_idx = sum_col_idx + 1;
                        select_parts.push(format!(
                            "CAST(SUM({sum_arg}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS TEXT) AS {sum_alias}"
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
