#![forbid(unsafe_code)]

use crate::db::quote_sql_ident;
use crate::plan::sql_expr::{ORD_COL, PgColKind, SqlGen};
use crate::plan::window_post::WindowPostOp;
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
    let mut select_parts = Vec::with_capacity(keys.len() + aggs.len() + 1);
    let mut group_parts = Vec::with_capacity(keys.len());

    for k in keys {
        let base = in_ty
            .fields
            .iter()
            .find(|f| f.name == *k)
            .map(|f| f.ty.base)
            .ok_or_else(|| format!("missing group key '{k}'"))?;
        let q = quote_sql_ident(k)?;
        let grp_expr = g.col_with_collate(k, base, None)?;
        let is_pg_uuid = g.col_kind(k) == Some(PgColKind::Uuid);
        if base == Base::Text && !is_pg_uuid {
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
                if let Term::Field(col_name) = &e.term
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
                match e.ty.base {
                    Base::Int => {
                        format!("CAST(COALESCE(SUM(CAST(({se}) AS BIGINT)), 0) AS BIGINT)")
                    }
                    Base::Decimal => format!("COALESCE(SUM({se}), 0::numeric)"),
                    _ => format!("COALESCE(SUM({se}), 0)"),
                }
            }
            Agg::Min(e) => {
                let se = g.expr_with_collate(e)?;
                if e.ty.base == Base::Bool {
                    format!("BOOL_AND({se})")
                } else {
                    format!("MIN({se})")
                }
            }
            Agg::Max(e) => {
                let se = g.expr_with_collate(e)?;
                if e.ty.base == Base::Bool {
                    format!("BOOL_OR({se})")
                } else {
                    format!("MAX({se})")
                }
            }
            _ => return Err("unsupported aggregate in SQL summarize".to_owned()),
        };
        select_parts.push(format!("{expr_sql} AS {q}"));
    }

    let from_clause = SqlGen::cte_name(j);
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
    let _ = out_ty;
    Ok((body, Vec::new(), Vec::new(), Vec::new()))
}

struct WindowPostState {
    has_rolling_mean: bool,
    final_cols: Vec<String>,
    sql_tys: Vec<ScalarTy>,
    post_ops: Vec<WindowPostOp>,
}

impl WindowPostState {
    fn new(has_rolling_mean: bool) -> Self {
        Self {
            has_rolling_mean,
            final_cols: Vec::new(),
            sql_tys: Vec::new(),
            post_ops: Vec::new(),
        }
    }

    fn record_passthrough(&mut self, col: String, ty: ScalarTy) {
        if self.has_rolling_mean {
            let sql_col = self.final_cols.len();
            self.final_cols.push(col);
            self.sql_tys.push(ty);
            self.post_ops.push(WindowPostOp::PassThrough { sql_col });
        }
    }

    fn record_rolling_mean(&mut self, sum_alias: String, cnt_alias: String) {
        let sum_col = self.final_cols.len();
        let count_col = sum_col + 1;
        self.final_cols.push(sum_alias);
        self.sql_tys.push(ScalarTy::optional(Base::Text));
        self.final_cols.push(cnt_alias);
        self.sql_tys.push(ScalarTy::required(Base::Int));
        self.post_ops
            .push(WindowPostOp::RollingMeanNumericText { sum_col, count_col });
    }
}

fn build_partition_clause(g: &SqlGen, in_ty: &TableTy, parts: &[String]) -> Result<String, String> {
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
    if part_exprs.is_empty() {
        Ok(String::new())
    } else {
        Ok(format!("PARTITION BY {} ", part_exprs.join(", ")))
    }
}

fn compile_running_sum_sql(
    g: &mut SqlGen,
    e: &dana_core::ir::Expr,
    part_clause: &str,
    stable_ord: &str,
) -> Result<String, String> {
    let se = g.compile_expr(e)?;
    let sum_arg = if e.ty.base == Base::Int {
        format!("CAST(({se}) AS BIGINT)")
    } else {
        se
    };
    let sum_over = format!(
        "SUM({sum_arg}) OVER ({part_clause}ORDER BY {stable_ord} ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
    );
    Ok(match e.ty.base {
        Base::Int => format!("CAST(COALESCE({sum_over}, 0) AS BIGINT)"),
        Base::Decimal => format!("COALESCE({sum_over}, 0::numeric)"),
        _ => format!("COALESCE({sum_over}, 0)"),
    })
}

struct WindowClause<'a> {
    part_clause: &'a str,
    stable_ord: &'a str,
}

fn compile_rolling_mean_parts(
    g: &mut SqlGen,
    e: &dana_core::ir::Expr,
    n: usize,
    wi: usize,
    clause: &WindowClause<'_>,
    select_parts: &mut Vec<String>,
    post: &mut WindowPostState,
) -> Result<(), String> {
    let mut frame = String::new();
    if n == 1 {
        frame.push_str("ROWS BETWEEN CURRENT ROW AND CURRENT ROW");
    } else {
        let _ = write!(frame, "ROWS BETWEEN {} PRECEDING AND CURRENT ROW", n - 1);
    }
    let se = g.compile_expr(e)?;
    let sum_arg = if e.ty.base == Base::Int {
        format!("CAST(({se}) AS BIGINT)")
    } else {
        se.clone()
    };
    let sum_alias = format!("\"__dana$rm_sum_{wi}\"");
    let cnt_alias = format!("\"__dana$rm_cnt_{wi}\"");
    let part_clause = clause.part_clause;
    let stable_ord = clause.stable_ord;
    select_parts.push(format!(
        "CAST(SUM({sum_arg}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS TEXT) AS {sum_alias}"
    ));
    select_parts.push(format!(
        "COUNT({se}) OVER ({part_clause}ORDER BY {stable_ord} {frame}) AS {cnt_alias}"
    ));
    post.record_rolling_mean(sum_alias, cnt_alias);
    Ok(())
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
    let part_clause = build_partition_clause(g, in_ty, parts)?;
    let peer_ord = g.format_orders(in_ty, orders)?.join(", ");
    let stable_ord = format!("{peer_ord}, {ORD_COL} ASC");
    let has_rolling_mean = wins.iter().any(|(_, w)| matches!(w, Win::RollingMean(..)));
    let mut select_parts = Vec::with_capacity(in_ty.fields.len() + wins.len() * 2 + 1);
    let mut post = WindowPostState::new(has_rolling_mean);

    for f in &in_ty.fields {
        let q = quote_sql_ident(&f.name)?;
        select_parts.push(q.clone());
        post.record_passthrough(q, f.ty);
    }

    for (wi, (w_name, w)) in wins.iter().enumerate() {
        let q = quote_sql_ident(w_name)?;
        let out_field_ty = out_ty.fields[in_ty.fields.len() + wi].ty;
        match w {
            Win::RowNumber => {
                select_parts.push(format!(
                    "ROW_NUMBER() OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                post.record_passthrough(q, out_field_ty);
            }
            Win::Rank => {
                select_parts.push(format!(
                    "RANK() OVER ({part_clause}ORDER BY {peer_ord}) AS {q}"
                ));
                post.record_passthrough(q, out_field_ty);
            }
            Win::Lag(e) => {
                let se = g.compile_expr(e)?;
                select_parts.push(format!(
                    "LAG(({se}), 1) OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                post.record_passthrough(q, out_field_ty);
            }
            Win::Lead(e) => {
                let se = g.compile_expr(e)?;
                select_parts.push(format!(
                    "LEAD(({se}), 1) OVER ({part_clause}ORDER BY {stable_ord}) AS {q}"
                ));
                post.record_passthrough(q, out_field_ty);
            }
            Win::RunningSum(e) => {
                let expr_sql = compile_running_sum_sql(g, e, &part_clause, &stable_ord)?;
                select_parts.push(format!("{expr_sql} AS {q}"));
                post.record_passthrough(q, out_field_ty);
            }
            Win::RollingMean(e, n) => {
                let clause = WindowClause {
                    part_clause: &part_clause,
                    stable_ord: &stable_ord,
                };
                compile_rolling_mean_parts(g, e, *n, wi, &clause, &mut select_parts, &mut post)?;
            }
        }
    }

    select_parts.push(ORD_COL.to_owned());
    let from_clause = SqlGen::cte_name(j);
    let body = format!("SELECT {} FROM {from_clause}", select_parts.join(", "));
    Ok((body, post.final_cols, post.sql_tys, post.post_ops))
}
