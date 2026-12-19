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

struct GroupCompiler<'a> {
    program: &'a Program,
    root_step: usize,
    dialect: SqlDialect,
    lock: Option<&'a SchemaLock>,
    g: SqlGen,
    final_sql_cols: Vec<String>,
    sql_col_tys: Vec<ScalarTy>,
    post_ops: Vec<WindowPostOp>,
    step_kinds: BTreeMap<usize, BTreeMap<String, PgColKind>>,
    step_has_ord: BTreeSet<usize>,
    step_order: BTreeMap<usize, Vec<OrderItem>>,
    next_ok: usize,
}

impl<'a> GroupCompiler<'a> {
    fn new(spec: &SqlGroupSpec<'a>) -> Self {
        Self {
            program: spec.program,
            root_step: spec.root_step,
            dialect: spec.dialect,
            lock: spec.lock,
            g: SqlGen::new(spec.dialect),
            final_sql_cols: Vec::new(),
            sql_col_tys: Vec::new(),
            post_ops: Vec::new(),
            step_kinds: BTreeMap::new(),
            step_has_ord: BTreeSet::new(),
            step_order: BTreeMap::new(),
            next_ok: 0,
        }
    }

    fn emit_ordered_passthrough(
        &mut self,
        step: usize,
        parent: usize,
        proj_sql: &str,
        where_suffix: &str,
        must_emit_ord: bool,
        transform_order: impl FnOnce(
            &[OrderItem],
            &mut usize,
        ) -> Result<(Vec<OrderItem>, Vec<String>), String>,
    ) -> Result<String, String> {
        let from_cte = SqlGen::cte_name(parent);
        if self.step_has_ord.contains(&parent) {
            self.step_has_ord.insert(step);
            Ok(format!(
                "SELECT {proj_sql}, {ORD_COL} FROM {from_cte}{where_suffix}"
            ))
        } else if must_emit_ord {
            self.step_has_ord.insert(step);
            let p_ord = self.step_order.get(&parent).map_or(&[][..], Vec::as_slice);
            let ord_expr = mint_ord_expr(&self.g, p_ord)?;
            Ok(format!(
                "SELECT {proj_sql}, {ord_expr} FROM {from_cte}{where_suffix}"
            ))
        } else {
            let p_ord = self.step_order.get(&parent).cloned().unwrap_or_default();
            let (out_ord, extras) = transform_order(&p_ord, &mut self.next_ok)?;
            let sel = join_select_extras(proj_sql, &extras);
            self.step_order.insert(step, out_ord);
            Ok(format!("SELECT {sel} FROM {from_cte}{where_suffix}"))
        }
    }

    fn compile_step(&mut self, step: usize, must_emit_ord: bool) -> Result<String, String> {
        let plan = &self.program.plans[step];
        let is_root = step == self.root_step;
        let (cte_body, out_kinds) = match &plan.1 {
            Op::Read(src_idx, _) => self.compile_read_step(step, *src_idx, must_emit_ord)?,
            Op::Where(j, pred) => self.compile_where_step(step, *j, pred, must_emit_ord)?,
            Op::Select(j, _) | Op::Drop(j, _) => {
                self.compile_select_drop_step(step, *j, must_emit_ord)?
            }
            Op::Rename(j, pairs) => self.compile_rename_step(step, *j, pairs, must_emit_ord)?,
            Op::Derive(j, assigns) => self.compile_derive_step(step, *j, assigns, must_emit_ord)?,
            Op::Sort(j, orders) => self.compile_sort_step(step, *j, orders, must_emit_ord)?,
            Op::Limit(j, n_val) => self.compile_limit_step(step, *j, *n_val, must_emit_ord)?,
            Op::Distinct(j) => self.compile_dedup_step(step, *j, None)?,
            Op::Dedupe(j, key_cols) => self.compile_dedup_step(step, *j, Some(key_cols))?,
            Op::Join(kind, a, b, keys) => {
                let left_kinds = self.step_kinds.get(a).cloned().unwrap_or_default();
                let right_kinds = self.step_kinds.get(b).cloned().unwrap_or_default();
                let out_kinds =
                    join_output_kinds(self.program, *kind, *b, keys, &left_kinds, &right_kinds);
                self.step_has_ord.insert(step);
                let body = compile_join(
                    &self.g,
                    &JoinCompileCtx {
                        program: self.program,
                        kind: *kind,
                        a: *a,
                        b: *b,
                        keys,
                        left_kinds: &left_kinds,
                        right_kinds: &right_kinds,
                    },
                )?;
                (body, out_kinds)
            }
            Op::Summarize(j, keys, aggs) => {
                self.compile_summarize_step(step, *j, keys, aggs, must_emit_ord, is_root)?
            }
            Op::Window(j, parts, orders, wins) => {
                self.compile_window_step(step, *j, parts, orders, wins, is_root)?
            }
            _ => return Err("unsupported operator in SQL group".to_owned()),
        };
        self.step_kinds.insert(step, out_kinds);
        Ok(cte_body)
    }

    fn compile_read_step(
        &mut self,
        step: usize,
        src_idx: usize,
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let out_kinds = pg_read_col_kinds(self.dialect, self.program, src_idx, self.lock);
        let body = compile_read(&self.g, self.program, src_idx, &out_kinds, must_emit_ord)?;
        if must_emit_ord {
            self.step_has_ord.insert(step);
        } else {
            self.step_order
                .insert(step, read_order_items(self.program, src_idx, &out_kinds)?);
        }
        Ok((body, out_kinds))
    }

    fn compile_where_step(
        &mut self,
        step: usize,
        j: usize,
        pred: &dana_core::ir::Expr,
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let cols = select_quoted_cols(&self.program.plans[step].0)?;
        let sp = self.g.compile_expr(pred)?;
        let where_suffix = format!(" WHERE ({sp})");
        let body = self.emit_ordered_passthrough(
            step,
            j,
            &cols,
            &where_suffix,
            must_emit_ord,
            |p_ord, _| Ok((p_ord.to_vec(), forward_synthetic_cols(p_ord)?)),
        )?;
        Ok((body, parent_kinds))
    }

    fn compile_select_drop_step(
        &mut self,
        step: usize,
        j: usize,
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let plan = &self.program.plans[step];
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        let mut out_kinds = BTreeMap::new();
        for f in &plan.0.fields {
            if let Some(&k) = parent_kinds.get(&f.name) {
                out_kinds.insert(f.name.clone(), k);
            }
        }
        let cols = select_quoted_cols(&plan.0)?;
        let keep: BTreeSet<&str> = plan.0.fields.iter().map(|f| f.name.as_str()).collect();
        let body =
            self.emit_ordered_passthrough(step, j, &cols, "", must_emit_ord, |p_ord, next_ok| {
                preserve_order_cols(p_ord, |c| !keep.contains(c), next_ok)
            })?;
        Ok((body, out_kinds))
    }

    fn compile_rename_step(
        &mut self,
        step: usize,
        j: usize,
        pairs: &[(String, String)],
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let plan = &self.program.plans[step];
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        let mut out_kinds = BTreeMap::new();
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
        let body =
            self.emit_ordered_passthrough(step, j, &proj_sql, "", must_emit_ord, |p_ord, _| {
                rename_order_cols(p_ord, pairs)
            })?;
        Ok((body, out_kinds))
    }

    fn compile_derive_step(
        &mut self,
        step: usize,
        j: usize,
        assigns: &[(String, dana_core::ir::Expr)],
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let plan = &self.program.plans[step];
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let mut out_kinds = BTreeMap::new();
        let mut proj = Vec::with_capacity(plan.0.fields.len());
        for f in &plan.0.fields {
            let q = quote_sql_ident(&f.name)?;
            if let Some((_, expr)) = assigns.iter().find(|(n, _)| *n == f.name) {
                let se = self.g.compile_expr(expr)?;
                proj.push(format!("({se}) AS {q}"));
            } else {
                if let Some(&k) = parent_kinds.get(&f.name) {
                    out_kinds.insert(f.name.clone(), k);
                }
                proj.push(q);
            }
        }
        let proj_sql = proj.join(", ");
        let overwritten: BTreeSet<&str> = assigns.iter().map(|(n, _)| n.as_str()).collect();
        let body = self.emit_ordered_passthrough(
            step,
            j,
            &proj_sql,
            "",
            must_emit_ord,
            |p_ord, next_ok| preserve_order_cols(p_ord, |c| overwritten.contains(c), next_ok),
        )?;
        Ok((body, out_kinds))
    }

    fn compile_sort_step(
        &mut self,
        step: usize,
        j: usize,
        orders: &[dana_core::ir::Order],
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let cols = select_quoted_cols(&self.program.plans[step].0)?;
        let from_cte = SqlGen::cte_name(j);
        let body = if self.step_has_ord.contains(&j) {
            self.step_has_ord.insert(step);
            let mut parts = self.g.format_orders(&self.program.plans[j].0, orders)?;
            parts.push(format!("{ORD_COL} ASC"));
            format!(
                "SELECT {cols}, ROW_NUMBER() OVER (ORDER BY {}) AS {ORD_COL} FROM {from_cte}",
                parts.join(", ")
            )
        } else {
            let p_ord = self.step_order.get(&j).map_or(&[][..], Vec::as_slice);
            let combined =
                prepend_sort_order(&self.program.plans[j].0, &parent_kinds, orders, p_ord)?;
            if must_emit_ord {
                self.step_has_ord.insert(step);
                let ord_expr = mint_ord_expr(&self.g, &combined)?;
                format!("SELECT {cols}, {ord_expr} FROM {from_cte}")
            } else {
                let extras = forward_synthetic_cols(&combined)?;
                let sel = join_select_extras(&cols, &extras);
                self.step_order.insert(step, combined);
                format!("SELECT {sel} FROM {from_cte}")
            }
        };
        Ok((body, parent_kinds))
    }

    fn compile_limit_step(
        &mut self,
        step: usize,
        j: usize,
        n_val: usize,
        must_emit_ord: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let out_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        let cols = select_quoted_cols(&self.program.plans[step].0)?;
        let lim_i64 = i64::try_from(n_val).map_err(|_| "limit overflow".to_owned())?;
        let lim_param = self
            .g
            .bind(SqlParam::Int(lim_i64), ScalarTy::required(Base::Int), true);
        let from_cte = SqlGen::cte_name(j);
        let body = if self.step_has_ord.contains(&j) {
            self.step_has_ord.insert(step);
            format!(
                "SELECT {cols}, {ORD_COL} FROM {from_cte} ORDER BY {ORD_COL} ASC LIMIT {lim_param}"
            )
        } else {
            let p_ord = self.step_order.get(&j).cloned().unwrap_or_default();
            let order_clause = if p_ord.is_empty() {
                String::new()
            } else {
                format!(
                    " ORDER BY {}",
                    format_order_items(&self.g, &p_ord)?.join(", ")
                )
            };
            if must_emit_ord {
                self.step_has_ord.insert(step);
                let ord_expr = mint_ord_expr(&self.g, &p_ord)?;
                format!("SELECT {cols}, {ord_expr} FROM {from_cte}{order_clause} LIMIT {lim_param}")
            } else {
                let extras = forward_synthetic_cols(&p_ord)?;
                let sel = join_select_extras(&cols, &extras);
                self.step_order.insert(step, p_ord);
                format!("SELECT {sel} FROM {from_cte}{order_clause} LIMIT {lim_param}")
            }
        };
        Ok((body, out_kinds))
    }

    fn compile_dedup_step(
        &mut self,
        step: usize,
        j: usize,
        key_cols: Option<&[String]>,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let plan = &self.program.plans[step];
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let cols = select_quoted_cols(&plan.0)?;
        let part_exprs: Vec<String> = match key_cols {
            None => plan
                .0
                .fields
                .iter()
                .map(|f| self.g.col_with_collate(&f.name, f.ty.base, None))
                .collect::<Result<Vec<_>, _>>()?,
            Some(keys) => keys
                .iter()
                .map(|k| {
                    let base = plan
                        .0
                        .fields
                        .iter()
                        .find(|f| f.name == *k)
                        .map(|f| f.ty.base)
                        .ok_or_else(|| format!("missing dedupe column '{k}'"))?;
                    self.g.col_with_collate(k, base, None)
                })
                .collect::<Result<Vec<_>, _>>()?,
        };
        self.step_has_ord.insert(step);
        let body = format!(
            "SELECT {cols}, {ORD_COL} FROM (\
             SELECT {cols}, {ORD_COL}, \
             ROW_NUMBER() OVER (PARTITION BY {} ORDER BY {ORD_COL} ASC) AS {RN_COL} \
             FROM {}) {DEDUP_ALIAS} WHERE {RN_COL} = 1",
            part_exprs.join(", "),
            SqlGen::cte_name(j)
        );
        Ok((body, parent_kinds))
    }

    fn compile_summarize_step(
        &mut self,
        step: usize,
        j: usize,
        keys: &[String],
        aggs: &[(String, dana_core::ir::Agg)],
        must_emit_ord: bool,
        is_root: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let mut out_kinds = BTreeMap::new();
        for k in keys {
            if let Some(&kind) = parent_kinds.get(k) {
                out_kinds.insert(k.clone(), kind);
            }
        }
        let emit_ord = !keys.is_empty() || must_emit_ord;
        let (body, sum_sql_cols, sum_sql_tys, sum_post) = compile_summarize(
            &mut self.g,
            &self.program.plans[j].0,
            &self.program.plans[step].0,
            j,
            keys,
            aggs,
            emit_ord,
        )?;
        if !sum_post.is_empty() {
            if !is_root {
                return Err("summarize post-processing step must be group root".to_owned());
            }
            self.final_sql_cols = sum_sql_cols;
            self.sql_col_tys = sum_sql_tys;
            self.post_ops = sum_post;
        }
        if emit_ord {
            self.step_has_ord.insert(step);
        } else {
            self.step_order.insert(step, Vec::new());
        }
        Ok((body, out_kinds))
    }

    fn compile_window_step(
        &mut self,
        step: usize,
        j: usize,
        parts: &[String],
        orders: &[dana_core::ir::Order],
        wins: &[(String, dana_core::ir::Win)],
        is_root: bool,
    ) -> Result<(String, BTreeMap<String, PgColKind>), String> {
        let parent_kinds = self.step_kinds.get(&j).cloned().unwrap_or_default();
        self.g.set_pg_col_kinds(parent_kinds.clone());
        let (body, win_sql_cols, win_sql_tys, win_post) = compile_window(
            &mut self.g,
            &self.program.plans[j].0,
            &self.program.plans[step].0,
            j,
            parts,
            orders,
            wins,
        )?;
        if !win_post.is_empty() {
            if !is_root {
                return Err("window post-processing step must be group root".to_owned());
            }
            self.final_sql_cols = win_sql_cols;
            self.sql_col_tys = win_sql_tys;
            self.post_ops = win_post;
        }
        self.step_has_ord.insert(step);
        Ok((body, parent_kinds))
    }

    fn finish(mut self, spec: &SqlGroupSpec<'_>, ctes: &[String]) -> Result<SqlGroup, String> {
        let root_step = spec.root_step;
        let root_ty = &self.program.plans[root_step].0;
        let out_col_tys: Vec<ScalarTy> = root_ty.fields.iter().map(|f| f.ty).collect();
        if self.final_sql_cols.is_empty() {
            self.final_sql_cols = root_ty
                .fields
                .iter()
                .map(|f| quote_sql_ident(&f.name))
                .collect::<Result<Vec<_>, _>>()?;
            self.sql_col_tys = out_col_tys.clone();
        }

        let order_clause = if self.step_has_ord.contains(&root_step) {
            format!(" ORDER BY {ORD_COL} ASC")
        } else {
            let root_ord = self
                .step_order
                .get(&root_step)
                .map_or(&[][..], Vec::as_slice);
            if root_ord.is_empty() {
                String::new()
            } else {
                format!(
                    " ORDER BY {}",
                    format_order_items(&self.g, root_ord)?.join(", ")
                )
            }
        };
        let sql = format!(
            "WITH {} SELECT {} FROM {}{order_clause}",
            ctes.join(", "),
            self.final_sql_cols.join(", "),
            SqlGen::cte_name(root_step)
        );

        Ok(SqlGroup {
            root_step,
            db_conn: spec.db_conn.to_owned(),
            dialect: spec.dialect,
            tables: spec.tables.to_vec(),
            pushed_steps: spec.pushed_steps.to_vec(),
            sql,
            params: self.g.params,
            sql_col_tys: self.sql_col_tys,
            out_col_tys,
            post_ops: self.post_ops,
            has_fallible: spec.has_fallible,
        })
    }
}

pub fn compile_sql_group(spec: &SqlGroupSpec<'_>) -> Result<SqlGroup, String> {
    for &step in spec.pushed_steps {
        for f in &spec.program.plans[step].0.fields {
            if f.name.contains('$') {
                return Err(format!(
                    "logical column '{}' collides with internal SQL sentinel namespace",
                    f.name
                ));
            }
        }
    }

    let schedule = analyze_group_schedule(
        spec.program,
        spec.pushed_steps,
        spec.root_step,
        spec.dialect,
    );
    let mut compiler = GroupCompiler::new(spec);
    let mut ctes: Vec<String> = Vec::with_capacity(spec.pushed_steps.len());

    for &step in spec.pushed_steps {
        let must_emit_ord = schedule.need_ord_out.contains(&step);
        let cte_body = compiler.compile_step(step, must_emit_ord)?;
        let mat_kw = if schedule.needs_materialize.contains(&step) {
            "AS MATERIALIZED "
        } else {
            "AS "
        };
        ctes.push(format!("{} {mat_kw}({cte_body})", SqlGen::cte_name(step)));
    }

    compiler.finish(spec, &ctes)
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
    let quoted_table = quote_pg_table_ref(table)?;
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
