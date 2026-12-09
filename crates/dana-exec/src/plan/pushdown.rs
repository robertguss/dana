#![forbid(unsafe_code)]

use crate::db::SqlDialect;
use crate::plan::sql_gen::{SqlGroupSpec, compile_sql_group};
use crate::plan::{PlanAnalysis, SqlGroup, StepDecision};
use dana_core::host::lock::{DbEngine, EntryLock, SchemaLock};
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::{
    Adapter, Agg, Arm, Base, Binary, Expr, Op, Order, Program, TableTy, Term, Unary, Win,
};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SQLITE_ROLLING_WINDOW: usize = 999_999_999;

#[derive(Clone, Debug)]
struct Candidate {
    db_conn: String,
    dialect: SqlDialect,
    steps: BTreeSet<usize>,
    tables: BTreeMap<usize, String>,
    sealed: bool,
    has_fallible: bool,
}

#[must_use]
pub fn analyze_program(program: &Program, lock: Option<&SchemaLock>) -> PlanAnalysis {
    let n = program.plans.len();
    let active = sink_steps(program);
    let mut unique_consumers: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut suppressed_summaries: BTreeSet<usize> = BTreeSet::new();
    for &pi in &active {
        let plan = &program.plans[pi];
        for dep in plan.1.parents() {
            unique_consumers[dep].insert(pi);
        }
        if let Op::Groups(j, ..) | Op::Cells(j, ..) = &plan.1 {
            suppressed_summaries.insert(*j);
        }
    }
    let mut step_has_sink = vec![false; n];
    for sink in &program.sinks {
        if sink.plan < n {
            step_has_sink[sink.plan] = true;
        }
    }

    let mut cands: Vec<Option<Candidate>> = vec![None; n];
    let mut reasons: Vec<Option<String>> = vec![None; n];

    for i in 0..n {
        if !active.contains(&i) {
            reasons[i] = Some("not reachable from any sink".to_owned());
            continue;
        }
        let plan = &program.plans[i];
        let op = &plan.1;
        let can_absorb = |child: usize| -> Result<&Candidate, String> {
            let Some(c) = cands[child].as_ref() else {
                return Err("upstream step is not SQL-pushable".to_owned());
            };
            if c.sealed {
                return Err("upstream step requires exact Rust boundary post-processing".to_owned());
            }
            if step_has_sink[child] {
                return Err(
                    "upstream step directly feeds a sink (materialization boundary)".to_owned(),
                );
            }
            let is_base_read = matches!(program.plans[child].1, Op::Read(..));
            if !is_base_read
                && (unique_consumers[child].len() != 1 || !unique_consumers[child].contains(&i))
            {
                return Err(
                    "upstream step has multiple consumers (materialization boundary)".to_owned(),
                );
            }
            Ok(c)
        };

        let eval = match op {
            Op::Read(src_idx, arm) => eval_read_cand(program, *src_idx, *arm, lock, i),
            Op::Where(j, pred) => can_absorb(*j).and_then(|c| {
                check_expr_pushable(pred, c.dialect)?;
                Ok(extend_cand(c, i, false, expr_can_fail(pred, c.dialect)))
            }),
            Op::Select(j, _) | Op::Drop(j, _) | Op::Rename(j, _) => {
                can_absorb(*j).map(|c| extend_cand(c, i, false, false))
            }
            Op::Derive(j, assigns) => can_absorb(*j).and_then(|c| {
                let mut fallible = false;
                for (_, e) in assigns {
                    check_expr_pushable(e, c.dialect)?;
                    fallible |= expr_can_fail(e, c.dialect);
                }
                Ok(extend_cand(c, i, false, fallible))
            }),
            Op::Sort(j, orders) => can_absorb(*j).and_then(|c| {
                check_orders_pushable(&program.plans[*j].0, orders, c.dialect)?;
                Ok(extend_cand(c, i, false, false))
            }),
            Op::Limit(j, n_val) => can_absorb(*j).and_then(|c| {
                if i64::try_from(*n_val).is_err() {
                    return Err("limit exceeds i64 range".to_owned());
                }
                if *n_val == 0 && c.has_fallible {
                    return Err("limit(0) over fallible SQL expression stays in VM".to_owned());
                }
                Ok(extend_cand(c, i, false, false))
            }),
            Op::Distinct(j) => can_absorb(*j).and_then(|c| {
                for f in &program.plans[*j].0.fields {
                    check_eq_key_base(f.ty.base, c.dialect, "distinct")?;
                }
                Ok(extend_cand(c, i, false, false))
            }),
            Op::Dedupe(j, cols) => can_absorb(*j).and_then(|c| {
                for name in cols {
                    let ty = find_col_base(&program.plans[*j].0, name)?;
                    check_eq_key_base(ty, c.dialect, "dedupe_by")?;
                }
                Ok(extend_cand(c, i, false, false))
            }),
            Op::Join(_, a, b, keys) => {
                if a == b {
                    can_absorb(*a).and_then(|ca| {
                        for k in keys {
                            let ty = find_col_base(&program.plans[*a].0, k)?;
                            check_eq_key_base(ty, ca.dialect, "join")?;
                        }
                        Ok(extend_cand(ca, i, false, false))
                    })
                } else {
                    can_absorb(*a).and_then(|ca| {
                        let cb = can_absorb(*b)?;
                        if ca.db_conn != cb.db_conn || ca.dialect != cb.dialect {
                            return Err("cross-database join executes in columnar VM".to_owned());
                        }
                        for k in keys {
                            let ty = find_col_base(&program.plans[*a].0, k)?;
                            check_eq_key_base(ty, ca.dialect, "join")?;
                        }
                        let mut steps = ca.steps.clone();
                        steps.extend(&cb.steps);
                        steps.insert(i);
                        let mut tables = ca.tables.clone();
                        tables.extend(cb.tables.iter().map(|(&k, v)| (k, v.clone())));
                        Ok(Candidate {
                            db_conn: ca.db_conn.clone(),
                            dialect: ca.dialect,
                            steps,
                            tables,
                            sealed: false,
                            has_fallible: ca.has_fallible || cb.has_fallible,
                        })
                    })
                }
            }
            Op::Summarize(j, keys, aggs) => {
                if suppressed_summaries.contains(&i) {
                    Err(
                        "summarize feeds suppression requiring pre-summary contributor sets"
                            .to_owned(),
                    )
                } else {
                    can_absorb(*j).and_then(|c| {
                        for k in keys {
                            let ty = find_col_base(&program.plans[*j].0, k)?;
                            check_eq_key_base(ty, c.dialect, "group_by")?;
                        }
                        let mut sealed = false;
                        let mut fallible = false;
                        for (_, agg) in aggs {
                            let (s, f) = check_agg_pushable(agg, c.dialect)?;
                            sealed |= s;
                            fallible |= f;
                        }
                        Ok(extend_cand(c, i, sealed, fallible))
                    })
                }
            }
            Op::Window(j, parts, orders, wins) => can_absorb(*j).and_then(|c| {
                for p in parts {
                    let ty = find_col_base(&program.plans[*j].0, p)?;
                    check_eq_key_base(ty, c.dialect, "window partition_by")?;
                }
                check_orders_pushable(&program.plans[*j].0, orders, c.dialect)?;
                let mut sealed = false;
                let mut fallible = false;
                for (_, w) in wins {
                    let (s, f) = check_win_pushable(w, c.dialect)?;
                    sealed |= s;
                    fallible |= f;
                }
                Ok(extend_cand(c, i, sealed, fallible))
            }),
            Op::Union(..) => Err("union executes in columnar VM".to_owned()),
            Op::Wider(..) => Err("pivot_wider executes in columnar VM".to_owned()),
            Op::Longer(..) => Err("pivot_longer executes in columnar VM".to_owned()),
            Op::Redact(..) => Err("redact executes in columnar VM".to_owned()),
            Op::Pseudonymize(..) => {
                Err("pseudonymize executes in columnar VM with host secret".to_owned())
            }
            Op::Groups(..) => Err("suppress_small_groups executes in columnar VM".to_owned()),
            Op::Cells(..) => Err("suppress_small_cells executes in columnar VM".to_owned()),
            Op::Shuffle(..) => Err("shuffle executes in columnar VM with CSPRNG".to_owned()),
            Op::Declassify(..) => Err("declassify executes in columnar VM".to_owned()),
        };

        match eval {
            Ok(c) => cands[i] = Some(c),
            Err(r) => reasons[i] = Some(r),
        }
    }

    let mut in_any_group: Vec<Option<usize>> = vec![None; n];
    let mut group_roots: BTreeSet<usize> = BTreeSet::new();
    let mut groups: Vec<SqlGroup> = Vec::new();
    let mut final_reasons = reasons;

    for i in (0..n).rev() {
        if in_any_group[i].is_some() && !matches!(program.plans[i].1, Op::Read(..)) {
            continue;
        }
        let Some(cand) = cands[i].as_ref() else {
            continue;
        };
        if cand.steps.len() < 2 {
            if in_any_group[i].is_none() {
                final_reasons[i] =
                    Some("base scan with no downstream SQL-pushable operators".to_owned());
            }
            continue;
        }
        let pushed_steps: Vec<usize> = cand.steps.iter().copied().collect();
        let tables: Vec<(String, usize)> = cand
            .tables
            .iter()
            .map(|(&si, name)| (name.clone(), si))
            .collect();
        match compile_sql_group(&SqlGroupSpec {
            program,
            root_step: i,
            db_conn: &cand.db_conn,
            dialect: cand.dialect,
            lock,
            tables: &tables,
            pushed_steps: &pushed_steps,
            materialize_ctes: cand.has_fallible,
        }) {
            Ok(group) => {
                group_roots.insert(i);
                for &s in &pushed_steps {
                    if in_any_group[s].is_none() {
                        in_any_group[s] = Some(i);
                    }
                }
                groups.push(group);
            }
            Err(reason) => {
                final_reasons[i] = Some(reason);
            }
        }
    }

    groups.sort_by_key(|g| g.root_step);
    let mut absorbed_steps = BTreeSet::new();
    for s in 0..n {
        if group_roots.contains(&s) || in_any_group[s].is_none() || step_has_sink[s] {
            continue;
        }
        if !unique_consumers[s].is_empty()
            && unique_consumers[s]
                .iter()
                .all(|&c| in_any_group[c].is_some())
        {
            absorbed_steps.insert(s);
        }
    }

    let mut step_decisions = Vec::with_capacity(n);
    for i in 0..n {
        if let Some(root) = in_any_group[i]
            && let Some(g) = groups.iter().find(|g| g.root_step == root)
        {
            step_decisions.push(StepDecision::Pushed {
                group_root: root,
                db_conn: g.db_conn.clone(),
                dialect: g.dialect,
            });
        } else {
            let reason = final_reasons[i]
                .clone()
                .unwrap_or_else(|| "executes in columnar VM".to_owned());
            step_decisions.push(StepDecision::Vm { reason });
        }
    }

    PlanAnalysis {
        groups,
        step_decisions,
        absorbed_steps,
    }
}

fn extend_cand(base: &Candidate, step: usize, sealed: bool, fallible: bool) -> Candidate {
    let mut steps = base.steps.clone();
    steps.insert(step);
    Candidate {
        db_conn: base.db_conn.clone(),
        dialect: base.dialect,
        steps,
        tables: base.tables.clone(),
        sealed: base.sealed || sealed,
        has_fallible: base.has_fallible || fallible,
    }
}

fn eval_read_cand(
    program: &Program,
    src_idx: usize,
    arm: Arm,
    lock: Option<&SchemaLock>,
    step_idx: usize,
) -> Result<Candidate, String> {
    if arm != Arm::Ok {
        return Err("quarantine arm executes in columnar VM".to_owned());
    }
    let source = program
        .sources
        .get(src_idx)
        .ok_or_else(|| "invalid source index".to_owned())?;
    let Adapter::Db(conn, table) = &source.ty.0 else {
        return Err("non-database source executes in columnar VM".to_owned());
    };
    let lock =
        lock.ok_or_else(|| "no schema.lock supplied for SQL dialect resolution".to_owned())?;
    let sec = lock
        .databases
        .get(conn)
        .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
    let entry_lock = sec
        .tables
        .get(table)
        .ok_or_else(|| format!("table '{conn}.{table}' missing from schema.lock"))?;
    let dialect = match sec.engine {
        DbEngine::Sqlite => SqlDialect::Sqlite,
        DbEngine::Postgres => SqlDialect::Postgres,
    };
    if source.columns.iter().any(|c| c.predicate.is_some()) {
        return Err(
            "database source has schema where constraint requiring row-level admission check"
                .to_owned(),
        );
    }
    if !all_source_keys_in_lock(source, entry_lock) {
        return Err(
            "database source declares key not enforced by schema.lock unique index".to_owned(),
        );
    }
    for key in &source.keys {
        for cname in key {
            if let Some(col) = source.columns.iter().find(|c| c.name == *cname) {
                check_eq_key_base(col.ty.base, dialect, "source key uniqueness")?;
            }
        }
    }

    let order_cols: Vec<String> = source
        .keys
        .first()
        .cloned()
        .unwrap_or_else(|| source.columns.iter().map(|c| c.name.clone()).collect());
    for cname in &order_cols {
        if let Some(col) = source.columns.iter().find(|c| c.name == *cname) {
            check_order_base(col.ty.base, dialect, "default DB source ordering")?;
        }
    }

    let mut steps = BTreeSet::new();
    steps.insert(step_idx);
    let mut tables = BTreeMap::new();
    tables.insert(src_idx, table.clone());
    Ok(Candidate {
        db_conn: conn.clone(),
        dialect,
        steps,
        tables,
        sealed: false,
        has_fallible: false,
    })
}

fn all_source_keys_in_lock(source: &dana_core::ir::Source, entry_lock: &EntryLock) -> bool {
    let lock_sets: Vec<BTreeSet<String>> = entry_lock
        .keys
        .iter()
        .map(|k| k.iter().cloned().collect())
        .collect();
    for key in &source.keys {
        let raw_set: BTreeSet<String> = key
            .iter()
            .filter_map(|logical| {
                source
                    .columns
                    .iter()
                    .find(|c| c.name == *logical)
                    .map(|c| c.raw.clone())
            })
            .collect();
        if raw_set.len() != key.len() || !lock_sets.contains(&raw_set) {
            return false;
        }
    }
    true
}

fn find_col_base(ty: &TableTy, name: &str) -> Result<Base, String> {
    ty.fields
        .iter()
        .find(|f| f.name == name)
        .map(|f| f.ty.base)
        .ok_or_else(|| format!("column '{name}' not found"))
}

fn check_eq_key_base(base: Base, dialect: SqlDialect, op: &str) -> Result<(), String> {
    if dialect == SqlDialect::Sqlite && matches!(base, Base::Decimal | Base::Timestamp) {
        return Err(format!(
            "{op} on {base:?} stays in VM on SQLite (canonical lossless TEXT representation)"
        ));
    }
    if dialect == SqlDialect::Postgres && base == Base::Duration {
        return Err(format!(
            "{op} on Duration stays in VM on PostgreSQL (bigint/interval representation)"
        ));
    }
    Ok(())
}

fn check_order_base(base: Base, dialect: SqlDialect, op: &str) -> Result<(), String> {
    if dialect == SqlDialect::Sqlite && matches!(base, Base::Decimal | Base::Timestamp) {
        return Err(format!(
            "{op} on {base:?} stays in VM on SQLite (exact chronological/numeric ordering)"
        ));
    }
    if dialect == SqlDialect::Postgres && base == Base::Duration {
        return Err(format!(
            "{op} on Duration stays in VM on PostgreSQL (bigint/interval representation)"
        ));
    }
    Ok(())
}

fn check_orders_pushable(
    ty: &TableTy,
    orders: &[Order],
    dialect: SqlDialect,
) -> Result<(), String> {
    for ord in orders {
        let name = match ord {
            Order::Asc(n) | Order::Desc(n) => n,
        };
        let base = find_col_base(ty, name)?;
        check_order_base(base, dialect, "order_by")?;
    }
    Ok(())
}

fn check_agg_pushable(agg: &Agg, dialect: SqlDialect) -> Result<(bool, bool), String> {
    match agg {
        Agg::Count => Ok((false, false)),
        Agg::CountDistinct(e) => {
            check_expr_pushable(e, dialect)?;
            check_eq_key_base(e.ty.base, dialect, "count_distinct")?;
            Ok((false, expr_can_fail(e, dialect)))
        }
        Agg::CountIf(e) => {
            check_expr_pushable(e, dialect)?;
            Ok((false, expr_can_fail(e, dialect)))
        }
        Agg::Sum(e) => {
            check_expr_pushable(e, dialect)?;
            match (e.ty.base, dialect) {
                (Base::Int, SqlDialect::Sqlite) => Ok((true, true)),
                (Base::Int, SqlDialect::Postgres) => Ok((false, true)),
                (Base::Decimal, SqlDialect::Postgres) => Ok((true, true)),
                (Base::Decimal, SqlDialect::Sqlite) => {
                    Err("sum(Decimal) stays in VM on SQLite".to_owned())
                }
                (Base::Float, _) => Err("exact 2^1074 sum(Float) stays in VM".to_owned()),
                _ => Err("unsupported sum type for SQL pushdown".to_owned()),
            }
        }
        Agg::Min(e) | Agg::Max(e) => {
            check_expr_pushable(e, dialect)?;
            check_order_base(e.ty.base, dialect, "min/max")?;
            Ok((false, expr_can_fail(e, dialect)))
        }
        Agg::Mean(_) => Err("exact mean aggregate stays in VM".to_owned()),
        Agg::Variance(_) => Err("exact sample variance stays in VM".to_owned()),
        Agg::Stddev(_) => Err("exact sample stddev stays in VM".to_owned()),
        Agg::Median(_) => Err("median stays in VM".to_owned()),
        Agg::Percentile(_, _) => Err("percentile stays in VM".to_owned()),
    }
}

fn check_win_pushable(win: &Win, dialect: SqlDialect) -> Result<(bool, bool), String> {
    match win {
        Win::RowNumber | Win::Rank => Ok((false, false)),
        Win::Lag(e) | Win::Lead(e) => {
            check_expr_pushable(e, dialect)?;
            Ok((false, expr_can_fail(e, dialect)))
        }
        Win::RunningSum(e) => {
            check_expr_pushable(e, dialect)?;
            match (e.ty.base, dialect) {
                (Base::Int, _) => Ok((false, true)),
                (Base::Decimal, SqlDialect::Postgres) => Ok((true, true)),
                (Base::Decimal, SqlDialect::Sqlite) => {
                    Err("running_sum(Decimal) stays in VM on SQLite".to_owned())
                }
                (Base::Float, _) => Err("exact 2^1074 running_sum(Float) stays in VM".to_owned()),
                _ => Err("unsupported running_sum type for SQL pushdown".to_owned()),
            }
        }
        Win::RollingMean(e, n) => {
            if *n == 0 {
                return Err("rolling_mean window size must be positive".to_owned());
            }
            if i64::try_from(*n - 1).is_err() {
                return Err("rolling_mean window size exceeds i64 range".to_owned());
            }
            if dialect == SqlDialect::Sqlite && *n > MAX_SQLITE_ROLLING_WINDOW {
                return Err(
                    "rolling_mean window size exceeds SQLite exact split-sum bound".to_owned(),
                );
            }
            check_expr_pushable(e, dialect)?;
            let fallible = expr_can_fail(e, dialect);
            match (e.ty.base, dialect) {
                (Base::Int, _) | (Base::Decimal, SqlDialect::Postgres) => Ok((true, fallible)),
                (Base::Decimal, SqlDialect::Sqlite) => {
                    Err("rolling_mean(Decimal) stays in VM on SQLite".to_owned())
                }
                (Base::Float, _) => Err("exact 2^1074 rolling_mean(Float) stays in VM".to_owned()),
                _ => Err("unsupported rolling_mean type for SQL pushdown".to_owned()),
            }
        }
    }
}

fn expr_can_fail(expr: &Expr, dialect: SqlDialect) -> bool {
    match &expr.term {
        Term::Lit(_) | Term::Field(_) => false,
        Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
            expr_can_fail(c, dialect) || expr_can_fail(a, dialect) || expr_can_fail(b, dialect)
        }
        Term::Un(op, a) => {
            expr_can_fail(a, dialect)
                || (dialect == SqlDialect::Postgres && *op == Unary::Neg && a.ty.base == Base::Int)
        }
        Term::Bin(op, a, b) => {
            expr_can_fail(a, dialect)
                || expr_can_fail(b, dialect)
                || (dialect == SqlDialect::Postgres
                    && a.ty.base == Base::Int
                    && matches!(op, Binary::Add | Binary::Sub | Binary::Mul | Binary::Div))
        }
        Term::Interpolate(..) | Term::Bucket(..) | Term::Round(..) => true,
    }
}

pub(crate) fn check_expr_pushable(expr: &Expr, dialect: SqlDialect) -> Result<(), String> {
    match &expr.term {
        Term::Lit(v) => {
            if dialect == SqlDialect::Postgres && v.0.base == Base::Duration {
                return Err(
                    "Duration literal stays in VM on PostgreSQL (bigint/interval representation)"
                        .to_owned(),
                );
            }
            Ok(())
        }
        Term::Field(_) => Ok(()),
        Term::If(c, a, b) => {
            check_expr_pushable(c, dialect)?;
            check_expr_pushable(a, dialect)?;
            check_expr_pushable(b, dialect)
        }
        Term::Un(op, a) => {
            check_expr_pushable(a, dialect)?;
            match op {
                Unary::Not | Unary::Trim | Unary::Lower | Unary::Empty | Unary::Coarsen => Ok(()),
                Unary::Neg => match (a.ty.base, dialect) {
                    (Base::Int | Base::Decimal | Base::Float, SqlDialect::Postgres) => Ok(()),
                    (Base::Float, SqlDialect::Sqlite) => Ok(()),
                    (Base::Int, SqlDialect::Sqlite) => Err(
                        "Int negation stays in VM on SQLite (exact i64 overflow check)".to_owned(),
                    ),
                    (Base::Decimal, SqlDialect::Sqlite) => {
                        Err("Decimal negation stays in VM on SQLite".to_owned())
                    }
                    _ => Err("unsupported negation type".to_owned()),
                },
                Unary::ToDecimal => match dialect {
                    SqlDialect::Postgres => Ok(()),
                    SqlDialect::Sqlite => Err("to_decimal stays in VM on SQLite".to_owned()),
                },
                Unary::ValidateToken => Err("validate_token executes in columnar VM".to_owned()),
                Unary::Upper
                | Unary::Len
                | Unary::Year
                | Unary::Month
                | Unary::Day
                | Unary::Hour
                | Unary::Dow
                | Unary::ToDate
                | Unary::Abs
                | Unary::Floor
                | Unary::Ceil
                | Unary::TryParseInt
                | Unary::TryParseDecimal
                | Unary::TryParseFloat
                | Unary::TryParseBool
                | Unary::TryParseDate
                | Unary::TryParseTimestamp => Err("operator executes in columnar VM".to_owned()),
            }
        }
        Term::Bin(op, a, b) => {
            check_expr_pushable(a, dialect)?;
            check_expr_pushable(b, dialect)?;
            match op {
                Binary::Eq | Binary::Ne => check_eq_key_base(a.ty.base, dialect, "equality"),
                Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                    check_order_base(a.ty.base, dialect, "comparison")
                }
                Binary::And | Binary::Or | Binary::Default | Binary::Contains => Ok(()),
                Binary::StartsWith | Binary::EndsWith => {
                    Err("prefix/suffix predicate executes in columnar VM".to_owned())
                }
                Binary::Mod => Err("remainder operator executes in columnar VM".to_owned()),
                Binary::Add | Binary::Sub => match (a.ty.base, dialect) {
                    (Base::Int, SqlDialect::Postgres) => Ok(()),
                    (Base::Int, SqlDialect::Sqlite) => Err(
                        "Int arithmetic stays in VM on SQLite (exact i64 overflow check)".to_owned(),
                    ),
                    (Base::Decimal, _) => {
                        Err("bounded 128-bit Decimal arithmetic stays in VM".to_owned())
                    }
                    (Base::Float, _) => Err(
                        "Float arithmetic stays in VM (exact IEEE-754 finite/underflow semantics)"
                            .to_owned(),
                    ),
                    (Base::Date | Base::Timestamp | Base::Duration, _) => {
                        Err("temporal arithmetic executes in columnar VM".to_owned())
                    }
                    _ => Err("unsupported arithmetic type".to_owned()),
                },
                Binary::Mul => match (a.ty.base, dialect) {
                    (Base::Int, SqlDialect::Postgres) => Ok(()),
                    (Base::Int, SqlDialect::Sqlite) => Err(
                        "Int multiplication stays in VM on SQLite (exact i64 overflow check)"
                            .to_owned(),
                    ),
                    (Base::Decimal, _) => {
                        Err("exact nearest-even Decimal multiplication stays in VM".to_owned())
                    }
                    (Base::Float, _) => Err(
                        "Float multiplication stays in VM (exact IEEE-754 finite/underflow semantics)"
                            .to_owned(),
                    ),
                    _ => Err("unsupported multiplication type".to_owned()),
                },
                Binary::Div => match (a.ty.base, dialect) {
                    (Base::Int, SqlDialect::Postgres) => Ok(()),
                    (Base::Int, SqlDialect::Sqlite) => {
                        Err("Int division stays in VM on SQLite (exact zero/overflow check)"
                            .to_owned())
                    }
                    (Base::Decimal, _) => {
                        Err("exact nearest-even Decimal division stays in VM".to_owned())
                    }
                    (Base::Float, _) => {
                        Err("Float division stays in VM (exact non-finite guard)".to_owned())
                    }
                    _ => Err("unsupported division type".to_owned()),
                },
            }
        }
        Term::Ter(..) => Err("ternary text operator executes in columnar VM".to_owned()),
        Term::Interpolate(_, _) => Err("string interpolation executes in columnar VM".to_owned()),
        Term::Bucket(_, _) => Err("bucket executes in columnar VM".to_owned()),
        Term::Round(_, _) => Err("Decimal round_to executes in columnar VM".to_owned()),
    }
}
