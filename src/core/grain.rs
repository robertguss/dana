#![forbid(unsafe_code)]

use crate::core::check::{CheckError, CheckErrorKind};
use crate::core::syntax::{
    AggOp, CaseArm, DeriveItem, Expr, ExtHostOp, ExtPrimOp, HostOp, Ident, JoinKind, JoinOn, LTy,
    Plan, PrimOp, Program, RowExpr, Suffixes, TableTy, Ty, WindowFn,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ColGrain {
    #[default]
    Current,
    FannedOut,
    NonAdditiveMean,
}

#[derive(Clone, Copy, Debug, Default)]
struct Grain {
    row: bool,
    fanned: bool,
    mean: bool,
}

impl Grain {
    fn combine(self, other: Self) -> Self {
        Self {
            row: self.row || other.row,
            fanned: self.fanned || other.fanned,
            mean: self.mean || other.mean,
        }
    }

    fn as_column(self) -> Self {
        Self { row: true, ..self }
    }

    fn classification(self) -> ColGrain {
        if self.fanned {
            ColGrain::FannedOut
        } else if self.mean {
            ColGrain::NonAdditiveMean
        } else {
            ColGrain::Current
        }
    }
}

#[derive(Clone, Default)]
struct Table {
    cols: Vec<(Ident, Grain)>,
    keys: Vec<Vec<Ident>>,
    grouped: Vec<Ident>,
    singleton: bool,
}

impl Table {
    fn new(schema: &TableTy) -> Self {
        Self {
            cols: schema
                .cols
                .iter()
                .map(|col| (col.name.clone(), Grain::default().as_column()))
                .collect(),
            ..Self::default()
        }
    }

    fn column(&self, name: &str) -> Grain {
        self.cols
            .iter()
            .find_map(|(col, grain)| (col == name).then_some(*grain))
            .unwrap_or_default()
            .as_column()
    }

    fn put(&mut self, name: Ident, grain: Grain) {
        self.keys.retain(|key| !key.contains(&name));
        if let Some((_, prev)) = self.cols.iter_mut().find(|(col, _)| col == &name) {
            *prev = grain.as_column();
        } else {
            self.cols.push((name, grain.as_column()));
        }
    }

    fn retain(&mut self, keep: impl Fn(&str) -> bool) {
        self.cols.retain(|(name, _)| keep(name));
        self.keys.retain(|key| key.iter().all(|name| keep(name)));
    }

    fn rename(&mut self, pairs: &[(Ident, Ident)]) {
        let rename = |name: &mut Ident| {
            if let Some((_, to)) = pairs.iter().find(|(from, _)| from == name) {
                name.clone_from(to);
            }
        };
        for (name, _) in &mut self.cols {
            rename(name);
        }
        for name in self.keys.iter_mut().flatten() {
            rename(name);
        }
        for name in &mut self.grouped {
            rename(name);
        }
    }

    fn unique_on(&self, columns: &[Ident]) -> bool {
        self.singleton
            || self
                .keys
                .iter()
                .any(|key| key.iter().all(|col| columns.contains(col)))
    }

    fn merge(mut self, other: &Self) -> Self {
        for (name, grain) in &other.cols {
            if let Some((_, prev)) = self.cols.iter_mut().find(|(col, _)| col == name) {
                *prev = prev.combine(*grain);
            } else {
                self.cols.push((name.clone(), *grain));
            }
        }
        self.keys.retain(|key| other.keys.contains(key));
        self.singleton &= other.singleton;
        self
    }
}

#[derive(Clone, Default)]
struct Value {
    grain: Grain,
    table: Option<Table>,
    fields: Vec<Self>,
}

impl Value {
    fn scalar(grain: Grain) -> Self {
        Self {
            grain,
            ..Self::default()
        }
    }

    fn table(table: Table) -> Self {
        Self {
            table: Some(table),
            ..Self::default()
        }
    }

    fn fields(fields: Vec<Self>) -> Self {
        Self {
            fields,
            ..Self::default()
        }
    }

    fn from_type(lty: &LTy) -> Self {
        match &lty.ty {
            Ty::Table(table) => Self::table(Table::new(table)),
            Ty::Tuple(fields) => Self::fields(fields.iter().map(Self::from_type).collect()),
            _ => Self::default(),
        }
    }

    fn merge(mut self, other: Self) -> Self {
        self.grain = self.grain.combine(other.grain);
        self.table = match (self.table, other.table) {
            (Some(left), Some(right)) => Some(left.merge(&right)),
            (left, right) => left.or(right),
        };
        for (index, field) in other.fields.into_iter().enumerate() {
            if let Some(prev) = self.fields.get_mut(index) {
                *prev = std::mem::take(prev).merge(field);
            } else {
                self.fields.push(field);
            }
        }
        self
    }
}

type Env = Vec<(Ident, Value)>;

fn lookup(env: &Env, name: &str) -> Value {
    env.iter()
        .rev()
        .find(|(key, _)| key == name)
        .map_or_else(Value::default, |(_, value)| value.clone())
}

fn primitive(op: &PrimOp, args: &[Grain]) -> Grain {
    let mut output = args.iter().copied().fold(Grain::default(), Grain::combine);
    if let [a, b] = args {
        let multiply = matches!(op, PrimOp::MulInt | PrimOp::MulDec)
            || matches!(op, PrimOp::Ext(ext) if **ext == ExtPrimOp::MulFloat);
        let divide = matches!(op, PrimOp::DivInt | PrimOp::DivDec)
            || matches!(op, PrimOp::Ext(ext) if **ext == ExtPrimOp::DivFloat);
        if a.row
            && b.row
            && ((a.classification() == ColGrain::Current && b.fanned && (multiply || divide))
                || (a.fanned && b.classification() == ColGrain::Current && multiply))
        {
            output.fanned = false;
        }
    }
    output
}

fn aggregate(op: &AggOp, grain: Grain) -> Result<Grain, CheckError> {
    let (kind, message) = match (grain.classification(), op) {
        (ColGrain::FannedOut, AggOp::Sum | AggOp::Mean | AggOp::Stddev | AggOp::Variance) => (
            CheckErrorKind::GrainFanout,
            "aggregate uses a value repeated by row expansion",
        ),
        (ColGrain::NonAdditiveMean, AggOp::Mean) => (
            CheckErrorKind::GrainMean,
            "mean of a previously aggregated mean requires weighting",
        ),
        _ => {
            return Ok(Grain {
                mean: *op == AggOp::Mean,
                ..Grain::default()
            });
        }
    };
    Err(CheckError {
        kind,
        ..CheckError::new(message)
    })
}

fn join_keys(on: &JoinOn) -> (Vec<Ident>, Vec<Ident>) {
    match on {
        JoinOn::SameKeys(keys) => (keys.clone(), keys.clone()),
        JoinOn::Pairs(pairs) => pairs.iter().cloned().unzip(),
    }
}

fn cross_keys(left: &Plan, right: &Plan, on: &JoinOn) -> bool {
    let JoinOn::SameKeys(keys) = on else {
        return false;
    };
    let [key] = keys.as_slice() else { return false };
    let constant = |plan: &Plan| {
        matches!(plan, Plan::Derive { items, .. } if matches!(items.as_slice(),
            [DeriveItem::ColExpr { name, expr }] if name == key &&
                matches!(expr.as_ref(), RowExpr::Lit(_))))
    };
    constant(left) && constant(right)
}

fn join_tables(
    mut left: Table,
    mut right: Table,
    on: &JoinOn,
    suffixes: &Suffixes,
    fan_left: bool,
    fan_right: bool,
) -> Table {
    if let JoinOn::SameKeys(keys) = on {
        right.retain(|col| !keys.iter().any(|key| key == col));
    }
    if let Some((left_suffix, right_suffix)) = suffixes {
        let overlaps: Vec<_> = left
            .cols
            .iter()
            .filter(|(name, _)| right.cols.iter().any(|(other, _)| other == name))
            .map(|(name, _)| name.clone())
            .collect();
        for (table, suffix) in [(&mut left, left_suffix), (&mut right, right_suffix)] {
            let renames: Vec<_> = overlaps
                .iter()
                .map(|name| (name.clone(), format!("{name}{suffix}")))
                .collect();
            table.rename(&renames);
        }
    }
    for (table, fan) in [(&mut left, fan_left), (&mut right, fan_right)] {
        if fan {
            for (_, grain) in &mut table.cols {
                grain.fanned = true;
            }
            table.keys.clear();
        }
    }
    left.cols.extend(right.cols);
    left.keys.extend(right.keys);
    left.singleton &= right.singleton;
    left
}

fn unalign(plan: &Plan) -> &Plan {
    let mut cur = plan;
    while let Plan::Select { input, .. } | Plan::Derive { input, .. } | Plan::Rename { input, .. } =
        cur
    {
        cur = input;
    }
    cur
}

fn full_join_left<'a>(left: &'a Plan, right: &Plan) -> Option<&'a Plan> {
    let join = unalign(left);
    let Plan::Join {
        kind: JoinKind::LeftMany,
        left: a,
        right: b,
        on,
        ..
    } = join
    else {
        return None;
    };
    let Plan::Join {
        kind: JoinKind::Anti,
        left: c,
        right: d,
        on: anti_on,
        ..
    } = unalign(right)
    else {
        return None;
    };
    let (a_keys, b_keys) = join_keys(on);
    let (c_keys, d_keys) = join_keys(anti_on);
    (a == d && b == c && a_keys == d_keys && b_keys == c_keys).then_some(join)
}

struct Checker<'a> {
    program: &'a Program,
    calls: Vec<Ident>,
}

impl Checker<'_> {
    fn call(&mut self, name: &str, args: Vec<Value>) -> Result<Value, CheckError> {
        let Some(fun) = self.program.find_fun(name) else {
            return Ok(Value::default());
        };
        if self.calls.iter().any(|active| active == name) {
            return Ok(args.into_iter().fold(Value::default(), Value::merge));
        }
        self.calls.push(name.to_owned());
        let mut env = fun
            .params
            .iter()
            .map(|(name, _)| name.clone())
            .zip(args)
            .collect();
        let result = self.expr(&fun.body, &mut env);
        self.calls.pop();
        result.map_err(|mut err| {
            if err.function.is_none() {
                err.function = Some(name.to_owned());
            }
            err
        })
    }

    fn row(&mut self, expr: &RowExpr, table: &Table, env: &Env) -> Result<Grain, CheckError> {
        match expr {
            RowExpr::Col(name) => Ok(table.column(name)),
            RowExpr::OuterVar(name) => Ok(lookup(env, name).grain),
            RowExpr::Lit(_) | RowExpr::ConstRef(_) => Ok(Grain::default()),
            RowExpr::Prim { op, args } => {
                let args = args
                    .iter()
                    .map(|arg| self.row(arg, table, env))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(primitive(op, &args))
            }
            RowExpr::CallPure { fn_name, args } => {
                let args = args
                    .iter()
                    .map(|arg| self.row(arg, table, env).map(Value::scalar))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(self.call(fn_name, args)?.grain)
            }
            RowExpr::IfE {
                cond,
                then_br,
                else_br,
            } => Ok(self
                .row(cond, table, env)?
                .combine(self.row(then_br, table, env)?)
                .combine(self.row(else_br, table, env)?)),
            RowExpr::Coalesce {
                opt_expr,
                default_expr,
            } => Ok(self
                .row(opt_expr, table, env)?
                .combine(self.row(default_expr, table, env)?)),
        }
    }

    fn expr(&mut self, mut expr: &Expr, env: &mut Env) -> Result<Value, CheckError> {
        enum Frame<'a> {
            Prim(&'a PrimOp, &'a [Expr]),
            Call(&'a str, &'a [Expr]),
            Branch(Value),
            Binding(usize),
        }

        let base = env.len();
        let result = (|| {
            let mut frames = Vec::new();
            let mut value = loop {
                match expr {
                    Expr::Prim { op, args } if !args.is_empty() => {
                        frames.push(Frame::Prim(op, &args[1..]));
                        expr = &args[0];
                    }
                    Expr::Call { fn_name, args } if !args.is_empty() => {
                        frames.push(Frame::Call(fn_name, &args[1..]));
                        expr = &args[0];
                    }
                    Expr::IfE {
                        cond,
                        then_br,
                        else_br,
                    } => {
                        let condition = self.expr(cond, env)?.grain;
                        let mut then_value = self.expr(then_br, env)?;
                        then_value.grain = then_value.grain.combine(condition);
                        frames.push(Frame::Branch(then_value));
                        expr = else_br;
                    }
                    Expr::LetE {
                        name,
                        lty,
                        bound,
                        body,
                    } => {
                        let mut value = self.expr(bound, env)?;
                        if value.table.is_none() && matches!(lty.ty, Ty::Table(_)) {
                            value.table = Value::from_type(lty).table;
                        }
                        frames.push(Frame::Binding(env.len()));
                        env.push((name.clone(), value));
                        if let Some((var, key)) = asserted_key(bound) {
                            let mut value = lookup(env, var);
                            if let Some(table) = &mut value.table {
                                table.keys.push(key.to_vec());
                            }
                            env.push((var.to_owned(), value));
                        }
                        expr = body;
                    }
                    _ => break self.expr_node(expr, env)?,
                }
            };
            for frame in frames.into_iter().rev() {
                match frame {
                    Frame::Prim(op, tail) => {
                        let values = self.remaining_args(value, tail, env)?;
                        value = primitive_value(op, values)?;
                    }
                    Frame::Call(name, tail) => {
                        let values = self.remaining_args(value, tail, env)?;
                        value = self.call(name, values)?;
                    }
                    Frame::Branch(then_value) => value = then_value.merge(value),
                    Frame::Binding(len) => env.truncate(len),
                }
            }
            Ok(value)
        })();
        env.truncate(base);
        result
    }

    fn expr_node(&mut self, expr: &Expr, env: &mut Env) -> Result<Value, CheckError> {
        Ok(match expr {
            Expr::Var(name) => lookup(env, name),
            Expr::Rel(plan) => Value::table(self.plan(plan, env, None)?),
            Expr::TableLit { schema, rows } => {
                let mut table = Table::new(schema);
                table.singleton = rows.len() <= 1;
                Value::table(table)
            }
            Expr::LetE { .. } | Expr::IfE { .. } => return self.expr(expr, env),
            Expr::CaseE { scrut, arms } => {
                let input = self.expr(scrut, env)?;
                let mut result = Value::default();
                for CaseArm {
                    ctor,
                    binders,
                    body,
                } in arms
                {
                    let prev_len = env.len();
                    env.extend(binders.iter().enumerate().map(|(i, name)| {
                        let value = if ctor == "Ok" || ctor == "Some" {
                            input.clone()
                        } else {
                            input
                                .fields
                                .get(i)
                                .cloned()
                                .unwrap_or_else(|| Value::scalar(input.grain))
                        };
                        (name.clone(), value)
                    }));
                    result = result.merge(self.expr(body, env)?);
                    env.truncate(prev_len);
                }
                result.grain = result.grain.combine(input.grain);
                result
            }
            Expr::Join {
                params, rhs, body, ..
            } => {
                let value = self.expr(body, env)?;
                let prev_len = env.len();
                let actuals = &value.fields;
                env.extend(params.iter().enumerate().map(|(index, (name, lty))| {
                    (
                        name.clone(),
                        actuals
                            .get(index)
                            .cloned()
                            .unwrap_or_else(|| Value::from_type(lty)),
                    )
                }));
                let end = self.expr(rhs, env);
                env.truncate(prev_len);
                end?.merge(value)
            }
            Expr::Call { fn_name, args } => {
                let args = self.args(args, env)?;
                self.call(fn_name, args)?
            }
            Expr::Lam { params, body, .. } => {
                let prev_len = env.len();
                env.extend(
                    params
                        .iter()
                        .map(|(name, lty)| (name.clone(), Value::from_type(lty))),
                );
                let result = self.expr(body, env);
                env.truncate(prev_len);
                result?
            }
            Expr::App { fn_expr, args } => {
                let args = self.args(args, env)?;
                if let Expr::Lam { params, body, .. } = fn_expr.as_ref() {
                    let prev_len = env.len();
                    env.extend(params.iter().map(|(name, _)| name.clone()).zip(args));
                    let result = self.expr(body, env);
                    env.truncate(prev_len);
                    result?
                } else {
                    self.expr(fn_expr, env)?
                        .merge(args.into_iter().fold(Value::default(), Value::merge))
                }
            }
            Expr::Tuple(args) | Expr::Jump { args, .. } => Value::fields(self.args(args, env)?),
            Expr::Ctor { args, .. } => Value::fields(self.args(args, env)?),
            Expr::Proj { tup, idx } => {
                let value = self.expr(tup, env)?;
                value
                    .fields
                    .into_iter()
                    .nth(idx.to_usize_saturating())
                    .unwrap_or_default()
            }
            Expr::Prim { op, args } => primitive_value(op, self.args(args, env)?)?,
            Expr::Host { op, args } => {
                self.args(args, env)?;
                let name = match op {
                    HostOp::ReadCsv(schema) => Some(schema),
                    HostOp::Ext(op) => match op.as_ref() {
                        ExtHostOp::ReadCsvEx { schema, .. }
                        | ExtHostOp::ReadXlsx { schema, .. }
                        | ExtHostOp::ReadJsonl(schema) => Some(schema),
                        ExtHostOp::ReadParquetVerified(schema) => {
                            return Ok(self.schema_table(schema));
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(name) = name {
                    Value::fields(vec![self.schema_table(name), Value::default()])
                } else {
                    match op {
                        HostOp::ReadParquet(schema)
                        | HostOp::ReadArrow(schema)
                        | HostOp::RawSqlQuery {
                            out_schema: schema, ..
                        } => Value::table(Table::new(schema)),
                        _ => Value::default(),
                    }
                }
            }
            Expr::Fail(detail)
            | Expr::Stop {
                detail: Some(detail),
                ..
            } => {
                self.expr(detail, env)?;
                Value::default()
            }
            Expr::Lit(_) | Expr::ConstRef(_) | Expr::Stop { detail: None, .. } => Value::default(),
        })
    }

    fn schema_table(&self, name: &str) -> Value {
        self.program
            .find_schema(name)
            .map_or_else(Value::default, |decl| {
                Value::table(Table::new(&decl.schema))
            })
    }

    fn remaining_args(
        &mut self,
        first: Value,
        rest: &[Expr],
        env: &mut Env,
    ) -> Result<Vec<Value>, CheckError> {
        let mut values = Vec::with_capacity(rest.len() + 1);
        values.push(first);
        for expr in rest {
            values.push(self.expr(expr, env)?);
        }
        Ok(values)
    }

    fn args(&mut self, args: &[Expr], env: &mut Env) -> Result<Vec<Value>, CheckError> {
        args.iter().map(|arg| self.expr(arg, env)).collect()
    }

    fn plan(
        &mut self,
        plan: &Plan,
        env: &mut Env,
        full: Option<&Plan>,
    ) -> Result<Table, CheckError> {
        let child =
            |checker: &mut Self, input: &Plan, env: &mut Env| checker.plan(input, env, full);
        let table = match plan {
            Plan::SourceExpr(expr) => self.expr(expr, env)?.table.unwrap_or_default(),
            Plan::SourceDB { cap, schema, .. } => {
                self.expr(cap, env)?;
                Table::new(schema)
            }
            Plan::Select { input, cols } => {
                let mut table = child(self, input, env)?;
                table.cols = cols
                    .iter()
                    .map(|name| (name.clone(), table.column(name)))
                    .collect();
                table
                    .keys
                    .retain(|key| key.iter().all(|name| cols.contains(name)));
                table
            }
            Plan::Drop { input, cols } => {
                let mut table = child(self, input, env)?;
                table.retain(|name| !cols.iter().any(|col| col == name));
                table
            }
            Plan::Rename { input, pairs } => {
                let mut table = child(self, input, env)?;
                table.rename(pairs);
                table
            }
            Plan::Derive { input, items } => {
                let mut table = child(self, input, env)?;
                let original = table.clone();
                for item in items {
                    match item {
                        DeriveItem::ColExpr { name, expr } => {
                            table.put(name.clone(), self.row(expr, &original, env)?);
                        }
                        DeriveItem::BucketCol { name, source, .. }
                        | DeriveItem::CoarsenCol { name, source, .. } => {
                            table.put(name.clone(), original.column(source));
                        }
                    }
                }
                table
            }
            Plan::Distinct { input, cols }
            | Plan::DedupeBy {
                input, keys: cols, ..
            } => {
                let mut table = child(self, input, env)?;
                for (_, grain) in &mut table.cols {
                    grain.fanned = false;
                }
                table.keys.push(if cols.is_empty() {
                    table.cols.iter().map(|(name, _)| name.clone()).collect()
                } else {
                    cols.clone()
                });
                table
            }
            Plan::Limit { input, n } => {
                let mut table = child(self, input, env)?;
                table.singleton |= n.to_u64().is_some_and(|n| n <= 1);
                table
            }
            Plan::Join {
                kind,
                left,
                right,
                on,
                suffixes,
            } => {
                let l = child(self, left, env)?;
                let r = child(self, right, env)?;
                let (fan_l, fan_r) = if full.is_some_and(|full| std::ptr::eq(full, plan)) {
                    let (left_keys, right_keys) = join_keys(on);
                    (!r.unique_on(&right_keys), !l.unique_on(&left_keys))
                } else if *kind == JoinKind::InnerMany && cross_keys(left, right, on) {
                    (!r.singleton, !l.singleton)
                } else {
                    match kind {
                        JoinKind::Semi | JoinKind::Anti => return Ok(l),
                        JoinKind::InnerMany | JoinKind::LeftMany => (true, false),
                        JoinKind::InnerManyToOne | JoinKind::LeftManyToOne => (false, true),
                        JoinKind::InnerOne | JoinKind::LeftOne => (false, false),
                    }
                };
                let (left_keys, right_keys) = join_keys(on);
                let preserve_left = r.unique_on(&right_keys)
                    || matches!(
                        kind,
                        JoinKind::InnerOne
                            | JoinKind::LeftOne
                            | JoinKind::InnerManyToOne
                            | JoinKind::LeftManyToOne
                    );
                let preserve_right = !matches!(
                    kind,
                    JoinKind::LeftOne | JoinKind::LeftMany | JoinKind::LeftManyToOne
                ) && (l.unique_on(&left_keys) || *kind == JoinKind::InnerOne);
                let mut l = l;
                let mut r = r;
                if !preserve_left {
                    l.keys.clear();
                }
                if !preserve_right {
                    r.keys.clear();
                }
                join_tables(l, r, on, suffixes, fan_l, fan_r)
            }
            Plan::Union { left, right } => {
                let left = self.plan(left, env, full_join_left(left, right))?;
                let mut merged = left.merge(&child(self, right, env)?);
                merged.keys.clear();
                merged.singleton = false;
                merged
            }
            Plan::GroupBy { input, keys } => {
                let mut table = child(self, input, env)?;
                table.grouped.clone_from(keys);
                table
            }
            Plan::Summarize { input, aggs, .. } => {
                let table = child(self, input, env)?;
                let mut output = Table {
                    cols: table
                        .grouped
                        .iter()
                        .map(|name| (name.clone(), Grain::default().as_column()))
                        .collect(),
                    keys: vec![table.grouped.clone()],
                    singleton: table.grouped.is_empty(),
                    ..Table::default()
                };
                for item in aggs {
                    let grain = item
                        .arg
                        .as_ref()
                        .map_or_else(|| Ok(Grain::default()), |arg| self.row(arg, &table, env))?;
                    output.put(item.name.clone(), aggregate(&item.op, grain)?);
                }
                output
            }
            Plan::SummaryPost {
                input,
                derives,
                drops,
            } => {
                let mut table = child(self, input, env)?;
                let original = table.clone();
                for (name, expr, _) in derives {
                    table.put(name.clone(), self.row(expr, &original, env)?);
                }
                table.retain(|name| !drops.iter().any(|drop| drop == name));
                table
            }
            Plan::Window { input, items } => {
                let mut table = child(self, input, env)?;
                for item in items {
                    let grain = match &item.win_fn {
                        WindowFn::Lag { col, .. }
                        | WindowFn::Lead { col, .. }
                        | WindowFn::RunningSum { col } => table.column(col),
                        WindowFn::RowNumber
                        | WindowFn::Rank { .. }
                        | WindowFn::RollingMean { .. } => Grain::default(),
                    };
                    table.put(item.name.clone(), grain);
                }
                table
            }
            Plan::Unnest { input, col, .. } => {
                let mut table = child(self, input, env)?;
                for (name, grain) in &mut table.cols {
                    grain.fanned = name != col;
                }
                table.keys.clear();
                table.singleton = false;
                table
            }
            Plan::PivotLonger {
                input,
                cols,
                names_to,
                values_to,
                ..
            } => {
                let mut table = child(self, input, env)?;
                let mean = cols.iter().any(|name| table.column(name).mean);
                table.retain(|name| !cols.iter().any(|col| col == name));
                for (_, grain) in &mut table.cols {
                    grain.fanned = true;
                }
                table.put(names_to.clone(), Grain::default());
                table.put(
                    values_to.clone(),
                    Grain {
                        mean,
                        ..Grain::default()
                    },
                );
                table.keys.clear();
                table.singleton = false;
                table
            }
            Plan::PivotWider {
                input,
                names_from,
                values_from,
                static_cols,
                ..
            } => {
                let mut table = child(self, input, env)?;
                let grain = table.column(values_from);
                table.retain(|name| name != names_from && name != values_from);
                for name in static_cols {
                    table.put(name.clone(), grain);
                }
                table
            }
            Plan::FillGaps { input, .. } => {
                let mut table = child(self, input, env)?;
                table.singleton = false;
                table.keys.clear();
                table
            }
            Plan::Pseudonymize {
                input, secret, col, ..
            } => {
                self.expr(secret, env)?;
                let mut table = child(self, input, env)?;
                table.keys.retain(|key| !key.contains(col));
                table
            }
            Plan::Redact { input, col, .. } => {
                let mut table = child(self, input, env)?;
                table.put(col.clone(), Grain::default());
                table
            }
            Plan::Shuffle { input, seed } => {
                self.expr(seed, env)?;
                child(self, input, env)?
            }
            Plan::Filter { input, .. }
            | Plan::Sort { input, .. }
            | Plan::SuppressSmallGroups { input, .. }
            | Plan::SuppressSmallCells { input, .. }
            | Plan::Crosstab { input, .. } => child(self, input, env)?,
        };
        Ok(table)
    }
}

fn primitive_value(op: &PrimOp, values: Vec<Value>) -> Result<Value, CheckError> {
    if let PrimOp::Ext(op) = op {
        match op.as_ref() {
            ExtPrimOp::TableColSum(col)
            | ExtPrimOp::TableColMean(col)
            | ExtPrimOp::TableColStddev(col) => {
                let agg = match op.as_ref() {
                    ExtPrimOp::TableColSum(_) => AggOp::Sum,
                    ExtPrimOp::TableColMean(_) => AggOp::Mean,
                    _ => AggOp::Stddev,
                };
                let grain = values
                    .first()
                    .and_then(|v| v.table.as_ref())
                    .map_or_else(Grain::default, |table| table.column(col));
                return aggregate(&agg, grain).map(Value::scalar);
            }
            ExtPrimOp::TableCoerce(schema) => {
                let mut value = values.into_iter().next().unwrap_or_default();
                if let Some(table) = &mut value.table {
                    table.cols = schema
                        .cols
                        .iter()
                        .map(|col| (col.name.clone(), table.column(&col.name)))
                        .collect();
                }
                return Ok(value);
            }
            ExtPrimOp::TableFirstBang(_) | ExtPrimOp::TableRowsToList(_) => {
                let table = values
                    .into_iter()
                    .next()
                    .and_then(|v| v.table)
                    .unwrap_or_default();
                return Ok(Value::fields(
                    table
                        .cols
                        .into_iter()
                        .map(|(_, grain)| Value::scalar(grain))
                        .collect(),
                ));
            }
            ExtPrimOp::RecordField { field_idx, .. } => {
                return Ok(values
                    .into_iter()
                    .next()
                    .and_then(|v| v.fields.into_iter().nth(field_idx.to_usize_saturating()))
                    .unwrap_or_default());
            }
            _ => {}
        }
    }
    if matches!(
        op,
        PrimOp::UpcastLTy(_) | PrimOp::SomeVal(_) | PrimOp::OkVal(_)
    ) {
        return Ok(values.into_iter().next().unwrap_or_default());
    }
    let grains: Vec<_> = values.iter().map(|v| v.grain).collect();
    Ok(Value::scalar(primitive(op, &grains)))
}

fn asserted_key(expr: &Expr) -> Option<(&str, &[Ident])> {
    let Expr::Prim {
        op: PrimOp::PromiseUnique(key),
        args,
    } = expr
    else {
        return None;
    };
    let [Expr::Var(var)] = args.as_slice() else {
        return None;
    };
    Some((var, key))
}

pub(crate) fn check_program_grain(program: &Program) -> Result<(), CheckError> {
    let mut checker = Checker {
        program,
        calls: Vec::new(),
    };
    for fun in &program.funs {
        checker.call(
            &fun.name,
            fun.params
                .iter()
                .map(|(_, lty)| Value::from_type(lty))
                .collect(),
        )?;
    }
    Ok(())
}
