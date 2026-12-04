//! Walk checked surface IR. Track value dependencies separately from row and order
//! dependencies so a dropped sensitive selector cannot make a sink look public.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{ColumnLineageEdge, DatasetFields, merge_tag_vecs, push_unique_edge};
use crate::check::CheckedProgram;
use crate::core::check::{
    build_joined_cols, ensure_option_scalar, join_confined_path, numeric_core_of_scalar,
    quarantine_bad_row_table_ty,
};
use crate::core::syntax::{
    AggKind, AggOp, ColSpec, HostOp, JoinKind, JoinOn, LTy, Literal, PrimOp, ScalarTy,
    SuppressMode, TableTy, TagSet, Ty, WindowFn,
};
use crate::runtime::ir::{
    ExecAggOp, ExecDeriveItem, ExecExpr, ExecHostOp, ExecPattern, ExecPlan, ExecPrimOp,
    ExecProgram, ExecRowExpr,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Transform {
    Direct,
    Expression,
    Aggregation,
    Filter,
    Sort,
    GroupBy,
    Join,
    Window,
    Conditional,
    Masking,
}

impl Transform {
    fn indirect(self) -> bool {
        matches!(
            self,
            Self::Filter
                | Self::Sort
                | Self::GroupBy
                | Self::Join
                | Self::Window
                | Self::Conditional
        )
    }

    fn label(self) -> &'static str {
        match self {
            Self::Direct => "DIRECT",
            Self::Expression => "EXPRESSION",
            Self::Aggregation => "AGGREGATION",
            Self::Filter => "FILTER",
            Self::Sort => "SORT",
            Self::GroupBy => "GROUP_BY",
            Self::Join => "JOIN",
            Self::Window => "WINDOW",
            Self::Conditional => "CONDITIONAL",
            Self::Masking => "MASKING",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Origin {
    dataset: String,
    field: String,
    tags: Vec<String>,
    transform: Transform,
    masked: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Flow {
    origins: BTreeSet<Origin>,
    tags: TagSet,
}

impl Flow {
    fn source(dataset: &str, field: &str, tags: &TagSet) -> Self {
        Self {
            origins: BTreeSet::from([Origin {
                dataset: dataset.to_string(),
                field: field.to_string(),
                tags: tags.elems().to_vec(),
                transform: Transform::Direct,
                masked: false,
            }]),
            tags: tags.clone(),
        }
    }

    fn include(&mut self, other: &Self) {
        self.origins.extend(other.origins.iter().cloned());
        self.tags = self.tags.union(&other.tags);
    }

    fn transformed(mut self, transform: Transform) -> Self {
        self.origins = self
            .origins
            .into_iter()
            .map(|mut o| {
                // A later identity expr does not cause the underlying mask to be forgotten.
                if transform != Transform::Direct
                    && (transform.indirect() || !o.transform.indirect())
                {
                    o.transform = transform;
                }
                o.masked |= transform == Transform::Masking;
                o
            })
            .collect();
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Column {
    spec: ColSpec,
    flow: Flow,
}

impl Column {
    fn new(spec: ColSpec, mut flow: Flow) -> Self {
        flow.tags = spec.tags.clone();
        Self { spec, flow }
    }

    fn set_tags(&mut self, tags: TagSet) {
        self.spec.tags = tags.clone();
        self.flow.tags = tags;
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Table {
    cols: Vec<Column>,
    row: Flow,
    order: Flow,
    outer: Flow,
    grouped: Vec<String>,
    summarized: bool,
}

impl Table {
    fn from_type(tt: &TableTy, dataset: Option<&str>) -> Self {
        let implicit = tt.row_tags.union(&tt.order_tags);
        Self {
            cols: tt
                .cols
                .iter()
                .map(|c| {
                    let flow = dataset.map_or_else(Flow::default, |ds| {
                        Flow::source(ds, &c.name, &c.tags.union(&implicit))
                    });
                    Column::new(c.clone(), flow)
                })
                .collect(),
            row: Flow {
                tags: tt.row_tags.clone(),
                ..Flow::default()
            },
            order: Flow {
                tags: tt.order_tags.clone(),
                ..Flow::default()
            },
            grouped: tt.grouped_by.clone().unwrap_or_default(),
            summarized: tt.summarized,
            ..Self::default()
        }
    }

    /// Let/continuation/function annotations and table coercions come from the checker.
    /// Use their layout and tag sets, not a search through unrelated lexical scopes.
    fn apply_type(&mut self, tt: &TableTy) {
        let mut old = std::mem::take(&mut self.cols);
        self.cols = tt
            .cols
            .iter()
            .map(|spec| {
                let flow = old
                    .iter()
                    .position(|col| col.spec.name == spec.name)
                    .map_or_else(Flow::default, |i| old.remove(i).flow);
                Column::new(spec.clone(), flow)
            })
            .collect();
        self.row.tags = tt.row_tags.clone();
        self.order.tags = tt.order_tags.clone();
        self.grouped = tt.grouped_by.clone().unwrap_or_default();
        self.summarized = tt.summarized;
    }

    fn find(&self, name: &str) -> Option<&Column> {
        self.cols.iter().find(|c| c.spec.name == name)
    }

    fn flow(&self, name: &str) -> Flow {
        self.find(name)
            .map_or_else(Flow::default, |c| c.flow.clone())
    }

    fn by_names<'a>(&self, names: impl IntoIterator<Item = &'a String>) -> Flow {
        let mut out = Flow::default();
        for c in names {
            if let Some(col) = self.find(c) {
                out.include(&col.flow);
            }
        }
        out
    }

    fn effective(&self, field: &Column) -> Flow {
        let mut flow = field.flow.clone();
        flow.include(&self.row);
        flow.include(&self.order);
        flow.include(&self.outer);
        flow
    }

    fn all_flow(&self) -> Flow {
        let mut flow = self.row.clone();
        flow.include(&self.order);
        flow.include(&self.outer);
        for col in &self.cols {
            flow.include(&col.flow);
        }
        flow
    }

    fn upsert(&mut self, col: Column) {
        if let Some(existing) = self.cols.iter_mut().find(|c| c.spec.name == col.spec.name) {
            *existing = col;
        } else {
            self.cols.push(col);
        }
    }

    fn clear_grouping(&mut self) {
        self.grouped.clear();
        self.summarized = false;
        for c in &mut self.cols {
            c.spec.agg_kind = AggKind::Raw;
        }
    }

    fn unsummarize(&mut self) {
        if self.summarized {
            self.clear_grouping();
        }
    }

    fn merge(mut self, rhs: Self) -> Self {
        self.row.include(&rhs.row);
        self.order.include(&rhs.order);
        self.outer.include(&rhs.outer);
        for col in rhs.cols {
            if let Some(existing) = self.cols.iter_mut().find(|c| c.spec.name == col.spec.name) {
                existing.flow.include(&col.flow);
                existing.spec.tags = existing.flow.tags.clone();
            } else {
                self.cols.push(col);
            }
        }
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Cap {
    ReadDb(String),
    WriteDb(String, String),
    WriteFiles(String),
    Console,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
enum Value {
    #[default]
    Unknown,
    Scalar(Flow, Option<String>),
    Table(Table),
    Tuple(Vec<Self>),
    Ctor {
        variants: BTreeMap<String, Vec<Self>>,
        discriminant: Flow,
    },
    List(Box<Self>),
    Map(Vec<(Option<String>, Self)>),
    Cap(Cap),
}

impl Value {
    fn ctor(name: &str, args: Vec<Self>) -> Self {
        Self::Ctor {
            variants: BTreeMap::from([(name.to_string(), args)]),
            discriminant: Flow::default(),
        }
    }

    fn host_result(ok: Self, discriminant: Flow) -> Self {
        Self::Ctor {
            variants: BTreeMap::from([
                ("Ok".to_string(), vec![ok]),
                (
                    "Err".to_string(),
                    vec![Self::Scalar(discriminant.clone(), None)],
                ),
            ]),
            discriminant,
        }
    }

    fn table(self) -> Option<Table> {
        if let Self::Table(t) = self {
            Some(t)
        } else {
            None
        }
    }

    fn text(&self) -> Option<&str> {
        if let Self::Scalar(flow, text) = self
            && flow.tags.is_empty()
        {
            text.as_deref()
        } else {
            None
        }
    }

    fn flow(&self) -> Flow {
        let mut flow = Flow::default();
        match self {
            Self::Scalar(f, _) => return f.clone(),
            Self::Table(t) => return t.all_flow(),
            Self::Tuple(items) => {
                for v in items {
                    flow.include(&v.flow());
                }
            }
            Self::Ctor {
                variants,
                discriminant,
            } => {
                flow.include(discriminant);
                for v in variants.values().flatten() {
                    flow.include(&v.flow());
                }
            }
            Self::List(item) => return item.flow(),
            Self::Map(items) => {
                for (_, v) in items {
                    flow.include(&v.flow());
                }
            }
            Self::Unknown | Self::Cap(_) => {}
        }
        flow
    }

    fn add_control(&mut self, control: &Flow) {
        match self {
            Self::Table(t) => t.outer.include(control),
            Self::Scalar(flow, text) => {
                flow.include(control);
                if !control.origins.is_empty() || !control.tags.is_empty() {
                    *text = None;
                }
            }
            Self::Tuple(items) => items.iter_mut().for_each(|v| v.add_control(control)),
            Self::Ctor {
                variants,
                discriminant,
            } => {
                discriminant.include(control);
                variants
                    .values_mut()
                    .flatten()
                    .for_each(|v| v.add_control(control));
            }
            Self::List(item) => item.add_control(control),
            Self::Map(items) => items.iter_mut().for_each(|(_, v)| v.add_control(control)),
            Self::Unknown | Self::Cap(_) => {}
        }
    }

    fn merge(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Unknown, x) | (x, Self::Unknown) => x,
            (Self::Table(a), Self::Table(b)) => Self::Table(a.merge(b)),
            (Self::Scalar(mut a, x), Self::Scalar(b, y)) => {
                a.include(&b);
                Self::Scalar(a, if x == y { x } else { None })
            }
            (Self::Tuple(a), Self::Tuple(b)) => Self::Tuple(merge_values(a, b)),
            (
                Self::Ctor {
                    variants: mut a,
                    mut discriminant,
                },
                Self::Ctor {
                    variants: b,
                    discriminant: right,
                },
            ) => {
                discriminant.include(&right);
                for (key, vals) in b {
                    let vals = merge_values(a.remove(&key).unwrap_or_default(), vals);
                    a.insert(key, vals);
                }
                Self::Ctor {
                    variants: a,
                    discriminant,
                }
            }
            (Self::List(a), Self::List(b)) => Self::List(Box::new(a.merge(*b))),
            (Self::Map(mut a), Self::Map(b)) => {
                for (key, val) in b {
                    if let Some((_, old)) = a.iter_mut().find(|(k, _)| key.is_some() && *k == key) {
                        *old = std::mem::take(old).merge(val);
                    } else {
                        a.push((key, val));
                    }
                }
                Self::Map(a)
            }
            (a, b) if a == b => a,
            _ => Self::Unknown,
        }
    }

    fn missing_table(&self, ty: &Ty) -> bool {
        match (self, ty) {
            (Self::Table(_), Ty::Table(_) | Ty::DynamicTable(_)) => false,
            (Self::Tuple(values), Ty::Tuple(types)) => types.iter().enumerate().any(|(i, ty)| {
                values
                    .get(i)
                    .unwrap_or(&Self::Unknown)
                    .missing_table(&ty.ty)
            }),
            (Self::Ctor { variants, .. }, Ty::Result { ok_ty, err_ty }) => {
                [("Ok", ok_ty), ("Err", err_ty)].iter().any(|(key, ty)| {
                    variants
                        .get(*key)
                        .and_then(|v| v.first())
                        .is_some_and(|v| v.missing_table(ty))
                })
            }
            (Self::Ctor { variants, .. }, Ty::Option(inner)) => variants
                .get("Some")
                .and_then(|v| v.first())
                .is_some_and(|v| v.missing_table(inner)),
            (_, ty) => has_table(ty),
        }
    }

    fn apply_type(&mut self, ty: &LTy) {
        self.apply_inner(&ty.ty, &ty.tags);
    }

    fn apply_inner(&mut self, ty: &Ty, tags: &TagSet) {
        match (&mut *self, ty) {
            (Self::Table(t), Ty::Table(tt)) => {
                t.apply_type(tt);
                t.outer.tags = t.outer.tags.union(tags);
            }
            (_, Ty::Table(tt)) => {
                let mut table = Table::from_type(tt, None);
                table.outer.tags = tags.clone();
                *self = Self::Table(table);
            }
            (Self::Tuple(items), Ty::Tuple(types)) => {
                for (value, ty) in items.iter_mut().zip(types) {
                    value.apply_type(ty);
                }
            }
            (Self::Ctor { variants, .. }, Ty::Result { ok_ty, err_ty }) => {
                for (name, branch_ty) in [("Ok", ok_ty), ("Err", err_ty)] {
                    if let Some(v) = variants.get_mut(name).and_then(|args| args.first_mut()) {
                        v.apply_inner(branch_ty, tags);
                    }
                }
            }
            (Self::Ctor { variants, .. }, Ty::Option(inner)) => {
                if let Some(v) = variants.get_mut("Some").and_then(|args| args.first_mut()) {
                    v.apply_inner(inner, tags);
                }
            }
            (Self::Scalar(flow, _), _) => flow.tags = flow.tags.union(tags),
            (Self::Unknown, _) => {
                if let Some(cap) = cap_type(ty) {
                    *self = Self::Cap(cap);
                }
            }
            _ => {}
        }
    }
}

fn merge_values(mut a: Vec<Value>, b: Vec<Value>) -> Vec<Value> {
    a.resize_with(a.len().max(b.len()), Value::default);
    for (slot, incoming) in a.iter_mut().zip(b) {
        *slot = std::mem::take(slot).merge(incoming);
    }
    a
}

fn cap_type(ty: &Ty) -> Option<Cap> {
    match ty {
        Ty::ReadDB(db) | Ty::RawReadDB(db) => Some(Cap::ReadDb(db.clone())),
        Ty::WriteTable { db, table_name, .. } => Some(Cap::WriteDb(db.clone(), table_name.clone())),
        Ty::WriteFiles { root, .. } => Some(Cap::WriteFiles(root.clone())),
        Ty::Console(_) => Some(Cap::Console),
        _ => None,
    }
}

type Env = HashMap<String, Value>;

pub(super) struct Graph<'a> {
    pub edges: &'a mut Vec<(String, String, String)>,
    pub columns: &'a mut Vec<ColumnLineageEdge>,
    pub inputs: &'a mut DatasetFields,
    pub outputs: &'a mut DatasetFields,
    pub incomplete: &'a mut BTreeSet<String>,
}

struct Walk<'a, 'g, 'out> {
    prog: &'a ExecProgram,
    symbols: &'a HashMap<String, String>,
    stack: Vec<String>,
    call_sites: Vec<usize>,
    control: Flow,
    joins: HashMap<String, Vec<Value>>,
    sites: HashMap<usize, usize>,
    graph: &'g mut Graph<'out>,
}

pub(super) fn extract(
    root_functions: &[String],
    checked: &CheckedProgram,
    symbols: &HashMap<String, String>,
    graph: &mut Graph<'_>,
) {
    // Imported functions are checked in the same program; traverse their actual bodies when called.
    // Only root functions are independent entry points for this scanned file.
    for name in root_functions {
        let Some(fun) = checked.exec.find_fun(name) else {
            continue;
        };
        let label = symbols.get(&fun.name).unwrap_or(&fun.name).clone();
        let mut walk = Walk {
            prog: &checked.exec,
            symbols,
            stack: vec![label.clone()],
            call_sites: Vec::new(),
            control: Flow {
                tags: fun.pc.clone(),
                ..Flow::default()
            },
            joins: HashMap::new(),
            sites: HashMap::new(),
            graph,
        };
        let mut env = Env::new();
        for (name, lty) in &fun.params {
            let ds = format!("param:{label}:{name}");
            let mut val = match &lty.ty {
                Ty::Table(tt) => Value::Table(Table::from_type(tt, Some(&ds))),
                scalar_ty => cap_type(scalar_ty).map_or_else(
                    || Value::Scalar(Flow::source(&ds, "value", &lty.effective_tags()), None),
                    Value::Cap,
                ),
            };
            val.apply_type(lty);
            env.insert(name.clone(), val);
        }
        let mut result = walk.expr(&fun.body, &mut env);
        if result.missing_table(&fun.ret.ty) {
            walk.mark_incomplete("unresolved checked return value");
        }
        result.apply_type(&fun.ret);
        walk.record_returns(result, &label);
    }
}

fn has_table(ty: &Ty) -> bool {
    match ty {
        Ty::Table(_) | Ty::DynamicTable(_) => true,
        Ty::Result { ok_ty, err_ty } => has_table(ok_ty) || has_table(err_ty),
        Ty::Option(inner) => has_table(inner),
        Ty::Tuple(types) => types.iter().any(|ty| has_table(&ty.ty)),
        _ => false,
    }
}

fn bind_pattern(pattern: &ExecPattern, value: &Value, env: &mut Env) {
    match pattern {
        ExecPattern::Bind(name) => {
            env.insert(name.clone(), value.clone());
        }
        ExecPattern::Tuple(pats) => {
            let items = if let Value::Tuple(items) = value {
                items.as_slice()
            } else {
                &[]
            };
            for (i, pat) in pats.iter().enumerate() {
                bind_pattern(pat, items.get(i).unwrap_or(&Value::Unknown), env);
            }
        }
        ExecPattern::Ctor { ctor, args } => {
            let items = if let Value::Ctor { variants, .. } = value {
                variants.get(ctor).map_or(&[][..], Vec::as_slice)
            } else {
                &[]
            };
            for (i, pat) in args.iter().enumerate() {
                bind_pattern(pat, items.get(i).unwrap_or(&Value::Unknown), env);
            }
        }
        ExecPattern::List(pats) => {
            let item = if let Value::List(item) = value {
                item
            } else {
                &Value::Unknown
            };
            for pat in pats {
                bind_pattern(pat, item, env);
            }
        }
        ExecPattern::Wildcard | ExecPattern::Lit(_) | ExecPattern::Atom(_) => {}
    }
}

impl Walk<'_, '_, '_> {
    fn mark_incomplete(&mut self, reason: &str) {
        if let Some(label) = self.stack.last() {
            self.graph.incomplete.insert(format!("{label}: {reason}"));
        }
    }

    fn site_id<T>(&mut self, node: &T) -> usize {
        let key = std::ptr::from_ref(node).addr();
        let next = self.sites.len() + 1;
        *self.sites.entry(key).or_insert(next)
    }

    fn unknown_dataset<T>(&mut self, kind: &str, node: &T) -> String {
        let id = self.site_id(node);
        let callers = self
            .call_sites
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("/");
        format!("unresolved:{kind}:{}:{callers}/{id}", self.stack.join("/"))
    }

    fn record_field(&mut self, dest: &str, name: &str, flow: &Flow) {
        let fields = self.graph.outputs.entry(dest.to_string()).or_default();
        let tags = flow.tags.elems();
        let sink_tags = fields.entry(name.to_string()).or_default();
        *sink_tags = merge_tag_vecs(sink_tags, tags);
        for origin in &flow.origins {
            // Record real self edges, e.g. read/transform/write the same database table.
            let edge = ColumnLineageEdge {
                from_dataset: origin.dataset.clone(),
                from_col: origin.field.clone(),
                to_dataset: dest.to_string(),
                to_col: name.to_string(),
                source_tags: origin.tags.clone(),
                sink_tags: tags.to_vec(),
                transform: origin.transform.label().to_string(),
                masked: origin.masked,
            };
            if !self.graph.columns.contains(&edge) {
                self.graph.columns.push(edge);
            }
            let label = if tags.is_empty() {
                if origin.masked && !origin.tags.is_empty() {
                    "declassified".to_string()
                } else {
                    origin.transform.label().to_ascii_lowercase()
                }
            } else {
                format!("[{}]", tags.join(","))
            };
            push_unique_edge(
                self.graph.edges,
                origin.dataset.clone(),
                dest.to_string(),
                label,
            );
        }
    }

    fn record_table(&mut self, dest: &str, t: &Table) {
        for col in &t.cols {
            let mut flow = t.effective(col);
            flow.include(&self.control);
            self.record_field(dest, &col.spec.name, &flow);
        }
    }

    fn record_returns(&mut self, value: Value, label: &str) {
        match value {
            Value::Table(t) => self.record_table(label, &t),
            Value::Tuple(items) => {
                for (i, val) in items.into_iter().enumerate() {
                    self.record_returns(val, &format!("{label}.{i}"));
                }
            }
            Value::Ctor { mut variants, .. } => {
                for ctor in ["Ok", "Some"] {
                    if let Some(args) = variants.remove(ctor) {
                        for val in args {
                            self.record_returns(val, label);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn register_input(&mut self, ds: &str, tt: &TableTy) {
        let fields = self.graph.inputs.entry(ds.to_string()).or_default();
        for c in &tt.cols {
            let tags = c.tags.union(&tt.row_tags).union(&tt.order_tags);
            let prev = fields.entry(c.name.clone()).or_default();
            *prev = merge_tag_vecs(prev, tags.elems());
        }
    }

    fn expr(&mut self, expr: &ExecExpr, env: &mut Env) -> Value {
        // Tail lets are common after surface lowering. Consume them without recursion.
        let mut cur = expr;
        while let ExecExpr::LetE {
            name,
            lty,
            bound,
            body,
        } = cur
        {
            let mut val = self.expr(bound, env);
            if val.missing_table(&lty.ty) {
                self.mark_incomplete("unresolved checked table expression");
            }
            val.apply_type(lty);
            env.insert(name.clone(), val);
            cur = body;
        }
        match cur {
            ExecExpr::Var(v) => env.get(v).cloned().unwrap_or_default(),
            ExecExpr::Lit(lit) => Self::literal(lit),
            ExecExpr::ConstRef(name) => {
                self.prog.find_const(name).map_or_else(Value::default, |c| {
                    let mut value = Self::literal(&c.value);
                    value.apply_type(&c.lty);
                    value
                })
            }
            ExecExpr::TableLit { schema, .. } => Value::Table(Table::from_type(schema, None)),
            ExecExpr::Rel(plan) => self
                .plan(plan, env)
                .map_or_else(Value::default, Value::Table),
            ExecExpr::LetE { .. } => unreachable!("consumed let chain"),
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                let cond = self
                    .expr(cond, env)
                    .flow()
                    .transformed(Transform::Conditional);
                let mut a = self.with_control(&cond, |w| w.expr(then_br, &mut env.clone()));
                let b = self.with_control(&cond, |w| w.expr(else_br, &mut env.clone()));
                a = a.merge(b);
                a.add_control(&cond);
                a
            }
            ExecExpr::CaseE { scrut, arms } => {
                let val = self.expr(scrut, env);
                let mut out = Value::Unknown;
                let cond = match &val {
                    // Matching the tag does not read any successful payload columns.
                    Value::Ctor { discriminant, .. } => {
                        discriminant.clone().transformed(Transform::Conditional)
                    }
                    _ => val.flow().transformed(Transform::Conditional),
                };
                for arm in arms {
                    if let (ExecPattern::Ctor { ctor, .. }, Value::Ctor { variants, .. }) =
                        (&arm.pattern, &val)
                        && !variants.contains_key(ctor)
                    {
                        continue;
                    }
                    let mut scope = env.clone();
                    bind_pattern(&arm.pattern, &val, &mut scope);
                    out = out.merge(self.with_control(&cond, |w| w.expr(&arm.body, &mut scope)));
                }
                out.add_control(&cond);
                out
            }
            ExecExpr::Host { op, args } => {
                let vals = args.iter().map(|a| self.expr(a, env)).collect::<Vec<_>>();
                self.host(cur, op, &vals)
            }
            ExecExpr::Tuple(items) => {
                Value::Tuple(items.iter().map(|e| self.expr(e, env)).collect())
            }
            ExecExpr::Ctor {
                ctor_name, args, ..
            } => Value::ctor(ctor_name, args.iter().map(|e| self.expr(e, env)).collect()),
            ExecExpr::Proj { tup, idx } => {
                let val = self.expr(tup, env);
                if let Value::Tuple(items) = val
                    && let Some(i) = idx.to_u64().and_then(|n| usize::try_from(n).ok())
                {
                    return items.into_iter().nth(i).unwrap_or_default();
                }
                Value::Unknown
            }
            ExecExpr::Prim { op, args } => {
                let vals = args.iter().map(|e| self.expr(e, env)).collect::<Vec<_>>();
                Self::prim(op, vals)
            }
            ExecExpr::Call { fn_name, args } => {
                let vals = args.iter().map(|e| self.expr(e, env)).collect::<Vec<_>>();
                self.call(cur, fn_name, vals)
            }
            ExecExpr::App { fn_expr, args } => {
                let vals = args.iter().map(|e| self.expr(e, env)).collect::<Vec<_>>();
                if let ExecExpr::Lam {
                    params, body, ret, ..
                } = fn_expr.as_ref()
                {
                    let mut local = env.clone();
                    for ((name, lty), mut v) in params.iter().zip(vals) {
                        v.apply_type(lty);
                        local.insert(name.clone(), v);
                    }
                    let mut out = self.expr(body, &mut local);
                    out.apply_type(ret);
                    out
                } else {
                    self.expr(fn_expr, env);
                    self.mark_incomplete("dynamic function application");
                    Value::Unknown
                }
            }
            ExecExpr::Join {
                label,
                params,
                rhs,
                body,
            } => {
                let out = self.expr(body, &mut env.clone());
                let Some(args) = self.joins.remove(label) else {
                    return out;
                };
                let mut scope = env.clone();
                for ((name, lty), mut val) in params.iter().zip(args) {
                    val.apply_type(lty);
                    scope.insert(name.clone(), val);
                }
                out.merge(self.expr(rhs, &mut scope))
            }
            ExecExpr::Jump { label, args } => {
                let vals = args
                    .iter()
                    .map(|e| {
                        let mut val = self.expr(e, env);
                        val.add_control(&self.control);
                        val
                    })
                    .collect();
                let entry = self.joins.entry(label.clone()).or_default();
                *entry = merge_values(std::mem::take(entry), vals);
                Value::Unknown
            }
            ExecExpr::ForLoop {
                item_var,
                iter_expr,
                state_vars,
                body,
                after,
            } => {
                let iter = self.expr(iter_expr, env);
                let mut scope = env.clone();
                let control = iter.flow().transformed(Transform::Conditional);
                if let Value::List(item) = iter {
                    scope.insert(item_var.clone(), *item);
                }
                self.loop_body(state_vars, body, None, &control, &mut scope);
                self.expr(after, &mut scope)
            }
            ExecExpr::WhileLoop {
                cond,
                state_vars,
                body,
                after,
            } => {
                let mut scope = env.clone();
                self.loop_body(state_vars, body, Some(cond), &Flow::default(), &mut scope);
                self.expr(after, &mut scope)
            }
            ExecExpr::Assert { cond, .. }
            | ExecExpr::Fail(cond)
            | ExecExpr::Stop {
                detail: Some(cond), ..
            } => {
                self.expr(cond, env);
                Value::Unknown
            }
            ExecExpr::Lam { .. }
            | ExecExpr::Stop { detail: None, .. }
            | ExecExpr::CheckPromise { .. } => Value::Unknown,
        }
    }

    fn loop_body(
        &mut self,
        state: &[(String, LTy)],
        body: &ExecExpr,
        condition: Option<&ExecExpr>,
        initial_control: &Flow,
        scope: &mut Env,
    ) {
        let old_break = self.joins.remove("__break");
        let old_continue = self.joins.remove("__continue");
        for _ in 0..(state.len() + 1).clamp(2, 32) {
            let mut control = initial_control.clone();
            if let Some(cond) = condition {
                control.include(
                    &self
                        .expr(cond, scope)
                        .flow()
                        .transformed(Transform::Conditional),
                );
            }
            let vals = match self.with_control(&control, |w| w.expr(body, &mut scope.clone())) {
                Value::Tuple(vals) => vals,
                _ => Vec::new(),
            };
            let vals = merge_values(vals, self.joins.remove("__continue").unwrap_or_default());
            let vals = merge_values(vals, self.joins.remove("__break").unwrap_or_default());
            let mut changed = false;
            for ((name, lty), mut value) in state.iter().zip(vals) {
                value.add_control(&control);
                let slot = scope.entry(name.clone()).or_default();
                let mut next = slot.clone().merge(value);
                next.apply_type(lty);
                changed |= *slot != next;
                *slot = next;
            }
            if !changed {
                if let Some(v) = old_break {
                    self.joins.insert("__break".to_string(), v);
                }
                if let Some(v) = old_continue {
                    self.joins.insert("__continue".to_string(), v);
                }
                return;
            }
        }
        if let Some(v) = old_break {
            self.joins.insert("__break".to_string(), v);
        }
        if let Some(v) = old_continue {
            self.joins.insert("__continue".to_string(), v);
        }
        self.mark_incomplete("loop provenance did not converge within the analysis bound");
    }

    fn literal(lit: &Literal) -> Value {
        Value::Scalar(
            Flow::default(),
            match lit {
                Literal::Text(s) => Some(s.clone()),
                _ => None,
            },
        )
    }

    fn with_control<T>(&mut self, flow: &Flow, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.control.clone();
        self.control.include(flow);
        let out = f(self);
        self.control = saved;
        out
    }

    fn call(&mut self, site: &ExecExpr, name: &str, vals: Vec<Value>) -> Value {
        let label = self
            .symbols
            .get(name)
            .map_or_else(|| name.to_string(), Clone::clone);
        if self.stack.contains(&label) || self.stack.len() >= 64 {
            self.mark_incomplete("recursive or deeply nested function call");
            return Value::Unknown;
        }
        let Some(fun) = self.prog.find_fun(name) else {
            self.mark_incomplete("unresolved checked function call");
            return Value::Unknown;
        };
        let mut env = Env::new();
        for ((param, ty), mut val) in fun.params.iter().zip(vals) {
            val.apply_type(ty);
            env.insert(param.clone(), val);
        }
        if let Some(caller) = self.stack.last() {
            push_unique_edge(
                self.graph.edges,
                caller.clone(),
                label.clone(),
                "calls".to_string(),
            );
        }
        let joins = std::mem::take(&mut self.joins);
        let site_id = self.site_id(site);
        self.call_sites.push(site_id);
        self.stack.push(label);
        let mut result = self.expr(&fun.body, &mut env);
        if result.missing_table(&fun.ret.ty) {
            self.mark_incomplete("unresolved checked helper return value");
        }
        result.apply_type(&fun.ret);
        self.stack.pop();
        self.call_sites.pop();
        self.joins = joins;
        result
    }

    fn prim(op: &ExecPrimOp, mut args: Vec<Value>) -> Value {
        match op {
            ExecPrimOp::SurfaceTypeCoerce => return args.into_iter().next().unwrap_or_default(),
            ExecPrimOp::TableCoerce(tt) | ExecPrimOp::TableBuildDynamic(tt) => {
                if let Some(Value::Table(mut t)) = args.into_iter().next() {
                    t.apply_type(tt);
                    return Value::Table(t);
                }
                return Value::Unknown;
            }
            ExecPrimOp::Core(PrimOp::TableConcat(tt)) => {
                let mut t = args.into_iter().reduce(Value::merge).unwrap_or_default();
                t.apply_inner(&Ty::Table(tt.clone()), &TagSet::empty());
                return t;
            }
            ExecPrimOp::Core(PrimOp::ListLit(_) | PrimOp::ListAppend | PrimOp::ListConcat) => {
                return Value::List(Box::new(
                    args.into_iter()
                        .map(|v| if let Value::List(item) = v { *item } else { v })
                        .reduce(Value::merge)
                        .unwrap_or_default(),
                ));
            }
            ExecPrimOp::Core(PrimOp::MapLit { .. }) => {
                let mut items = Vec::new();
                let mut iter = args.into_iter();
                while let (Some(key), Some(val)) = (iter.next(), iter.next()) {
                    items.push((key.text().map(str::to_owned), val));
                }
                return Value::Map(items);
            }
            ExecPrimOp::Core(PrimOp::ConcatText) if args.len() == 2 => {
                if let (Some(a), Some(b)) = (args[0].text(), args[1].text()) {
                    return Value::Scalar(Flow::default(), Some(format!("{a}{b}")));
                }
            }
            ExecPrimOp::Core(PrimOp::TableCount) => {
                if let Some(Value::Table(t)) = args.pop() {
                    let mut flow = t.row;
                    flow.include(&t.outer);
                    return Value::Scalar(flow.transformed(Transform::Aggregation), None);
                }
            }
            ExecPrimOp::TableColSum(c)
            | ExecPrimOp::TableColMean(c)
            | ExecPrimOp::TableColStddev(c) => {
                if let Some(Value::Table(t)) = args.pop() {
                    let mut flow = t.flow(c);
                    flow.include(&t.row);
                    flow.include(&t.outer);
                    return Value::Scalar(flow.transformed(Transform::Aggregation), None);
                }
            }
            _ => {}
        }
        let mut flow = Flow::default();
        for a in args {
            flow.include(&a.flow());
        }
        Value::Scalar(flow.transformed(Transform::Expression), None)
    }

    fn host(&mut self, site: &ExecExpr, op: &ExecHostOp, args: &[Value]) -> Value {
        let cap = args.first().unwrap_or(&Value::Unknown);
        let path = args.get(1).and_then(Value::text);
        let path_flow = args
            .get(1)
            .map_or_else(Flow::default, Value::flow)
            .transformed(Transform::Conditional);
        match op {
            ExecHostOp::OpenSqlite => {
                let db = path.map_or_else(
                    || self.unknown_dataset("sqlite", site),
                    |p| format!("sqlite:{p}"),
                );
                return Value::host_result(Value::Cap(Cap::ReadDb(db)), path_flow);
            }
            ExecHostOp::FakeWriteFiles { root, .. }
            | ExecHostOp::FakeFilesMakeWriter { root, .. } => {
                return Value::Cap(Cap::WriteFiles(root.clone()));
            }
            ExecHostOp::FakeWriteTable { db, table, .. } => {
                return Value::Cap(Cap::WriteDb(db.clone(), table.clone()));
            }
            ExecHostOp::FakeDbInMemory { db, .. } | ExecHostOp::Core(HostOp::FakeDB(db)) => {
                return Value::Cap(Cap::ReadDb(db.clone()));
            }
            ExecHostOp::Core(HostOp::FakeConsole(_)) => return Value::Cap(Cap::Console),
            _ => {}
        }

        let mut quarantine = false;
        let mut sheet = None;
        let schema = match op {
            ExecHostOp::Core(HostOp::ReadCsv(schema))
            | ExecHostOp::ReadCsvEx { schema, .. }
            | ExecHostOp::ReadJsonl(schema) => {
                quarantine = true;
                Some(schema)
            }
            ExecHostOp::ReadXlsx {
                schema,
                sheet: name,
            } => {
                quarantine = true;
                sheet = Some(name.as_deref().unwrap_or("(first)"));
                Some(schema)
            }
            ExecHostOp::ReadParquetVerified(schema)
            | ExecHostOp::ReadParquet { schema, .. }
            | ExecHostOp::ReadArrow { schema, .. }
            | ExecHostOp::S3ReadParquet { schema, .. } => Some(schema),
            _ => None,
        };
        if let Some(schema) = schema {
            let Some(schema) = self.prog.find_schema(schema) else {
                self.mark_incomplete("could not resolve checked file input schema");
                return Value::Unknown;
            };
            let ds = if matches!(op, ExecHostOp::S3ReadParquet { .. }) {
                self.unknown_dataset("s3", site)
            } else {
                self.file_dataset(path, sheet, site)
            };
            return self.read_file_table(&ds, &schema.decl.schema, quarantine, path_flow);
        }
        if let ExecHostOp::Core(HostOp::ReadParquet(tt) | HostOp::ReadArrow(tt)) = op {
            let ds = self.file_dataset(path, None, site);
            return self.read_file_table(&ds, tt, false, path_flow);
        }
        if let ExecHostOp::RawSqlQuery { db, out_schema, .. } = op {
            let ds = self.unknown_dataset(&format!("raw-sql:{db}"), site);
            self.mark_incomplete("raw SQL has no checked physical source column mapping");
            return self.read_file_table(&ds, out_schema, false, Flow::default());
        }

        let xlsx = matches!(
            op,
            ExecHostOp::Core(HostOp::WriteXlsx)
                | ExecHostOp::WritePrivate {
                    inner: HostOp::WriteXlsx
                }
        );
        let sink = match op {
            ExecHostOp::Core(HostOp::WriteTable) | ExecHostOp::WriteTableUpsert { .. } => {
                let ds = if let Value::Cap(Cap::WriteDb(db, table)) = cap {
                    db_dataset(db, table)
                } else {
                    self.mark_incomplete("unresolved database sink");
                    self.unknown_dataset("db-write", site)
                };
                Some((ds, 1))
            }
            ExecHostOp::WriteCsv
            | ExecHostOp::WriteJsonl
            | ExecHostOp::WriteReportMarkdown
            | ExecHostOp::WriteChartSvg
            | ExecHostOp::Core(
                HostOp::WriteParquet
                | HostOp::WriteArrow
                | HostOp::WriteXlsx
                | HostOp::WriteFile
                | HostOp::WriteReportHtml,
            )
            | ExecHostOp::WritePrivate { .. } => {
                let ds = if let (Value::Cap(Cap::WriteFiles(root)), Some(path)) = (cap, path) {
                    format!("file:{}", join_confined_path(root, path))
                } else {
                    self.mark_incomplete("unresolved file sink");
                    self.unknown_dataset("file-write", site)
                };
                Some((ds, 2))
            }
            ExecHostOp::Core(
                HostOp::ConsolePrint | HostOp::ConsoleError | HostOp::ConsolePrintTable,
            )
            | ExecHostOp::ConsolePrintDynamicTable
            | ExecHostOp::ConsolePrintChart
            | ExecHostOp::ConsolePrintProfile => {
                let sink = if matches!(op, ExecHostOp::Core(HostOp::ConsoleError)) {
                    "console:stderr"
                } else {
                    "console:stdout"
                };
                Some((sink.to_string(), 1))
            }
            _ => None,
        };
        if let Some((dest, idx)) = sink {
            let console = dest.starts_with("console:");
            let scalar_sink = matches!(
                op,
                ExecHostOp::Core(
                    HostOp::ConsolePrint
                        | HostOp::ConsoleError
                        | HostOp::WriteFile
                        | HostOp::WriteReportHtml
                ) | ExecHostOp::WritePrivate {
                    inner: HostOp::WriteFile | HostOp::WriteReportHtml
                } | ExecHostOp::WriteReportMarkdown
                    | ExecHostOp::WriteChartSvg
                    | ExecHostOp::ConsolePrintChart
                    | ExecHostOp::ConsolePrintProfile
            );
            let mut extra = Flow::default();
            if idx == 2 {
                for arg in args.iter().skip(1).take(1).chain(args.iter().skip(3)) {
                    extra.include(&arg.flow().transformed(Transform::Conditional));
                }
            }
            self.with_control(&extra, |w| match args.get(idx) {
                Some(Value::Table(t)) => {
                    let dest = if xlsx {
                        sheet_dataset(&dest, "Sheet1")
                    } else {
                        dest
                    };
                    w.record_table(&dest, t);
                }
                Some(Value::Map(sheets)) if xlsx => {
                    for (i, (name, value)) in sheets.iter().enumerate() {
                        let sheet = name
                            .as_ref()
                            .map_or_else(|| format!("unresolved-sheet-{}", i + 1), Clone::clone);
                        if let Value::Table(t) = value {
                            w.record_table(&sheet_dataset(&dest, &sheet), t);
                        } else {
                            w.mark_incomplete("unresolved XLSX output sheet");
                        }
                    }
                }
                Some(Value::Scalar(flow, _)) if scalar_sink => {
                    let mut flow = flow.clone();
                    flow.include(&w.control);
                    w.record_field(&dest, "value", &flow);
                }
                _ => w.mark_incomplete("unresolved sink payload"),
            });
            let public = Value::Scalar(Flow::default(), None);
            return if console {
                public
            } else {
                Value::host_result(public, extra)
            };
        }
        Value::Unknown
    }

    fn file_dataset(&mut self, path: Option<&str>, sheet: Option<&str>, site: &ExecExpr) -> String {
        let mut ds = path.map_or_else(
            || {
                self.mark_incomplete("unresolved file source");
                self.unknown_dataset("file-read", site)
            },
            |p| format!("file:{p}"),
        );
        if let Some(sheet) = sheet {
            ds = sheet_dataset(&ds, sheet);
        }
        ds
    }

    fn read_file_table(&mut self, ds: &str, tt: &TableTy, quarantine: bool, path: Flow) -> Value {
        self.register_input(ds, tt);
        let t = Table::from_type(tt, Some(ds));
        let mut val = if quarantine {
            let mut bad = Table::from_type(&quarantine_bad_row_table_ty(tt), None);
            let origins = t.all_flow();
            for col in &mut bad.cols {
                col.flow = if matches!(col.spec.name.as_str(), "raw_value" | "raw_line") {
                    origins.clone()
                } else {
                    origins.clone().transformed(Transform::Filter)
                };
                col.flow.tags = col.spec.tags.clone();
            }
            Value::Tuple(vec![Value::Table(t), Value::Table(bad)])
        } else {
            Value::Table(t)
        };
        val.add_control(&self.control);
        val.add_control(&path);
        Value::host_result(val, path)
    }
}

fn db_dataset(db: &str, table: &str) -> String {
    format!("db:{db}::{table}")
}

fn sheet_dataset(file: &str, sheet: &str) -> String {
    // Escape path and sheet separately so `#sheet=` inside a literal path/name cannot alias a sheet.
    let escape = |s: &str| s.replace('%', "%25").replace('#', "%23");
    format!("{}#sheet={}", escape(file), escape(sheet))
}

impl Walk<'_, '_, '_> {
    fn plan(&mut self, plan: &ExecPlan, env: &mut Env) -> Option<Table> {
        enum Task<'a> {
            Visit(&'a ExecPlan),
            Unary(&'a ExecPlan),
            Binary(&'a ExecPlan),
        }
        let mut tasks = vec![Task::Visit(plan)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            let result = match task {
                Task::Visit(node) => {
                    if let Some(child) = node.unary_input() {
                        tasks.push(Task::Unary(node));
                        tasks.push(Task::Visit(child));
                        continue;
                    }
                    match node {
                        ExecPlan::SourceExpr(expr) => {
                            let result = self.expr(expr, env).table();
                            if result.is_none() {
                                self.mark_incomplete("unresolved relational source");
                            }
                            result
                        }
                        ExecPlan::SourceDB {
                            cap,
                            table_name,
                            schema,
                        } => {
                            let val = self.expr(cap, env);
                            let ds = if let Value::Cap(Cap::ReadDb(db)) = val {
                                db_dataset(&db, table_name)
                            } else {
                                self.mark_incomplete("unresolved database source");
                                self.unknown_dataset("db-read", node)
                            };
                            self.register_input(&ds, schema);
                            Some(Table::from_type(schema, Some(&ds)))
                        }
                        ExecPlan::Join { left, right, .. }
                        | ExecPlan::AsofJoin { left, right, .. }
                        | ExecPlan::Union { left, right } => {
                            tasks.push(Task::Binary(node));
                            tasks.push(Task::Visit(right));
                            tasks.push(Task::Visit(left));
                            continue;
                        }
                        _ => unreachable!("all unary nodes expose their input"),
                    }
                }
                Task::Unary(node) => values.pop().flatten().map(|t| self.unary(node, t, env)),
                Task::Binary(node) => {
                    let right = values.pop().flatten();
                    let left = values.pop().flatten();
                    left.zip(right).and_then(|(left, right)| match node {
                        ExecPlan::AsofJoin { spec, .. } => {
                            let mut left = left;
                            let keys = || std::iter::once(&spec.time).chain(&spec.by);
                            let mut selection = left.by_names(keys());
                            selection.include(&right.by_names(keys()));
                            selection.include(&left.order);
                            selection.include(&right.order);
                            left.row.include(&selection.transformed(Transform::Join));
                            left.row.include(&right.row);
                            left.order.include(&right.order);
                            left.outer.include(&right.outer);
                            let lcols: Vec<_> = left.cols.iter().map(|c| c.spec.clone()).collect();
                            let rcols: Vec<_> = right.cols.iter().map(|c| c.spec.clone()).collect();
                            let specs = spec.output_cols(&lcols, &rcols).ok()?;
                            let flows = left.cols.into_iter().map(|c| c.flow).chain(
                                right.cols.into_iter().filter_map(|c| {
                                    spec.keeps_right_col(&c.spec.name).then_some(c.flow)
                                }),
                            );
                            left.cols = specs
                                .into_iter()
                                .zip(flows)
                                .map(|(spec, flow)| Column::new(spec, flow))
                                .collect();
                            left.clear_grouping();
                            Some(left)
                        }
                        ExecPlan::Join {
                            kind, on, suffixes, ..
                        } => {
                            let result = Self::joined(*kind, on, suffixes, left, right);
                            if result.is_none() {
                                self.mark_incomplete("could not reproduce checked join layout");
                            }
                            result
                        }
                        ExecPlan::Union { .. } => {
                            let mut t = left.merge(right);
                            t.clear_grouping();
                            Some(t)
                        }
                        _ => unreachable!("only join and union have two inputs"),
                    })
                }
            };
            values.push(result);
        }
        values.pop().flatten()
    }

    fn joined(
        kind: JoinKind,
        on: &JoinOn,
        suffixes: &Option<(String, String)>,
        mut left: Table,
        right: Table,
    ) -> Option<Table> {
        let pairs = match on {
            JoinOn::SameKeys(ks) => ks.iter().map(|k| (k, k)).collect::<Vec<_>>(),
            JoinOn::Pairs(ps) => ps.iter().map(|(l, r)| (l, r)).collect(),
        };
        let mut keys = left.by_names(pairs.iter().map(|(l, _)| *l));
        keys.include(&right.by_names(pairs.iter().map(|(_, r)| *r)));
        left.row.include(&right.row);
        left.row.include(&keys.transformed(Transform::Join));
        left.outer.include(&right.outer);
        let left_specs: Vec<_> = left.cols.iter().map(|c| c.spec.clone()).collect();
        let right_specs: Vec<_> = right.cols.iter().map(|c| c.spec.clone()).collect();
        let specs = build_joined_cols(kind, &left_specs, &right_specs, on, suffixes).ok()?;
        let is_semi_anti = matches!(kind, JoinKind::Semi | JoinKind::Anti);
        if !is_semi_anti {
            left.order.include(&right.order);
        }
        let mut origins: Vec<_> = left.cols.into_iter().map(|c| c.flow).collect();
        if !is_semi_anti {
            let shared = match on {
                JoinOn::SameKeys(ks) => ks.as_slice(),
                JoinOn::Pairs(_) => &[],
            };
            origins.extend(
                right
                    .cols
                    .into_iter()
                    .filter_map(|c| (!shared.contains(&c.spec.name)).then_some(c.flow)),
            );
        }
        // The checker's join layout preserves side ordering; same-key joins retain
        // only the left value. Right key participation is tracked as an indirect dependency.
        left.cols = specs
            .into_iter()
            .zip(origins)
            .map(|(spec, flow)| Column::new(spec, flow))
            .collect();
        left.clear_grouping();
        Some(left)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive transfer per checked surface plan operation"
    )]
    fn unary(&mut self, step: &ExecPlan, mut t: Table, env: &mut Env) -> Table {
        match step {
            ExecPlan::Select { cols, .. } => {
                t.cols = cols
                    .iter()
                    .filter_map(|name| t.find(name).cloned())
                    .collect();
                t.unsummarize();
            }
            ExecPlan::Drop { cols, .. } => {
                t.cols.retain(|c| !cols.contains(&c.spec.name));
                t.unsummarize();
            }
            ExecPlan::Rename { pairs, .. } => {
                t.unsummarize();
                for (old, new) in pairs {
                    if let Some(col) = t.cols.iter_mut().find(|c| c.spec.name == *old) {
                        col.spec.name.clone_from(new);
                    }
                }
            }
            ExecPlan::Derive { items, .. } => {
                if !items
                    .iter()
                    .any(|i| matches!(i, ExecDeriveItem::SummaryCol { .. }))
                {
                    t.unsummarize();
                }
                for item in items {
                    let (spec, flow) = match item {
                        ExecDeriveItem::ColExpr { spec, expr, .. }
                        | ExecDeriveItem::SummaryCol { spec, expr, .. } => {
                            (spec.clone(), self.row_expr(expr, &t, env))
                        }
                        ExecDeriveItem::BucketCol { name, source, .. }
                        | ExecDeriveItem::CoarsenCol { name, source, .. } => {
                            let Some(col) = t.find(source) else { continue };
                            let spec = ColSpec {
                                name: name.clone(),
                                ty: ScalarTy::Text,
                                tags: col.spec.tags.clone(),
                                bucketed: true,
                                agg_kind: AggKind::Raw,
                            };
                            (spec, col.flow.clone().transformed(Transform::Masking))
                        }
                    };
                    t.upsert(Column::new(spec, flow));
                }
            }
            ExecPlan::Filter { pred, .. } => {
                let flow = self.row_expr(pred, &t, env).transformed(Transform::Filter);
                t.row.include(&flow);
                t.unsummarize();
            }
            ExecPlan::Distinct { cols, .. } => {
                let deps = if cols.is_empty() {
                    t.by_names(t.cols.iter().map(|c| &c.spec.name))
                } else {
                    t.by_names(cols)
                };
                t.row.include(&deps.transformed(Transform::Filter));
                if !cols.is_empty() && cols.len() < t.cols.len() {
                    t.row.include(&t.order);
                }
                t.unsummarize();
            }
            ExecPlan::DedupeBy { keys, order_by, .. } => {
                let deps = t.by_names(keys.iter().chain(order_by.iter().map(|(k, _)| k)));
                t.row.include(&deps.transformed(Transform::Filter));
                t.row.include(&t.order);
                t.clear_grouping();
            }
            ExecPlan::Sort { keys, .. } => {
                let deps = t.by_names(keys.iter().map(|(name, _)| name));
                t.order.include(&deps.transformed(Transform::Sort));
                t.clear_grouping();
            }
            ExecPlan::Limit { .. } => {
                t.row.include(&t.order);
                t.clear_grouping();
            }
            ExecPlan::GroupBy { keys, .. } => {
                t.clear_grouping();
                t.grouped = keys.clone();
            }
            ExecPlan::Summarize {
                aggs, distinct_key, ..
            } => {
                let mut row = t.row.clone();
                let group_keys = if t.summarized {
                    &[][..]
                } else {
                    t.grouped.as_slice()
                };
                let group_deps = t.by_names(group_keys).transformed(Transform::GroupBy);
                row.include(&group_deps);
                if let Some(key) = distinct_key {
                    row.include(&t.flow(key).transformed(Transform::GroupBy));
                }
                let mut result = Table {
                    row,
                    outer: t.outer.clone(),
                    grouped: group_keys.to_vec(),
                    summarized: true,
                    ..Table::default()
                };
                for key in group_keys {
                    if let Some(col) = t.find(key) {
                        let mut col = col.clone();
                        col.spec.agg_kind = AggKind::GroupKey;
                        result.cols.push(col);
                    }
                }
                for agg in aggs {
                    let mut flow = agg
                        .arg
                        .as_ref()
                        .map_or_else(
                            || {
                                if matches!(agg.op, ExecAggOp::Core(AggOp::CountDistinct)) {
                                    distinct_key
                                        .as_ref()
                                        .map_or_else(Flow::default, |k| t.flow(k))
                                } else {
                                    Flow::default()
                                }
                            },
                            |arg| self.row_expr(arg, &t, env),
                        )
                        .transformed(Transform::Aggregation);
                    // A constant aggregate depends on row selection, not the values of every column.
                    if let Some(by) = agg.op.by_column() {
                        flow.include(&t.flow(by).transformed(Transform::Aggregation));
                    }
                    if agg.op.is_order_sensitive() {
                        flow.include(&t.order);
                    }
                    let tags = flow.tags.union(&t.row.tags).union(&group_deps.tags);
                    result.upsert(Column::new(
                        ColSpec {
                            name: agg.name.clone(),
                            // Actual types are used at checked boundaries; a generic agg type
                            // is sufficient for provenance-only intermediate layout.
                            ty: ScalarTy::Unit,
                            tags,
                            bucketed: false,
                            agg_kind: if agg.op.is_blending() {
                                AggKind::Blending
                            } else {
                                AggKind::NonBlending
                            },
                        },
                        flow,
                    ));
                }
                t = result;
            }
            ExecPlan::SuppressSmallGroups { mode, .. } => {
                let retained_keys = t
                    .cols
                    .iter()
                    .filter(|c| c.spec.agg_kind == AggKind::GroupKey && !c.spec.bucketed);
                let mut retained = Flow::default();
                for col in retained_keys {
                    retained.include(&col.flow);
                }
                t.row.origins = std::mem::take(&mut t.row.origins)
                    .into_iter()
                    .map(|mut origin| {
                        if !retained
                            .origins
                            .iter()
                            .any(|o| o.dataset == origin.dataset && o.field == origin.field)
                        {
                            origin.masked = true;
                        }
                        origin
                    })
                    .collect();
                t.row.tags = retained.tags.union(&self.control.tags);
                t.order = Flow::default();
                for col in &mut t.cols {
                    if col.spec.agg_kind == AggKind::Blending
                        || (col.spec.agg_kind == AggKind::GroupKey && col.spec.bucketed)
                    {
                        col.flow = std::mem::take(&mut col.flow).transformed(Transform::Masking);
                        col.set_tags(self.control.tags.clone());
                    }
                    if *mode == SuppressMode::MaskComplementary
                        && matches!(col.spec.agg_kind, AggKind::Blending | AggKind::NonBlending)
                    {
                        col.flow = std::mem::take(&mut col.flow).transformed(Transform::Masking);
                        col.spec.ty = ensure_option_scalar(&col.spec.ty);
                        col.spec.bucketed = false;
                    }
                }
                t.clear_grouping();
            }
            ExecPlan::SuppressSmallCells {
                by_cols,
                distinct_by,
                ..
            } => {
                let keep = |tags: &TagSet| {
                    TagSet::of_list(
                        tags.elems()
                            .iter()
                            .filter(|&s| matches!(s.as_str(), "pii" | "secret"))
                            .cloned()
                            .collect(),
                    )
                    .union(&self.control.tags)
                };
                let deps = t.by_names(by_cols.iter().chain(distinct_by.iter()));
                t.row.include(&deps.transformed(Transform::Filter));
                t.row.origins = std::mem::take(&mut t.row.origins)
                    .into_iter()
                    .map(|mut origin| {
                        origin.masked = true;
                        origin
                    })
                    .collect();
                t.row.tags = keep(&t.row.tags);
                for col in &mut t.cols {
                    if by_cols.contains(&col.spec.name) || col.spec.bucketed {
                        col.flow = std::mem::take(&mut col.flow).transformed(Transform::Masking);
                        col.set_tags(keep(&col.spec.tags));
                    }
                }
                t.clear_grouping();
            }
            ExecPlan::Window { items, .. } => {
                t.clear_grouping();
                for item in items {
                    let mut flow = t.row.clone();
                    flow.include(&t.order);
                    flow.include(
                        &t.by_names(item.over.iter().chain(item.order.iter().map(|(k, _)| k))),
                    );
                    flow = flow.transformed(Transform::Window);
                    let (col, ty) = match &item.win_fn {
                        WindowFn::RowNumber => (None, ScalarTy::Int),
                        WindowFn::Lag { col, .. } | WindowFn::Lead { col, .. } => (
                            Some(col),
                            t.find(col)
                                .map_or(ScalarTy::Unit, |c| ensure_option_scalar(&c.spec.ty)),
                        ),
                        WindowFn::Rank { col } => (Some(col), ScalarTy::Int),
                        WindowFn::RunningSum { col } => (
                            Some(col),
                            t.find(col)
                                .and_then(|c| numeric_core_of_scalar(&c.spec.ty))
                                .unwrap_or(ScalarTy::Unit),
                        ),
                        WindowFn::RollingMean { col, .. } => {
                            (Some(col), ScalarTy::Option(Box::new(ScalarTy::Float)))
                        }
                    };
                    if let Some(col) = col {
                        let op = match &item.win_fn {
                            WindowFn::Rank { .. } => Transform::Window,
                            WindowFn::RunningSum { .. } | WindowFn::RollingMean { .. } => {
                                Transform::Aggregation
                            }
                            _ => Transform::Expression,
                        };
                        flow.include(&t.flow(col).transformed(op));
                    }
                    let spec = ColSpec {
                        name: item.name.clone(),
                        ty,
                        tags: flow.tags.clone(),
                        ..ColSpec::default()
                    };
                    t.upsert(Column::new(spec, flow));
                }
            }
            ExecPlan::Shuffle { seed, .. } => {
                t.order = self.expr(seed, env).flow().transformed(Transform::Sort);
                t.clear_grouping();
            }
            ExecPlan::FillGaps {
                col, over, fill, ..
            } => {
                let groups = t.by_names(over).transformed(Transform::GroupBy);
                let time = t.flow(col).transformed(Transform::Filter);
                t.row.include(&time);
                t.row.include(&groups);
                for c in &mut t.cols {
                    if fill.iter().any(|(name, _)| *name == c.spec.name) {
                        c.flow.include(&t.row);
                        c.flow.include(&t.order);
                        c.spec.tags = c.flow.tags.clone();
                    }
                }
                t.order.include(&groups);
                t.clear_grouping();
            }
            ExecPlan::PivotWider {
                names_from,
                values_from,
                static_cols,
                ..
            } => {
                let mut value = t.flow(values_from);
                let names = t.flow(names_from).transformed(Transform::GroupBy);
                let ty = t
                    .find(values_from)
                    .map_or(ScalarTy::Unit, |c| c.spec.ty.clone());
                t.cols
                    .retain(|col| col.spec.name != *names_from && col.spec.name != *values_from);
                let ids = t
                    .by_names(t.cols.iter().map(|col| &col.spec.name))
                    .transformed(Transform::GroupBy);
                t.row.include(&names);
                t.row.include(&ids);
                value = value.transformed(Transform::Aggregation);
                if static_cols.is_empty() {
                    self.mark_incomplete(
                        "pivot_wider has dynamic field names; use `columns:` for static lineage",
                    );
                }
                for name in static_cols {
                    let tags = value.tags.union(&t.row.tags).union(&t.order.tags);
                    t.cols.push(Column::new(
                        ColSpec {
                            name: name.clone(),
                            ty: ty.clone(),
                            tags,
                            ..ColSpec::default()
                        },
                        value.clone(),
                    ));
                }
                t.clear_grouping();
            }
            ExecPlan::Unnest { col, .. } => {
                t.row.include(&t.flow(col).transformed(Transform::Filter));
                if let Some(column) = t.cols.iter_mut().find(|c| c.spec.name == *col) {
                    column.spec.ty = ScalarTy::Text;
                    column.spec.bucketed = false;
                    column.flow =
                        std::mem::take(&mut column.flow).transformed(Transform::Expression);
                }
                t.clear_grouping();
            }
            ExecPlan::PivotLonger {
                cols,
                names_to,
                values_to,
                value_ty,
                value_tags,
                ..
            } => {
                let vals = t.by_names(cols);
                t.cols.retain(|c| !cols.contains(&c.spec.name));
                // Identifier strings are generated from column names, not sensitive cell values.
                t.upsert(Column::new(
                    ColSpec {
                        name: names_to.clone(),
                        ty: ScalarTy::Text,
                        ..ColSpec::default()
                    },
                    Flow::default(),
                ));
                t.upsert(Column::new(
                    ColSpec {
                        name: values_to.clone(),
                        ty: value_ty.clone(),
                        tags: value_tags.clone(),
                        ..ColSpec::default()
                    },
                    vals,
                ));
                t.clear_grouping();
            }
            ExecPlan::Crosstab {
                rows_col,
                cols_col,
                values_col,
                ..
            } => {
                let mut flow = t.row;
                for name in [rows_col, cols_col, values_col] {
                    if let Some(col) = t.cols.iter().find(|c| c.spec.name == *name) {
                        flow.include(&col.flow);
                    }
                }
                self.mark_incomplete("crosstab has dynamic output fields");
                t = Table {
                    row: flow.transformed(Transform::Aggregation),
                    outer: t.outer,
                    ..Table::default()
                };
            }
            ExecPlan::Redact { col, .. } => {
                t.unsummarize();
                if let Some(c) = t.cols.iter_mut().find(|c| c.spec.name == *col) {
                    c.flow = std::mem::take(&mut c.flow).transformed(Transform::Masking);
                    c.set_tags(self.control.tags.clone());
                    c.spec.ty = ScalarTy::Text;
                    c.spec.bucketed = false;
                }
            }
            ExecPlan::Pseudonymize {
                col,
                secret,
                clears,
                ..
            } => {
                t.unsummarize();
                let secret_flow = self.expr(secret, env).flow();
                if let Some(c) = t.cols.iter_mut().find(|c| c.spec.name == *col) {
                    let cleared = if clears.is_empty() {
                        TagSet::singleton("pii")
                    } else {
                        TagSet::of_list(clears.clone())
                    };
                    c.flow.include(&secret_flow);
                    c.flow = std::mem::take(&mut c.flow).transformed(Transform::Masking);
                    c.set_tags(c.spec.tags.diff(&cleared).union(&self.control.tags));
                    c.spec.ty = ScalarTy::Text;
                    c.spec.bucketed = false;
                }
            }
            ExecPlan::SourceExpr(_)
            | ExecPlan::SourceDB { .. }
            | ExecPlan::Join { .. }
            | ExecPlan::AsofJoin { .. }
            | ExecPlan::Union { .. } => {
                unreachable!("handled by plan base")
            }
        }
        t
    }

    fn row_expr(&self, expr: &ExecRowExpr, table: &Table, env: &Env) -> Flow {
        let mut flow = Flow::default();
        let mut pending = vec![expr];
        while let Some(expr) = pending.pop() {
            match expr {
                ExecRowExpr::Col(col) => {
                    if let Some(col) = table.find(col) {
                        flow.include(&col.flow);
                    }
                }
                ExecRowExpr::OuterVar(name) => {
                    if let Some(v) = env.get(name) {
                        flow.include(&v.flow());
                    }
                }
                ExecRowExpr::ConstRef(name) => {
                    if let Some(c) = self.prog.find_const(name) {
                        flow.tags = flow.tags.union(&c.lty.effective_tags());
                    }
                }
                ExecRowExpr::Prim { args, .. } | ExecRowExpr::CallPure { args, .. } => {
                    pending.extend(args)
                }
                ExecRowExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => pending.extend([cond.as_ref(), then_br, else_br]),
                ExecRowExpr::Coalesce {
                    opt_expr,
                    default_expr,
                } => pending.extend([opt_expr.as_ref(), default_expr]),
                ExecRowExpr::Lit(_) => {}
            }
        }
        if matches!(
            expr,
            ExecRowExpr::Col(_)
                | ExecRowExpr::OuterVar(_)
                | ExecRowExpr::ConstRef(_)
                | ExecRowExpr::Lit(_)
        ) {
            flow
        } else {
            flow.transformed(Transform::Expression)
        }
    }
}
