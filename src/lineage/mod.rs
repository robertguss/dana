//! Multi-file typed column-level lineage, sensitivity-flow graph (`dana lineage`),
//! loopback-confined MoDB schema sync, and zero-LLM codebase symbol/schema/policy index
//! (`dana index --json`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{Read as _, Write as _};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::base::{FileId, SourceMap};
use crate::check::{CheckedProgram, check_resolved_with_lock, parse_policy, resolve_module_in_dir};
use crate::core::syntax::{
    AggOp, HostOp, Literal, Policy, ScalarTy, TableTy, TagSet, Ty, WindowFn,
};
use crate::db::schema_lock::{SchemaLockFile, parse_schema_lock};
use crate::formats::crypto::{sha256, to_hex_lower};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::time::format_iso_timestamp;
use crate::plan::infer_exec_plan_schema;
use crate::runtime::ir::{
    ExecAggItem, ExecAggOp, ExecDeriveItem, ExecExpr, ExecHostOp, ExecPattern, ExecPlan,
    ExecProgram, ExecRowExpr,
};
use crate::syntax::{Module, SchemaRelKind, TopItem, TypeArg, TypeKind, parse_module};

const MODB_CONNECT_TIMEOUT: Duration = Duration::from_secs(5);
const MODB_IO_TIMEOUT: Duration = Duration::from_secs(5);
const MAX_MODB_RESPONSE_BYTES: u64 = 4 * 1024 * 1024;
const PRODUCER_URI: &str = "https://github.com/robertguss/dana";
const OL_SCHEMA_URL: &str = "https://openlineage.io/spec/1-0-5/OpenLineage.json";
const OL_SCHEMA_FACET_URL: &str =
    "https://openlineage.io/spec/facets/1-0-0/SchemaDatasetFacet.json";
const OL_COL_LINEAGE_FACET_URL: &str =
    "https://openlineage.io/spec/facets/1-2-0/ColumnLineageDatasetFacet.json";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineageFormat {
    Mermaid,
    Html,
    Json,
    OpenLineage,
}

impl LineageFormat {
    /// Parse `"mermaid"`, `"html"`, `"json"`, or `"openlineage"`.
    ///
    /// # Errors
    /// Returns an error string on unsupported format names.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "mermaid" | "mmd" => Ok(Self::Mermaid),
            "html" => Ok(Self::Html),
            "json" => Ok(Self::Json),
            "openlineage" | "ol" => Ok(Self::OpenLineage),
            other => Err(format!(
                "unsupported lineage format `{other}` (expected mermaid, html, json, or openlineage)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SchemaIndexEntry {
    pub file: String,
    pub module: String,
    pub name: String,
    pub fields: Vec<(String, Vec<String>)>,
    pub keys: Vec<Vec<String>>,
    pub relations: Vec<(String, String, String, String)>,
}

#[derive(Clone, Debug)]
pub struct FnIndexEntry {
    pub file: String,
    pub module: String,
    pub name: String,
    pub params: Vec<String>,
    pub sinks: Vec<(String, Vec<String>)>,
}

/// One compiler-verified column-level provenance edge from an input/table column to a sink column.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnLineageEdge {
    pub from_dataset: String,
    pub from_col: String,
    pub to_dataset: String,
    pub to_col: String,
    pub source_tags: Vec<String>,
    pub sink_tags: Vec<String>,
    pub transform: String,
}

#[derive(Clone, Debug)]
pub struct CodebaseIndex {
    pub files: Vec<String>,
    pub schemas: Vec<SchemaIndexEntry>,
    pub functions: Vec<FnIndexEntry>,
    pub edges: Vec<(String, String, String)>,
    pub column_lineage: Vec<ColumnLineageEdge>,
}

/// Build a multi-file lineage and symbol index across `.dana` files, walking compiler-checked
/// [`ExecPlan`]s and [`ExecExpr`]s for column-level sensitivity provenance.
///
/// # Errors
/// Returns an error string if a file cannot be read.
pub fn build_codebase_index(paths: &[PathBuf]) -> Result<CodebaseIndex, String> {
    let mut files = Vec::new();
    let mut schemas = Vec::new();
    let mut functions = Vec::new();
    let mut edges = Vec::new();
    let mut column_lineage = Vec::new();

    for path in paths {
        let src = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let path_str = path.display().to_string();
        files.push(path_str.clone());
        let mut sm = SourceMap::new();
        let fid = sm.add_file(path_str.clone(), src.clone());
        let Ok(parsed) = parse_module(fid, &src) else {
            continue;
        };
        let mod_name = parsed
            .header
            .path
            .iter()
            .map(|seg| seg.name.as_str())
            .collect::<Vec<_>>()
            .join(".");

        for item in &parsed.items {
            match item {
                TopItem::Schema(s) => {
                    let fields: Vec<(String, Vec<String>)> = s
                        .fields
                        .iter()
                        .map(|f| {
                            (
                                f.name.name.clone(),
                                f.tags.iter().map(|t| t.name.clone()).collect(),
                            )
                        })
                        .collect();
                    let keys: Vec<Vec<String>> = s
                        .keys
                        .iter()
                        .map(|k| k.cols.iter().map(|c| c.name.clone()).collect())
                        .collect();
                    let mut rels = Vec::new();
                    for r in &s.relations {
                        let kind = match r.kind {
                            SchemaRelKind::HasMany => "has_many",
                            SchemaRelKind::BelongsTo => "belongs_to",
                        };
                        rels.push((
                            kind.to_string(),
                            r.name.name.clone(),
                            r.target_schema.name.clone(),
                            r.on_col.name.clone(),
                        ));
                        edges.push((
                            s.name.name.clone(),
                            r.target_schema.name.clone(),
                            format!("{kind} .{}", r.on_col.name),
                        ));
                    }
                    schemas.push(SchemaIndexEntry {
                        file: path_str.clone(),
                        module: mod_name.clone(),
                        name: s.name.name.clone(),
                        fields,
                        keys,
                        relations: rels,
                    });
                }
                TopItem::Fn(f) => {
                    let mut params = Vec::new();
                    let mut sinks = Vec::new();
                    for p in &f.params {
                        params.push(p.name.name.clone());
                        if let TypeKind::Named { name, args } = &p.ty.kind {
                            if matches!(
                                name.name.as_str(),
                                "WriteFiles" | "WriteTable" | "Console" | "HttpsAllow"
                            ) {
                                let target = args
                                    .iter()
                                    .find_map(|a| match a {
                                        TypeArg::Text { value, .. } => Some(value.clone()),
                                        _ => None,
                                    })
                                    .unwrap_or_default();
                                let mut allows = Vec::new();
                                for a in args {
                                    if let TypeArg::NamedTags { name: an, tags, .. } = a
                                        && an.name == "allows"
                                    {
                                        allows.extend(tags.iter().map(|t| t.name.clone()));
                                    }
                                }
                                let sink_label = if target.is_empty() {
                                    name.name.clone()
                                } else {
                                    format!("{}({target})", name.name)
                                };
                                edges.push((
                                    format!("{mod_name}.{}", f.name.name),
                                    sink_label.clone(),
                                    if allows.is_empty() {
                                        "public".to_string()
                                    } else {
                                        format!("allows:[{}]", allows.join(","))
                                    },
                                ));
                                sinks.push((sink_label, allows));
                            } else if name.name == "Table"
                                && let Some(TypeArg::Type(inner)) = args.first()
                                && let TypeKind::Named { name: sname, .. } = &inner.kind
                            {
                                edges.push((
                                    sname.name.clone(),
                                    format!("{mod_name}.{}", f.name.name),
                                    "table_input".to_string(),
                                ));
                            }
                        }
                    }
                    functions.push(FnIndexEntry {
                        file: path_str.clone(),
                        module: mod_name.clone(),
                        name: f.name.name.clone(),
                        params,
                        sinks,
                    });
                }
                _ => {}
            }
        }

        if let Some(checked) = try_check_for_lineage(path, fid, &parsed, &mut sm) {
            extract_checked_column_lineage(
                &mod_name,
                &parsed,
                &checked,
                &mut edges,
                &mut column_lineage,
            );
        }
    }

    Ok(CodebaseIndex {
        files,
        schemas,
        functions,
        edges,
        column_lineage,
    })
}

fn try_check_for_lineage(
    path: &Path,
    fid: FileId,
    parsed: &Module,
    sm: &mut SourceMap,
) -> Option<CheckedProgram> {
    let dir = path.parent().filter(|p| !p.as_os_str().is_empty());
    let (policy, lock) = dir.map(discover_policy_and_lock).unwrap_or((None, None));
    let resolved = resolve_module_in_dir(fid, parsed.clone(), dir, policy, sm).ok()?;
    check_resolved_with_lock(&resolved, sm, lock.as_ref()).ok()
}

fn discover_policy_and_lock(start_dir: &Path) -> (Option<Policy>, Option<SchemaLockFile>) {
    let mut policy = None;
    let mut lock = None;
    let mut cur = Some(start_dir);
    let mut sm = SourceMap::new();
    while let Some(d) = cur {
        if policy.is_none() {
            let p_path = d.join("dana.policy");
            if p_path.is_file()
                && let Ok(src) = fs::read_to_string(&p_path)
            {
                let fid = sm.add_file(p_path.display().to_string(), src.clone());
                if let Ok(pol) = parse_policy(fid, &src) {
                    policy = Some(pol);
                }
            }
        }
        if lock.is_none() {
            let l_path = d.join("schema.lock");
            if l_path.is_file()
                && let Ok(src) = fs::read_to_string(&l_path)
                && let Ok(parsed_lock) = parse_schema_lock(&src)
            {
                lock = Some(parsed_lock);
            }
        }
        if (policy.is_some() && lock.is_some()) || d.join(".git").exists() {
            break;
        }
        cur = d.parent();
    }
    (policy, lock)
}

#[derive(Clone, Debug)]
struct ColOrigin {
    dataset: String,
    col: String,
    tags: Vec<String>,
}

#[derive(Clone, Debug)]
struct LineageCol {
    name: String,
    origins: Vec<ColOrigin>,
    tags: Vec<String>,
    transform: String,
}

#[derive(Clone, Debug)]
struct TableLineage {
    cols: Vec<LineageCol>,
}

impl TableLineage {
    fn from_table_ty(dataset: &str, tt: &TableTy) -> Self {
        let row_tags = tag_names(&tt.row_tags);
        let cols = tt
            .cols
            .iter()
            .map(|c| {
                let tags = merge_tag_vecs(&tag_names(&c.tags), &row_tags);
                LineageCol {
                    name: c.name.clone(),
                    origins: vec![ColOrigin {
                        dataset: dataset.to_string(),
                        col: c.name.clone(),
                        tags: tags.clone(),
                    }],
                    tags,
                    transform: "DIRECT".to_string(),
                }
            })
            .collect();
        Self { cols }
    }

    fn find_col(&self, name: &str) -> Option<&LineageCol> {
        self.cols.iter().find(|c| c.name == name)
    }

    fn all_origins(&self) -> Vec<ColOrigin> {
        let mut out = Vec::new();
        for c in &self.cols {
            for o in &c.origins {
                if !out
                    .iter()
                    .any(|x: &ColOrigin| x.dataset == o.dataset && x.col == o.col)
                {
                    out.push(o.clone());
                }
            }
        }
        out
    }
}

fn tag_names(ts: &TagSet) -> Vec<String> {
    ts.elems().to_vec()
}

fn merge_tag_vecs(a: &[String], b: &[String]) -> Vec<String> {
    let mut set: BTreeSet<String> = a.iter().cloned().collect();
    set.extend(b.iter().cloned());
    set.into_iter().collect()
}

fn merge_origins(a: &[ColOrigin], b: &[ColOrigin]) -> Vec<ColOrigin> {
    let mut out = a.to_vec();
    for item in b {
        if let Some(existing) = out
            .iter_mut()
            .find(|x| x.dataset == item.dataset && x.col == item.col)
        {
            existing.tags = merge_tag_vecs(&existing.tags, &item.tags);
        } else {
            out.push(item.clone());
        }
    }
    out
}

fn ast_param_schema_names(parsed: &Module) -> HashMap<(String, String), String> {
    let mut map = HashMap::new();
    for item in &parsed.items {
        if let TopItem::Fn(func) = item {
            for p in &func.params {
                if let TypeKind::Named { name, args } = &p.ty.kind
                    && name.name == "Table"
                    && let Some(TypeArg::Type(inner)) = args.first()
                    && let TypeKind::Named { name: sname, .. } = &inner.kind
                {
                    map.insert(
                        (func.name.name.clone(), p.name.name.clone()),
                        sname.name.clone(),
                    );
                }
            }
        }
    }
    map
}

struct LineageWalkCtx<'a> {
    prog: &'a ExecProgram,
    cap_targets: &'a HashMap<String, String>,
    fn_label: &'a str,
    edges: &'a mut Vec<(String, String, String)>,
    out_cols: &'a mut Vec<ColumnLineageEdge>,
    join_lineages: HashMap<String, Vec<Option<TableLineage>>>,
}

fn merge_table_lineage(mut a: TableLineage, b: TableLineage) -> TableLineage {
    for bc in b.cols {
        if let Some(existing) = a.cols.iter_mut().find(|c| c.name == bc.name) {
            existing.origins = merge_origins(&existing.origins, &bc.origins);
            existing.tags = merge_tag_vecs(&existing.tags, &bc.tags);
        } else {
            a.cols.push(bc);
        }
    }
    a
}

fn merge_opt_table_lineage(
    a: Option<TableLineage>,
    b: Option<TableLineage>,
) -> Option<TableLineage> {
    match (a, b) {
        (Some(x), Some(y)) => Some(merge_table_lineage(x, y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn extract_checked_column_lineage(
    mod_name: &str,
    parsed: &Module,
    checked: &CheckedProgram,
    edges: &mut Vec<(String, String, String)>,
    out_cols: &mut Vec<ColumnLineageEdge>,
) {
    let param_schemas = ast_param_schema_names(parsed);
    for fun in &checked.exec.funs {
        let mut env: HashMap<String, TableLineage> = HashMap::new();
        let mut cap_targets: HashMap<String, String> = HashMap::new();
        for (pname, lty) in &fun.params {
            match &lty.ty {
                Ty::Table(tt) => {
                    let ds = param_schemas
                        .get(&(fun.name.clone(), pname.clone()))
                        .cloned()
                        .unwrap_or_else(|| format!("{mod_name}.{}:{pname}", fun.name));
                    env.insert(pname.clone(), TableLineage::from_table_ty(&ds, tt));
                }
                Ty::WriteTable { db, table_name, .. } => {
                    cap_targets.insert(pname.clone(), format!("{db}::{table_name}"));
                }
                Ty::WriteFiles { root, .. } => {
                    cap_targets.insert(pname.clone(), format!("WriteFiles({root})"));
                }
                _ => {}
            }
        }

        let fn_label = if mod_name.is_empty() {
            fun.name.clone()
        } else {
            format!("{mod_name}.{}", fun.name)
        };
        let mut ctx = LineageWalkCtx {
            prog: &checked.exec,
            cap_targets: &cap_targets,
            fn_label: &fn_label,
            edges,
            out_cols,
            join_lineages: HashMap::new(),
        };
        let tail = walk_expr_lineage(&fun.body, &mut env, &mut ctx);
        if matches!(fun.ret.ty, Ty::Table(_))
            && let Some(tl) = tail
        {
            record_table_lineage_edges(&tl, &fn_label, ctx.edges, ctx.out_cols);
        }
    }
}

fn push_unique_edge(
    edges: &mut Vec<(String, String, String)>,
    src: String,
    dst: String,
    lbl: String,
) {
    let tuple = (src, dst, lbl);
    if !edges.contains(&tuple) {
        edges.push(tuple);
    }
}

fn record_table_lineage_edges(
    tl: &TableLineage,
    to_dataset: &str,
    edges: &mut Vec<(String, String, String)>,
    out_cols: &mut Vec<ColumnLineageEdge>,
) {
    for col in &tl.cols {
        for origin in &col.origins {
            if origin.dataset == to_dataset && origin.col == col.name {
                continue;
            }
            let edge = ColumnLineageEdge {
                from_dataset: origin.dataset.clone(),
                from_col: origin.col.clone(),
                to_dataset: to_dataset.to_string(),
                to_col: col.name.clone(),
                source_tags: origin.tags.clone(),
                sink_tags: col.tags.clone(),
                transform: col.transform.clone(),
            };
            if !out_cols.contains(&edge) {
                out_cols.push(edge);
            }
            let summary_lbl = if !origin.tags.is_empty() && col.tags.is_empty() {
                "declassified".to_string()
            } else if col.tags.is_empty() {
                col.transform.to_ascii_lowercase()
            } else {
                format!("[{}]", col.tags.join(","))
            };
            push_unique_edge(
                edges,
                origin.dataset.clone(),
                to_dataset.to_string(),
                summary_lbl,
            );
        }
    }
}

fn bind_pattern_lineage(
    pat: &ExecPattern,
    tl: &TableLineage,
    env: &mut HashMap<String, TableLineage>,
) {
    match pat {
        ExecPattern::Bind(name) => {
            env.insert(name.clone(), tl.clone());
        }
        ExecPattern::Tuple(elems) => {
            if let Some(first) = elems.first() {
                bind_pattern_lineage(first, tl, env);
            }
        }
        ExecPattern::Ctor { ctor, args } => {
            if !matches!(ctor.as_str(), "Err" | "Error" | "None")
                && let Some(first) = args.first()
            {
                bind_pattern_lineage(first, tl, env);
            }
        }
        ExecPattern::List(elems) => {
            for e in elems {
                bind_pattern_lineage(e, tl, env);
            }
        }
        ExecPattern::Wildcard | ExecPattern::Lit(_) | ExecPattern::Atom(_) => {}
    }
}

fn literal_text_arg(expr: &ExecExpr) -> Option<String> {
    if let ExecExpr::Lit(Literal::Text(s)) = expr {
        Some(s.clone())
    } else {
        None
    }
}

fn walk_expr_lineage(
    expr: &ExecExpr,
    env: &mut HashMap<String, TableLineage>,
    ctx: &mut LineageWalkCtx<'_>,
) -> Option<TableLineage> {
    match expr {
        ExecExpr::Var(v) => env.get(v).cloned(),
        ExecExpr::TableLit { schema, .. } => {
            Some(TableLineage::from_table_ty(ctx.fn_label, schema))
        }
        ExecExpr::Rel(plan) => walk_plan_lineage(plan, env, ctx),
        ExecExpr::LetE {
            name,
            lty,
            bound,
            body,
        } => {
            let mut bound_tl = walk_expr_lineage(bound, env, ctx);
            if bound_tl.is_none()
                && let Ty::Table(tt) = &lty.ty
            {
                let ds = infer_source_dataset_from_expr(bound)
                    .unwrap_or_else(|| ctx.fn_label.to_string());
                bound_tl = Some(TableLineage::from_table_ty(&ds, tt));
            }
            if let Some(tl) = bound_tl {
                env.insert(name.clone(), tl);
            }
            walk_expr_lineage(body, env, ctx)
        }
        ExecExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            walk_expr_lineage(cond, env, ctx);
            let t = walk_expr_lineage(then_br, &mut env.clone(), ctx);
            let e = walk_expr_lineage(else_br, &mut env.clone(), ctx);
            merge_opt_table_lineage(t, e)
        }
        ExecExpr::CaseE { scrut, arms } => {
            let scrut_tl = walk_expr_lineage(scrut, env, ctx);
            let mut combined = None;
            for arm in arms {
                let mut arm_env = env.clone();
                if let Some(ref tl) = scrut_tl {
                    bind_pattern_lineage(&arm.pattern, tl, &mut arm_env);
                }
                let arm_tl = walk_expr_lineage(&arm.body, &mut arm_env, ctx);
                combined = merge_opt_table_lineage(combined, arm_tl);
            }
            combined
        }
        ExecExpr::Host { op, args } => {
            let mut arg_lineages: Vec<Option<TableLineage>> = Vec::with_capacity(args.len());
            for a in args {
                arg_lineages.push(walk_expr_lineage(a, env, ctx));
            }
            if let Some((sink_name, table_idx)) =
                sink_target_and_table_arg(op, args, ctx.cap_targets)
                && let Some(Some(tl)) = arg_lineages.get(table_idx)
            {
                record_table_lineage_edges(tl, &sink_name, ctx.edges, ctx.out_cols);
            }
            infer_read_source_lineage(op, args, ctx.prog)
        }
        ExecExpr::Tuple(items) => {
            let mut found = None;
            for item in items {
                let sub = walk_expr_lineage(item, env, ctx);
                if found.is_none() {
                    found = sub;
                }
            }
            found
        }
        ExecExpr::Prim { args, .. } | ExecExpr::Call { args, .. } | ExecExpr::Ctor { args, .. } => {
            let mut found = None;
            for a in args {
                let sub = walk_expr_lineage(a, env, ctx);
                if found.is_none() {
                    found = sub;
                }
            }
            found
        }
        ExecExpr::App { fn_expr, args } => {
            walk_expr_lineage(fn_expr, env, ctx);
            for a in args {
                walk_expr_lineage(a, env, ctx);
            }
            None
        }
        ExecExpr::Join {
            label,
            params,
            rhs,
            body,
        } => {
            // Continuation bindings come from `Jump(label, args)` inside `body`, so walk `body` first.
            let body_tl = walk_expr_lineage(body, env, ctx);
            let arg_tls = ctx.join_lineages.remove(label);
            let mut rhs_env = env.clone();
            for (idx, (pname, plty)) in params.iter().enumerate() {
                if let Some(Some(tl)) = arg_tls.as_ref().and_then(|v| v.get(idx)) {
                    rhs_env.insert(pname.clone(), tl.clone());
                } else if let Ty::Table(tt) = &plty.ty {
                    let ds = infer_source_dataset_from_expr(body)
                        .unwrap_or_else(|| ctx.fn_label.to_string());
                    rhs_env.insert(pname.clone(), TableLineage::from_table_ty(&ds, tt));
                }
            }
            let rhs_tl = walk_expr_lineage(rhs, &mut rhs_env, ctx);
            rhs_tl.or(body_tl)
        }
        ExecExpr::Jump { label, args } => {
            let arg_tls: Vec<Option<TableLineage>> = args
                .iter()
                .map(|a| walk_expr_lineage(a, env, ctx))
                .collect();
            let entry = ctx.join_lineages.entry(label.clone()).or_default();
            if entry.len() < arg_tls.len() {
                entry.resize(arg_tls.len(), None);
            }
            for (slot, incoming) in entry.iter_mut().zip(arg_tls) {
                *slot = merge_opt_table_lineage(slot.take(), incoming);
            }
            None
        }
        ExecExpr::ForLoop {
            iter_expr,
            body,
            after,
            ..
        } => {
            walk_expr_lineage(iter_expr, env, ctx);
            walk_expr_lineage(body, env, ctx);
            walk_expr_lineage(after, env, ctx)
        }
        ExecExpr::WhileLoop {
            cond, body, after, ..
        } => {
            walk_expr_lineage(cond, env, ctx);
            walk_expr_lineage(body, env, ctx);
            walk_expr_lineage(after, env, ctx)
        }
        ExecExpr::Lam { body, .. } => walk_expr_lineage(body, env, ctx),
        ExecExpr::Proj { tup, idx } => {
            let sub = walk_expr_lineage(tup, env, ctx);
            if idx == &crate::core::bigint::BigInt::from(0u64) {
                sub
            } else {
                None
            }
        }
        ExecExpr::Assert { cond, .. } => {
            walk_expr_lineage(cond, env, ctx);
            None
        }
        ExecExpr::Fail(inner)
        | ExecExpr::Stop {
            detail: Some(inner),
            ..
        } => {
            walk_expr_lineage(inner, env, ctx);
            None
        }
        ExecExpr::Lit(_)
        | ExecExpr::ConstRef(_)
        | ExecExpr::CheckPromise { .. }
        | ExecExpr::Stop { detail: None, .. } => None,
    }
}

fn infer_source_dataset_from_expr(expr: &ExecExpr) -> Option<String> {
    match expr {
        ExecExpr::Host { op, args } => read_dataset_name(op, args),
        ExecExpr::CaseE { scrut, .. } => infer_source_dataset_from_expr(scrut),
        ExecExpr::Proj { tup, .. } => infer_source_dataset_from_expr(tup),
        ExecExpr::LetE { bound, body, .. } => {
            infer_source_dataset_from_expr(body).or_else(|| infer_source_dataset_from_expr(bound))
        }
        ExecExpr::Join { body, rhs, .. } => {
            infer_source_dataset_from_expr(body).or_else(|| infer_source_dataset_from_expr(rhs))
        }
        ExecExpr::Tuple(items)
        | ExecExpr::Prim { args: items, .. }
        | ExecExpr::Ctor { args: items, .. } => {
            items.iter().find_map(infer_source_dataset_from_expr)
        }
        _ => None,
    }
}

fn read_dataset_name(op: &ExecHostOp, args: &[ExecExpr]) -> Option<String> {
    match op {
        ExecHostOp::Core(HostOp::ReadCsv(_)) | ExecHostOp::ReadCsvEx { .. } => Some(
            args.get(1)
                .and_then(literal_text_arg)
                .map_or_else(|| "csv_source".to_string(), |p| format!("file:{p}")),
        ),
        ExecHostOp::Core(HostOp::ReadParquet(_)) | ExecHostOp::ReadParquetVerified(_) => Some(
            args.get(1)
                .and_then(literal_text_arg)
                .map_or_else(|| "parquet_source".to_string(), |p| format!("file:{p}")),
        ),
        ExecHostOp::ReadJsonl(_) => Some(
            args.get(1)
                .and_then(literal_text_arg)
                .map_or_else(|| "jsonl_source".to_string(), |p| format!("file:{p}")),
        ),
        ExecHostOp::ReadXlsx { .. } => Some(
            args.get(1)
                .and_then(literal_text_arg)
                .map_or_else(|| "xlsx_source".to_string(), |p| format!("file:{p}")),
        ),
        ExecHostOp::RawSqlQuery { db, .. } => Some(format!("db:{db}.raw_sql")),
        _ => None,
    }
}

fn infer_read_source_lineage(
    op: &ExecHostOp,
    args: &[ExecExpr],
    prog: &ExecProgram,
) -> Option<TableLineage> {
    let ds = read_dataset_name(op, args)?;
    match op {
        ExecHostOp::Core(HostOp::ReadCsv(schema))
        | ExecHostOp::ReadCsvEx { schema, .. }
        | ExecHostOp::ReadParquetVerified(schema)
        | ExecHostOp::ReadJsonl(schema)
        | ExecHostOp::ReadXlsx { schema, .. } => prog
            .find_schema(schema)
            .or_else(|| {
                schema
                    .rsplit('.')
                    .next()
                    .and_then(|short| prog.find_schema(short))
            })
            .map(|cs| TableLineage::from_table_ty(&ds, &cs.decl.schema)),
        ExecHostOp::Core(HostOp::ReadParquet(tt))
        | ExecHostOp::RawSqlQuery { out_schema: tt, .. } => {
            Some(TableLineage::from_table_ty(&ds, tt))
        }
        _ => None,
    }
}

fn sink_target_and_table_arg(
    op: &ExecHostOp,
    args: &[ExecExpr],
    cap_targets: &HashMap<String, String>,
) -> Option<(String, usize)> {
    match op {
        ExecHostOp::WriteCsv
        | ExecHostOp::WriteJsonl
        | ExecHostOp::Core(HostOp::WriteParquet | HostOp::WriteXlsx)
        | ExecHostOp::WritePrivate {
            inner:
                HostOp::WriteParquet | HostOp::WriteXlsx | HostOp::WriteFile | HostOp::WriteReportHtml,
        } => {
            let path = args
                .get(1)
                .and_then(literal_text_arg)
                .unwrap_or_else(|| "export".to_string());
            let prefix = args
                .first()
                .and_then(|e| match e {
                    ExecExpr::Var(v) => cap_targets.get(v).cloned(),
                    _ => None,
                })
                .unwrap_or_else(|| "WriteFiles".to_string());
            let _ = prefix;
            Some((format!("file:{path}"), 2))
        }
        ExecHostOp::Core(HostOp::WriteTable) | ExecHostOp::WriteTableUpsert { .. } => {
            let dst = args
                .first()
                .and_then(|e| match e {
                    ExecExpr::Var(v) => cap_targets.get(v).cloned(),
                    _ => None,
                })
                .unwrap_or_else(|| "db:table".to_string());
            Some((dst, 1))
        }
        _ => None,
    }
}

fn walk_plan_lineage(
    plan: &ExecPlan,
    env: &mut HashMap<String, TableLineage>,
    ctx: &mut LineageWalkCtx<'_>,
) -> Option<TableLineage> {
    match plan {
        ExecPlan::SourceDB {
            cap,
            table_name,
            schema,
        } => {
            walk_expr_lineage(cap, env, ctx);
            Some(TableLineage::from_table_ty(
                &format!("db:{table_name}"),
                schema,
            ))
        }
        ExecPlan::SourceExpr(e) => {
            let mut tl = walk_expr_lineage(e, env, ctx);
            if tl.is_none()
                && let Some(tt) = infer_exec_plan_schema(plan, ctx.prog)
            {
                let ds =
                    infer_source_dataset_from_expr(e).unwrap_or_else(|| ctx.fn_label.to_string());
                tl = Some(TableLineage::from_table_ty(&ds, &tt));
            }
            tl
        }
        ExecPlan::Select { input, cols } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            tl.cols.retain(|c| cols.contains(&c.name));
            Some(tl)
        }
        ExecPlan::Drop { input, cols } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            tl.cols.retain(|c| !cols.contains(&c.name));
            Some(tl)
        }
        ExecPlan::Rename { input, pairs } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            for (old_name, new_name) in pairs {
                for c in &mut tl.cols {
                    if c.name == *old_name {
                        c.name = new_name.clone();
                    }
                }
            }
            Some(tl)
        }
        ExecPlan::Derive { input, items } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            let out_tt = infer_exec_plan_schema(plan, ctx.prog);
            for item in items {
                let target = item.target_name().clone();
                let mut refs = Vec::new();
                match item {
                    ExecDeriveItem::ColExpr { expr, .. }
                    | ExecDeriveItem::SummaryCol { expr, .. } => {
                        collect_row_expr_cols(expr, &mut refs);
                    }
                    ExecDeriveItem::BucketCol { source, .. }
                    | ExecDeriveItem::CoarsenCol { source, .. } => {
                        refs.push(source.clone());
                    }
                }
                let mut origins = Vec::new();
                let mut tags = Vec::new();
                let mut transform = "DIRECT".to_string();
                for rcol in &refs {
                    if let Some(src) = tl.find_col(rcol) {
                        origins = merge_origins(&origins, &src.origins);
                        tags = merge_tag_vecs(&tags, &src.tags);
                        if src.transform != "DIRECT" {
                            transform = src.transform.clone();
                        }
                    }
                }
                if let Some(spec) = out_tt.as_ref().and_then(|tt| tt.find_col(&target)) {
                    tags = tag_names(&spec.tags);
                }
                if matches!(item, ExecDeriveItem::SummaryCol { .. }) {
                    transform = "AGGREGATION".to_string();
                } else if matches!(
                    item,
                    ExecDeriveItem::BucketCol { .. } | ExecDeriveItem::CoarsenCol { .. }
                ) {
                    transform = "MASKING".to_string();
                }
                let entry = LineageCol {
                    name: target.clone(),
                    origins,
                    tags,
                    transform,
                };
                if let Some(existing) = tl.cols.iter_mut().find(|c| c.name == target) {
                    *existing = entry;
                } else {
                    tl.cols.push(entry);
                }
            }
            Some(tl)
        }
        ExecPlan::Filter { input, .. }
        | ExecPlan::Distinct { input, .. }
        | ExecPlan::DedupeBy { input, .. }
        | ExecPlan::Sort { input, .. }
        | ExecPlan::Limit { input, .. }
        | ExecPlan::GroupBy { input, .. }
        | ExecPlan::Shuffle { input, .. }
        | ExecPlan::FillGaps { input, .. } => walk_plan_lineage(input, env, ctx),
        ExecPlan::Summarize {
            input,
            aggs,
            distinct_key,
        } => {
            let in_tl = walk_plan_lineage(input, env, ctx)?;
            let out_tt = infer_exec_plan_schema(plan, ctx.prog);
            let grouped = out_tt
                .as_ref()
                .and_then(|tt| tt.grouped_by.clone())
                .unwrap_or_default();
            let mut next_cols = Vec::new();
            for g in &grouped {
                if let Some(c) = in_tl.find_col(g) {
                    next_cols.push(c.clone());
                }
            }
            for item in aggs {
                next_cols.push(lineage_for_agg(
                    item,
                    &in_tl,
                    out_tt.as_ref(),
                    distinct_key.as_ref(),
                ));
            }
            Some(TableLineage { cols: next_cols })
        }
        ExecPlan::Window { input, items } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            let out_tt = infer_exec_plan_schema(plan, ctx.prog);
            for w in items {
                let mut origins = Vec::new();
                let win_col = match &w.win_fn {
                    WindowFn::Lag { col, .. }
                    | WindowFn::Lead { col, .. }
                    | WindowFn::Rank { col }
                    | WindowFn::RunningSum { col }
                    | WindowFn::RollingMean { col, .. } => Some(col),
                    WindowFn::RowNumber => None,
                };
                for col_name in win_col.into_iter().chain(w.over.iter()) {
                    if let Some(src) = tl.find_col(col_name) {
                        origins = merge_origins(&origins, &src.origins);
                    }
                }
                for (oc, _) in &w.order {
                    if let Some(src) = tl.find_col(oc) {
                        origins = merge_origins(&origins, &src.origins);
                    }
                }
                let tags = out_tt
                    .as_ref()
                    .and_then(|tt| tt.find_col(&w.name))
                    .map(|c| tag_names(&c.tags))
                    .unwrap_or_default();
                tl.cols.push(LineageCol {
                    name: w.name.clone(),
                    origins,
                    tags,
                    transform: "AGGREGATION".to_string(),
                });
            }
            Some(tl)
        }
        ExecPlan::SuppressSmallGroups { input, .. } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            for c in &mut tl.cols {
                c.tags.clear();
                c.transform = "MASKING".to_string();
            }
            Some(tl)
        }
        ExecPlan::SuppressSmallCells { input, .. } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            for c in &mut tl.cols {
                c.transform = "MASKING".to_string();
            }
            Some(tl)
        }
        ExecPlan::Redact { input, col, .. } => {
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            if let Some(c) = tl.cols.iter_mut().find(|c| c.name == *col) {
                c.tags.clear();
                c.transform = "MASKING".to_string();
            }
            Some(tl)
        }
        ExecPlan::Pseudonymize {
            input,
            col,
            secret,
            clears,
            ..
        } => {
            walk_expr_lineage(secret, env, ctx);
            let mut tl = walk_plan_lineage(input, env, ctx)?;
            if let Some(c) = tl.cols.iter_mut().find(|c| c.name == *col) {
                if clears.is_empty() {
                    c.tags.retain(|t| t != "pii");
                } else {
                    c.tags.retain(|t| !clears.contains(t));
                }
                c.transform = "MASKING".to_string();
            }
            Some(tl)
        }
        ExecPlan::Join { left, right, .. } => {
            let l_tl = walk_plan_lineage(left, env, ctx)?;
            let r_tl = walk_plan_lineage(right, env, ctx)?;
            let mut cols = l_tl.cols;
            for rc in r_tl.cols {
                if let Some(existing) = cols.iter_mut().find(|c| c.name == rc.name) {
                    existing.origins = merge_origins(&existing.origins, &rc.origins);
                    existing.tags = merge_tag_vecs(&existing.tags, &rc.tags);
                } else {
                    cols.push(rc);
                }
            }
            Some(TableLineage { cols })
        }
        ExecPlan::Union { left, right } => {
            let mut l_tl = walk_plan_lineage(left, env, ctx)?;
            let r_tl = walk_plan_lineage(right, env, ctx)?;
            for c in &mut l_tl.cols {
                if let Some(rc) = r_tl.find_col(&c.name) {
                    c.origins = merge_origins(&c.origins, &rc.origins);
                    c.tags = merge_tag_vecs(&c.tags, &rc.tags);
                }
            }
            Some(l_tl)
        }
        ExecPlan::PivotWider {
            input,
            names_from,
            values_from,
            static_cols,
            ..
        } => {
            let in_tl = walk_plan_lineage(input, env, ctx)?;
            let mut cols = Vec::new();
            for s in static_cols {
                if let Some(c) = in_tl.find_col(s) {
                    cols.push(c.clone());
                }
            }
            let val_origins = in_tl
                .find_col(values_from)
                .map(|c| c.origins.as_slice())
                .unwrap_or(&[]);
            let name_origins = in_tl
                .find_col(names_from)
                .map(|c| c.origins.as_slice())
                .unwrap_or(&[]);
            cols.push(LineageCol {
                name: values_from.clone(),
                origins: merge_origins(val_origins, name_origins),
                tags: in_tl
                    .find_col(values_from)
                    .map(|c| c.tags.clone())
                    .unwrap_or_default(),
                transform: "AGGREGATION".to_string(),
            });
            Some(TableLineage { cols })
        }
        ExecPlan::PivotLonger {
            input,
            cols: melted_cols,
            values_to,
            names_to,
            value_tags,
            ..
        } => {
            let in_tl = walk_plan_lineage(input, env, ctx)?;
            let melted_set: HashSet<&str> = melted_cols.iter().map(String::as_str).collect();
            let mut out = Vec::new();
            let mut val_origins = Vec::new();
            for c in &in_tl.cols {
                if melted_set.contains(c.name.as_str()) {
                    val_origins = merge_origins(&val_origins, &c.origins);
                } else {
                    out.push(c.clone());
                }
            }
            out.push(LineageCol {
                name: names_to.clone(),
                origins: val_origins.clone(),
                tags: Vec::new(),
                transform: "DIRECT".to_string(),
            });
            out.push(LineageCol {
                name: values_to.clone(),
                origins: val_origins,
                tags: tag_names(value_tags),
                transform: "DIRECT".to_string(),
            });
            Some(TableLineage { cols: out })
        }
        ExecPlan::Crosstab {
            input,
            rows_col,
            cols_col,
            values_col,
            ..
        } => {
            let in_tl = walk_plan_lineage(input, env, ctx)?;
            let mut origins = in_tl.all_origins();
            for col in [rows_col, cols_col, values_col] {
                if let Some(c) = in_tl.find_col(col) {
                    origins = merge_origins(&origins, &c.origins);
                }
            }
            Some(TableLineage {
                cols: vec![LineageCol {
                    name: values_col.clone(),
                    origins,
                    tags: Vec::new(),
                    transform: "AGGREGATION".to_string(),
                }],
            })
        }
    }
}

fn lineage_for_agg(
    item: &ExecAggItem,
    in_tl: &TableLineage,
    out_tt: Option<&TableTy>,
    distinct_key: Option<&String>,
) -> LineageCol {
    let mut origins = Vec::new();
    let mut refs = Vec::new();
    if let Some(arg) = &item.arg {
        collect_row_expr_cols(arg, &mut refs);
    } else if matches!(item.op, ExecAggOp::Core(AggOp::CountDistinct))
        && let Some(dk) = distinct_key
    {
        refs.push(dk.clone());
    }
    for r in &refs {
        if let Some(src) = in_tl.find_col(r) {
            origins = merge_origins(&origins, &src.origins);
        }
    }
    if origins.is_empty() {
        origins = in_tl.all_origins();
    }
    let tags = out_tt
        .and_then(|tt| tt.find_col(&item.name))
        .map(|c| tag_names(&c.tags))
        .unwrap_or_default();
    LineageCol {
        name: item.name.clone(),
        origins,
        tags,
        transform: "AGGREGATION".to_string(),
    }
}

fn collect_row_expr_cols(expr: &ExecRowExpr, out: &mut Vec<String>) {
    match expr {
        ExecRowExpr::Col(c) => {
            if !out.contains(c) {
                out.push(c.clone());
            }
        }
        ExecRowExpr::Prim { args, .. } | ExecRowExpr::CallPure { args, .. } => {
            for a in args {
                collect_row_expr_cols(a, out);
            }
        }
        ExecRowExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            collect_row_expr_cols(cond, out);
            collect_row_expr_cols(then_br, out);
            collect_row_expr_cols(else_br, out);
        }
        ExecRowExpr::Coalesce {
            opt_expr,
            default_expr,
        } => {
            collect_row_expr_cols(opt_expr, out);
            collect_row_expr_cols(default_expr, out);
        }
        ExecRowExpr::Lit(_) | ExecRowExpr::OuterVar(_) | ExecRowExpr::ConstRef(_) => {}
    }
}

/// Render [`CodebaseIndex`] as Mermaid, standalone HTML5 + inline SVG DAG, JSON, or OpenLineage 1.0 JSON.
#[must_use]
pub fn render_lineage(index: &CodebaseIndex, fmt: LineageFormat) -> String {
    match fmt {
        LineageFormat::Mermaid => {
            let mut out = String::from("graph LR\n");
            for s in &index.schemas {
                let sens: Vec<String> = s
                    .fields
                    .iter()
                    .filter(|(_, tags)| !tags.is_empty())
                    .map(|(f, tags)| format!("{f}[{}]", tags.join(",")))
                    .collect();
                let label = if sens.is_empty() {
                    format!("schema {}", s.name)
                } else {
                    format!("schema {} ({})", s.name, sens.join(", "))
                };
                let _ = writeln!(out, "  {}[\"{}\"]", mermaid_id(&s.name), label);
            }
            for (src, dst, label) in &index.edges {
                let _ = writeln!(
                    out,
                    "  {} -->|\"{}\"| {}",
                    mermaid_id(src),
                    label,
                    mermaid_id(dst)
                );
            }
            out
        }
        LineageFormat::Html => render_lineage_html_svg(index),
        LineageFormat::Json => render_index_json(index),
        LineageFormat::OpenLineage => render_openlineage_json(index),
    }
}

fn render_lineage_html_svg(index: &CodebaseIndex) -> String {
    let mut left_nodes: Vec<(String, bool, String)> = Vec::new();
    let mut seen_nodes = HashSet::new();
    for s in &index.schemas {
        let sens = s.fields.iter().any(|(_, tags)| !tags.is_empty());
        let sub = format!("schema ({} cols)", s.fields.len());
        if seen_nodes.insert(s.name.clone()) {
            left_nodes.push((s.name.clone(), sens, sub));
        }
    }
    let mut mid_nodes: Vec<(String, bool, String)> = Vec::new();
    for f in &index.functions {
        let fq = if f.module.is_empty() {
            f.name.clone()
        } else {
            format!("{}.{}", f.module, f.name)
        };
        if seen_nodes.insert(fq.clone()) {
            mid_nodes.push((fq, false, "function".to_string()));
        }
    }
    let mut right_nodes: Vec<(String, bool, String)> = Vec::new();
    for edge in &index.column_lineage {
        if seen_nodes.insert(edge.from_dataset.clone()) {
            left_nodes.push((
                edge.from_dataset.clone(),
                !edge.source_tags.is_empty(),
                "source".to_string(),
            ));
        }
        if seen_nodes.insert(edge.to_dataset.clone()) {
            let sens = !edge.sink_tags.is_empty();
            right_nodes.push((
                edge.to_dataset.clone(),
                sens,
                if sens {
                    "sensitive sink".to_string()
                } else {
                    "public/declassified sink".to_string()
                },
            ));
        }
    }
    for (_, dst, lbl) in &index.edges {
        if seen_nodes.insert(dst.clone()) {
            let sens = lbl.contains("allows:[") && !lbl.contains("public");
            right_nodes.push((dst.clone(), sens, "sink".to_string()));
        }
    }

    let max_rows = left_nodes
        .len()
        .max(mid_nodes.len())
        .max(right_nodes.len())
        .max(1);
    let svg_h = (max_rows * 76 + 64).max(180);
    let svg_w = 900usize;
    let mut coords: HashMap<String, (usize, usize)> = HashMap::new();
    let mut svg = format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {svg_w} {svg_h}\" width=\"100%\" style=\"max-width:920px;background:#0f172a;border-radius:10px;border:1px solid #334155\">\n\
         <defs><marker id=\"dana-arrow\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#94a3b8\"/></marker></defs>\n"
    );

    let columns = [
        (24usize, &left_nodes),
        (330usize, &mid_nodes),
        (636usize, &right_nodes),
    ];
    for (x, nodes) in columns {
        for (idx, (label, is_sens, sub)) in nodes.iter().enumerate() {
            let y = 32 + idx * 72;
            coords.insert(label.clone(), (x, y));
            let fill = if *is_sens { "#451a03" } else { "#1e293b" };
            let stroke = if *is_sens { "#f59e0b" } else { "#38bdf8" };
            let badge = if *is_sens { "#fbbf24" } else { "#cbd5e1" };
            let short = crate::viz::xml_escape(label);
            let sub_esc = crate::viz::xml_escape(sub);
            let _ = writeln!(
                svg,
                "<rect x=\"{x}\" y=\"{y}\" width=\"236\" height=\"50\" rx=\"8\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"1.5\"/>\n\
                 <text x=\"{}\" y=\"{}\" fill=\"{badge}\" font-family=\"monospace\" font-size=\"12\" font-weight=\"600\">{short}</text>\n\
                 <text x=\"{}\" y=\"{}\" fill=\"#94a3b8\" font-family=\"sans-serif\" font-size=\"11\">{sub_esc}</text>",
                x + 12,
                y + 21,
                x + 12,
                y + 39
            );
        }
    }

    for (src, dst, label) in &index.edges {
        if let (Some(&(sx, sy)), Some(&(dx, dy))) = (coords.get(src), coords.get(dst)) {
            let x1 = sx + 236;
            let y1 = sy + 25;
            let x2 = dx;
            let y2 = dy + 25;
            let mid_x = (x1 + x2) / 2;
            let lbl_esc = crate::viz::xml_escape(label);
            let _ = writeln!(
                svg,
                "<path d=\"M {x1} {y1} C {mid_x} {y1}, {mid_x} {y2}, {x2} {y2}\" fill=\"none\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#dana-arrow)\"/>\n\
                 <text x=\"{mid_x}\" y=\"{}\" fill=\"#cbd5e1\" font-family=\"monospace\" font-size=\"10\" text-anchor=\"middle\">{lbl_esc}</text>",
                (y1 + y2) / 2 - 4
            );
        }
    }
    svg.push_str("</svg>");

    let mut rows_html = String::new();
    for c in &index.column_lineage {
        let src_tags = if c.source_tags.is_empty() {
            "public".to_string()
        } else {
            c.source_tags.join(", ")
        };
        let sink_tags = if c.sink_tags.is_empty() {
            "public".to_string()
        } else {
            c.sink_tags.join(", ")
        };
        let _ = writeln!(
            rows_html,
            "<tr><td><code>{}.{}</code></td><td>{}</td><td>{}</td><td><code>{}.{}</code></td><td>{}</td></tr>",
            crate::viz::xml_escape(&c.from_dataset),
            crate::viz::xml_escape(&c.from_col),
            crate::viz::xml_escape(&src_tags),
            crate::viz::xml_escape(&c.transform),
            crate::viz::xml_escape(&c.to_dataset),
            crate::viz::xml_escape(&c.to_col),
            crate::viz::xml_escape(&sink_tags),
        );
    }

    format!(
        "<!doctype html><html><head><meta charset=\"utf-8\"><title>Dana Column &amp; Sensitivity Lineage</title>\
         <style>body{{font-family:system-ui,sans-serif;background:#020617;color:#e2e8f0;margin:24px}}\
         table{{border-collapse:collapse;margin-top:18px;width:100%;max-width:920px;font-size:13px}}\
         th,td{{border:1px solid #334155;padding:6px 10px;text-align:left}}th{{background:#0f172a}}</style>\
         </head><body><h1>Dana Column &amp; Sensitivity Lineage</h1>{svg}\
         <table><thead><tr><th>Source Column</th><th>Source Tags</th><th>Transform</th><th>Sink Column</th><th>Sink Tags</th></tr></thead>\
         <tbody>{rows_html}</tbody></table></body></html>\n"
    )
}

fn render_openlineage_json(index: &CodebaseIndex) -> String {
    let inputs: Vec<JsonValue> = index
        .schemas
        .iter()
        .map(|s| {
            let fields: Vec<JsonValue> = s
                .fields
                .iter()
                .map(|(fname, tags)| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::Str(fname.clone())),
                        ("type".to_string(), JsonValue::Str("TEXT".to_string())),
                        (
                            "tags".to_string(),
                            JsonValue::Array(tags.iter().cloned().map(JsonValue::Str).collect()),
                        ),
                    ])
                })
                .collect();
            JsonValue::Object(vec![
                ("namespace".to_string(), JsonValue::Str("dana".to_string())),
                ("name".to_string(), JsonValue::Str(s.name.clone())),
                (
                    "facets".to_string(),
                    JsonValue::Object(vec![(
                        "schema".to_string(),
                        JsonValue::Object(vec![
                            (
                                "_producer".to_string(),
                                JsonValue::Str(PRODUCER_URI.to_string()),
                            ),
                            (
                                "_schemaURL".to_string(),
                                JsonValue::Str(OL_SCHEMA_FACET_URL.to_string()),
                            ),
                            ("fields".to_string(), JsonValue::Array(fields)),
                        ]),
                    )]),
                ),
            ])
        })
        .collect();

    let mut by_sink: BTreeMap<String, Vec<&ColumnLineageEdge>> = BTreeMap::new();
    for edge in &index.column_lineage {
        by_sink
            .entry(edge.to_dataset.clone())
            .or_default()
            .push(edge);
    }
    let outputs: Vec<JsonValue> = by_sink
        .into_iter()
        .map(|(sink_name, edges)| {
            let mut by_col: BTreeMap<String, Vec<&ColumnLineageEdge>> = BTreeMap::new();
            for e in edges {
                by_col.entry(e.to_col.clone()).or_default().push(e);
            }
            let mut schema_fields = Vec::new();
            let mut col_lineage_fields = Vec::new();
            for (col_name, col_edges) in by_col {
                let mut tags = Vec::new();
                let mut input_fields = Vec::new();
                let mut xform = "DIRECT".to_string();
                for ce in col_edges {
                    tags = merge_tag_vecs(&tags, &ce.sink_tags);
                    if ce.transform != "DIRECT" {
                        xform = ce.transform.clone();
                    }
                    input_fields.push(JsonValue::Object(vec![
                        ("namespace".to_string(), JsonValue::Str("dana".to_string())),
                        ("name".to_string(), JsonValue::Str(ce.from_dataset.clone())),
                        ("field".to_string(), JsonValue::Str(ce.from_col.clone())),
                    ]));
                }
                schema_fields.push(JsonValue::Object(vec![
                    ("name".to_string(), JsonValue::Str(col_name.clone())),
                    ("type".to_string(), JsonValue::Str("ANY".to_string())),
                    (
                        "tags".to_string(),
                        JsonValue::Array(tags.into_iter().map(JsonValue::Str).collect()),
                    ),
                ]));
                col_lineage_fields.push((
                    col_name,
                    JsonValue::Object(vec![
                        ("inputFields".to_string(), JsonValue::Array(input_fields)),
                        (
                            "transformationDescription".to_string(),
                            JsonValue::Str(format!("dana {xform}")),
                        ),
                        ("transformationType".to_string(), JsonValue::Str(xform)),
                    ]),
                ));
            }
            JsonValue::Object(vec![
                ("namespace".to_string(), JsonValue::Str("dana".to_string())),
                ("name".to_string(), JsonValue::Str(sink_name)),
                (
                    "facets".to_string(),
                    JsonValue::Object(vec![
                        (
                            "schema".to_string(),
                            JsonValue::Object(vec![
                                (
                                    "_producer".to_string(),
                                    JsonValue::Str(PRODUCER_URI.to_string()),
                                ),
                                (
                                    "_schemaURL".to_string(),
                                    JsonValue::Str(OL_SCHEMA_FACET_URL.to_string()),
                                ),
                                ("fields".to_string(), JsonValue::Array(schema_fields)),
                            ]),
                        ),
                        (
                            "columnLineage".to_string(),
                            JsonValue::Object(vec![
                                (
                                    "_producer".to_string(),
                                    JsonValue::Str(PRODUCER_URI.to_string()),
                                ),
                                (
                                    "_schemaURL".to_string(),
                                    JsonValue::Str(OL_COL_LINEAGE_FACET_URL.to_string()),
                                ),
                                ("fields".to_string(), JsonValue::Object(col_lineage_fields)),
                            ]),
                        ),
                    ]),
                ),
            ])
        })
        .collect();

    let run_seed = index.files.join("|");
    let run_hex = to_hex_lower(&sha256(run_seed.as_bytes()));
    let run_uuid = format!(
        "{}-{}-{}-{}-{}",
        &run_hex[0..8],
        &run_hex[8..12],
        &run_hex[12..16],
        &run_hex[16..20],
        &run_hex[20..32]
    );
    let now_micros = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0i64, |d| i64::try_from(d.as_micros()).unwrap_or(i64::MAX));
    let event_time = format!("{}Z", format_iso_timestamp(now_micros));
    let job_name = index
        .functions
        .first()
        .map(|f| {
            if f.module.is_empty() {
                f.name.clone()
            } else {
                format!("{}.{}", f.module, f.name)
            }
        })
        .unwrap_or_else(|| "dana_lineage".to_string());

    let obj = JsonValue::Object(vec![
        (
            "eventType".to_string(),
            JsonValue::Str("COMPLETE".to_string()),
        ),
        ("eventTime".to_string(), JsonValue::Str(event_time)),
        (
            "producer".to_string(),
            JsonValue::Str(PRODUCER_URI.to_string()),
        ),
        (
            "schemaURL".to_string(),
            JsonValue::Str(OL_SCHEMA_URL.to_string()),
        ),
        (
            "run".to_string(),
            JsonValue::Object(vec![("runId".to_string(), JsonValue::Str(run_uuid))]),
        ),
        (
            "job".to_string(),
            JsonValue::Object(vec![
                ("namespace".to_string(), JsonValue::Str("dana".to_string())),
                ("name".to_string(), JsonValue::Str(job_name)),
            ]),
        ),
        ("inputs".to_string(), JsonValue::Array(inputs)),
        ("outputs".to_string(), JsonValue::Array(outputs)),
    ]);
    format!("{}\n", to_json_compact(&obj))
}

/// Render [`CodebaseIndex`] as a zero-LLM structured JSON symbol/schema/relation index.
#[must_use]
pub fn render_index_json(index: &CodebaseIndex) -> String {
    let schemas: Vec<JsonValue> = index
        .schemas
        .iter()
        .map(|s| {
            let fields: Vec<JsonValue> = s
                .fields
                .iter()
                .map(|(n, tags)| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::Str(n.clone())),
                        (
                            "tags".to_string(),
                            JsonValue::Array(tags.iter().cloned().map(JsonValue::Str).collect()),
                        ),
                    ])
                })
                .collect();
            let keys: Vec<JsonValue> = s
                .keys
                .iter()
                .map(|k| JsonValue::Array(k.iter().cloned().map(JsonValue::Str).collect()))
                .collect();
            let relations: Vec<JsonValue> = s
                .relations
                .iter()
                .map(|(kind, name, target, on_col)| {
                    JsonValue::Object(vec![
                        ("kind".to_string(), JsonValue::Str(kind.clone())),
                        ("name".to_string(), JsonValue::Str(name.clone())),
                        ("target".to_string(), JsonValue::Str(target.clone())),
                        ("on".to_string(), JsonValue::Str(on_col.clone())),
                    ])
                })
                .collect();
            JsonValue::Object(vec![
                ("file".to_string(), JsonValue::Str(s.file.clone())),
                ("module".to_string(), JsonValue::Str(s.module.clone())),
                ("name".to_string(), JsonValue::Str(s.name.clone())),
                ("fields".to_string(), JsonValue::Array(fields)),
                ("keys".to_string(), JsonValue::Array(keys)),
                ("relations".to_string(), JsonValue::Array(relations)),
            ])
        })
        .collect();
    let functions: Vec<JsonValue> = index
        .functions
        .iter()
        .map(|f| {
            JsonValue::Object(vec![
                ("file".to_string(), JsonValue::Str(f.file.clone())),
                ("module".to_string(), JsonValue::Str(f.module.clone())),
                ("name".to_string(), JsonValue::Str(f.name.clone())),
                (
                    "params".to_string(),
                    JsonValue::Array(f.params.iter().cloned().map(JsonValue::Str).collect()),
                ),
            ])
        })
        .collect();
    let edges: Vec<JsonValue> = index
        .edges
        .iter()
        .map(|(from, to, label)| {
            JsonValue::Object(vec![
                ("from".to_string(), JsonValue::Str(from.clone())),
                ("to".to_string(), JsonValue::Str(to.clone())),
                ("label".to_string(), JsonValue::Str(label.clone())),
            ])
        })
        .collect();
    let column_lineage: Vec<JsonValue> = index
        .column_lineage
        .iter()
        .map(|c| {
            JsonValue::Object(vec![
                (
                    "from_dataset".to_string(),
                    JsonValue::Str(c.from_dataset.clone()),
                ),
                ("from_col".to_string(), JsonValue::Str(c.from_col.clone())),
                (
                    "to_dataset".to_string(),
                    JsonValue::Str(c.to_dataset.clone()),
                ),
                ("to_col".to_string(), JsonValue::Str(c.to_col.clone())),
                (
                    "source_tags".to_string(),
                    JsonValue::Array(c.source_tags.iter().cloned().map(JsonValue::Str).collect()),
                ),
                (
                    "sink_tags".to_string(),
                    JsonValue::Array(c.sink_tags.iter().cloned().map(JsonValue::Str).collect()),
                ),
                ("transform".to_string(), JsonValue::Str(c.transform.clone())),
            ])
        })
        .collect();
    let obj = JsonValue::Object(vec![
        (
            "files".to_string(),
            JsonValue::Array(index.files.iter().cloned().map(JsonValue::Str).collect()),
        ),
        ("schemas".to_string(), JsonValue::Array(schemas)),
        ("functions".to_string(), JsonValue::Array(functions)),
        ("edges".to_string(), JsonValue::Array(edges)),
        (
            "column_lineage".to_string(),
            JsonValue::Array(column_lineage),
        ),
    ]);
    format!("{}\n", to_json_compact(&obj))
}

fn mermaid_id(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn resolve_loopback_modb_addr(host_port: &str) -> Result<SocketAddr, String> {
    let host = if let Some(rest) = host_port.strip_prefix('[') {
        rest.split_once("]:")
            .map(|(h, _)| h)
            .ok_or_else(|| format!("invalid MoDB IPv6 address `{host_port}`"))?
    } else {
        host_port
            .rsplit_once(':')
            .map(|(h, _)| h)
            .ok_or_else(|| format!("MoDB URL missing `:port` in `{host_port}`"))?
    };

    if !(host == "127.0.0.1" || host.eq_ignore_ascii_case("localhost") || host == "::1") {
        return Err(format!(
            "`dana schema-sync --modb` is confined to loopback hosts (127.0.0.1, localhost, ::1), got `{host}`"
        ));
    }

    let addrs: Vec<SocketAddr> = host_port
        .to_socket_addrs()
        .map_err(|e| format!("cannot resolve MoDB `{host_port}`: {e}"))?
        .collect();
    addrs
        .into_iter()
        .find(|a| a.ip().is_loopback())
        .ok_or_else(|| {
            format!("`dana schema-sync --modb` resolved non-loopback address for `{host_port}`")
        })
}

/// Sync a local MoDB `/describe` HTTP endpoint (confined to loopback with timeouts) into a
/// [`crate::db::schema_lock::LockedDb`] snapshot, preserving sensitivity tags reported by MoDB.
///
/// # Errors
/// Returns an error string if the target host is non-loopback, on HTTP fetch timeout/failure, or on JSON parse failure.
pub fn fetch_modb_locked_db(
    db_name: &str,
    base_url: &str,
) -> Result<crate::db::schema_lock::LockedDb, String> {
    let trimmed = base_url.trim_end_matches('/');
    let url = if trimmed.ends_with("/describe") {
        trimmed.to_string()
    } else {
        format!("{trimmed}/describe")
    };
    let rest = url.strip_prefix("http://").ok_or_else(|| {
        "dana schema-sync --modb expects `http://<loopback-host>:<port>[/describe]`".to_string()
    })?;
    let (host_port, req_path) = match rest.split_once('/') {
        Some((hp, p)) => (hp, format!("/{p}")),
        None => (rest, "/describe".to_string()),
    };
    let addr = resolve_loopback_modb_addr(host_port)?;
    let mut stream = TcpStream::connect_timeout(&addr, MODB_CONNECT_TIMEOUT)
        .map_err(|e| format!("cannot connect to MoDB `{host_port}`: {e}"))?;
    stream
        .set_read_timeout(Some(MODB_IO_TIMEOUT))
        .map_err(|e| e.to_string())?;
    stream
        .set_write_timeout(Some(MODB_IO_TIMEOUT))
        .map_err(|e| e.to_string())?;

    write!(
        stream,
        "GET {req_path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n\r\n"
    )
    .map_err(|e| e.to_string())?;
    stream.flush().map_err(|e| e.to_string())?;

    let mut raw = String::new();
    stream
        .take(MAX_MODB_RESPONSE_BYTES)
        .read_to_string(&mut raw)
        .map_err(|e| e.to_string())?;
    let body = raw
        .split_once("\r\n\r\n")
        .map_or(raw.as_str(), |(_, b)| b)
        .trim();
    let parsed = crate::formats::json::parse_json(body)
        .map_err(|e| format!("invalid MoDB /describe JSON: {e}"))?;
    let mut tables = Vec::new();
    let tbl_arr = parsed
        .get("tables")
        .and_then(|v| match v {
            JsonValue::Array(a) => Some(a.as_slice()),
            _ => None,
        })
        .unwrap_or(&[]);
    for t in tbl_arr {
        let Some(tname) = t.get("name").and_then(JsonValue::as_str) else {
            continue;
        };
        let mut cols = Vec::new();
        if let Some(JsonValue::Array(carr)) = t.get("columns") {
            for c in carr {
                let Some(cname) = c.get("name").and_then(JsonValue::as_str) else {
                    continue;
                };
                let cty = c
                    .get("type")
                    .and_then(JsonValue::as_str)
                    .map_or(ScalarTy::Text, map_modb_ty);
                let nullable = matches!(c.get("nullable"), Some(JsonValue::Bool(true)));
                let mut tags = TagSet::empty();
                if let Some(JsonValue::Array(tarr)) = c.get("tags") {
                    for tv in tarr {
                        if let Some(ts) = tv.as_str() {
                            tags = tags.union(&TagSet::singleton(ts));
                        }
                    }
                }
                let pk = matches!(c.get("primary_key"), Some(JsonValue::Bool(true)));
                cols.push(crate::db::schema_lock::LockedCol {
                    name: cname.to_string(),
                    ty: cty,
                    nullable,
                    pk,
                    tags,
                });
            }
        }
        tables.push(crate::db::schema_lock::LockedTable {
            name: tname.to_string(),
            cols,
        });
    }
    Ok(crate::db::schema_lock::LockedDb {
        name: db_name.to_string(),
        dialect: crate::db::SqlDialect::Sqlite,
        tables,
    })
}

fn map_modb_ty(raw: &str) -> ScalarTy {
    match raw.to_ascii_lowercase().as_str() {
        "int" | "integer" | "bigint" => ScalarTy::Int,
        "float" | "double" | "real" => ScalarTy::Float,
        "decimal" | "numeric" => ScalarTy::Decimal,
        "bool" | "boolean" => ScalarTy::Bool,
        "date" => ScalarTy::Date,
        "timestamp" | "datetime" => ScalarTy::Timestamp,
        "bytes" | "blob" => ScalarTy::Bytes,
        _ => ScalarTy::Text,
    }
}
