//! Reactive notebook DAG engine, caching (`Arc<VmTable>`), path confinement,
//! source attachment (files, SQLite/Postgres, MoDB `/describe`), and plan explanation.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crate::base::{FileId, SourceMap, render_diagnostic};
use crate::check::resolve::STDLIB_MODULES;
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::bigint::BigInt;
use crate::core::check::policy_allows_local_http;
use crate::core::syntax::{
    AggKind, BUILT_IN_TAGS, ColSpec, Float64, Ident, LTy, LocalHttpTarget, Policy, ScalarTy,
    TableTy, TagSet, Ty,
};
use crate::db::postgres::PostgresDriver;
use crate::db::schema_lock::{
    LockedCol, LockedTable, SCHEMA_LOCK_VERSION, SchemaLock, SchemaLockFile, merge_schema_lock,
};
use crate::db::{DbUri, SqlDialect, open_connection, parse_attach_spec};
use crate::ffi::{SqliteConn, SqliteOpenMode, SqliteValueType, StepResult};
use crate::formats::compress::strip_compression_ext;
use crate::formats::infer::{
    InferFormat, InferredSchema, InferredTy, classify_text_cell, default_schema_name_from_path,
    infer_schema_from_file, looks_like_pii_column, read_csv_file_untyped, read_jsonl_file_untyped,
};
use crate::formats::json::JsonValue;
use crate::formats::parquet::{infer_parquet_schema_from_file, read_parquet_file_untyped};
use crate::formats::xlsx::{infer_xlsx_schema_from_file, read_xlsx_file_untyped};
use crate::lower::lower_program;
use crate::net::{HttpsClientConfig, local_http_get_json, parse_loopback_authority};
use crate::oracle::value::{TableRow, TableVal, Val};
use crate::plan::{
    bind_exec_plan_sources, bind_lty_in_scope, exec_plan_db_names,
    explain_exec_plan_with_pushdown_scoped,
};
use crate::repl::{
    UntypedCallSite, apply_span_replacements, collect_let_plans_and_scope, collect_lhs_bound_names,
    collect_plans_in_expr, collect_untyped_calls_stmt, escape_dana_str,
    incompatible_locked_table_reason, is_comment_only, is_valid_lower_ident,
    locked_table_to_schema_name, render_locked_table_schema, render_table_ty_as_schema,
    render_untyped_public_schema, walk_stmt_exprs,
};
use crate::runtime::{EvalProgramResult, ExecExpr, ExecPlan, RunConfig, StructLayout};
use crate::stats::profile::format_scalar_ty_name;
use crate::syntax::{
    CallArg, Expr, ExprKind, ForTarget, FragmentItem, Stmt, StmtKind, TokenKind, TopItem, TypeArg,
    TypeExpr, TypeKind, lex, parse_fragment, parse_module,
};
use crate::viz::svg::render_chart_svg;
use crate::vm::eval_exec_entry_vm;
use crate::vm::ops::VmTable;

use super::KernelConfig;
use super::protocol::{
    RowsError, RowsPage, RowsQuery, cell_value_to_json, check_chart_export_allowed,
    compute_profile_json, effective_reveal_tags, json_arr, json_bool, json_obj, json_str, json_u64,
    json_usize, query_table_rows,
};

const KERNEL_ENTRY_FN: &str = "__kernel_entry";

/// Kind of notebook cell inside [`KernelEngine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellKind {
    Code,
    Sql,
    Markdown,
}

impl CellKind {
    /// Parse `"code"`, `"sql"`, or `"markdown"`.
    ///
    /// # Errors
    /// Returns an error string on unrecognized kinds.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "code" | "dana" | "" => Ok(Self::Code),
            "sql" => Ok(Self::Sql),
            "markdown" | "md" => Ok(Self::Markdown),
            other => Err(format!("unknown cell kind `{other}`")),
        }
    }

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Code => "code",
            Self::Sql => "sql",
            Self::Markdown => "markdown",
        }
    }
}

/// Execution status of a cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellStatus {
    Pending,
    Ok,
    Error,
    Interrupted,
}

impl CellStatus {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::Ok => "ok",
            Self::Error => "error",
            Self::Interrupted => "interrupted",
        }
    }
}

/// Specification passed into `/v1/cells/upsert`.
#[derive(Clone, Debug)]
pub struct CellSpec {
    pub id: String,
    pub kind: CellKind,
    pub source: String,
    pub order: Option<usize>,
    pub db: Option<String>,
    pub result_var: Option<String>,
}

/// Cached evaluated binding from a notebook cell.
#[derive(Clone, Debug)]
pub struct CachedBinding {
    pub name: String,
    pub lty: LTy,
    pub val: Val,
}

/// Recorded state of one notebook cell.
#[derive(Clone, Debug)]
pub struct CellState {
    pub id: String,
    pub kind: CellKind,
    pub source: String,
    pub order: usize,
    pub db: Option<String>,
    pub result_var: Option<String>,
    pub source_hash: u64,
    pub dirty: bool,
    pub uses: Vec<String>,
    pub top_decls: Vec<TopDeclRecord>,
    pub defines_vars: Vec<String>,
    pub defines_decls: Vec<String>,
    pub reads: Vec<String>,
    pub exec_count: u64,
    pub last_elapsed_ms: u64,
    pub status: CellStatus,
    pub bindings: Vec<CachedBinding>,
    pub primary_val: Option<(LTy, Val)>,
    pub struct_layouts: HashMap<Ident, StructLayout>,
    pub stdout: Vec<String>,
    pub stderr: Vec<String>,
    pub error: Option<String>,
    pub replay_code: Option<String>,
    pub untyped_schemas: Vec<InferredSchema>,
}

#[derive(Clone, Debug)]
pub struct TopDeclRecord {
    pub kind: &'static str,
    pub name: String,
    pub source: String,
}

/// Attached external source metadata (`file`, `db`, or `modb`).
#[derive(Clone, Debug)]
pub struct AttachedSource {
    pub id: String,
    pub kind: String,
    pub label: String,
    pub uri_or_path: String,
    pub tables: Vec<SourceTableMeta>,
}

#[derive(Clone, Debug)]
pub struct SourceTableMeta {
    pub name: String,
    pub schema_name: String,
    pub schema_src: String,
    pub read_snippet: String,
    pub cols: Vec<SourceColMeta>,
}

#[derive(Clone, Debug)]
pub struct SourceColMeta {
    pub name: String,
    pub ty: String,
    pub nullable: bool,
    pub pii_hint: bool,
    pub tags: Vec<String>,
}

/// Structured error mapped to HTTP status codes by `server.rs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelErr {
    BadRequest(String),
    NotFound(String),
    Forbidden(String),
    Internal(String),
}

impl From<RowsError> for KernelErr {
    fn from(e: RowsError) -> Self {
        match e {
            RowsError::BadRequest(m) => Self::BadRequest(m),
            RowsError::Forbidden(m) => Self::Forbidden(m),
        }
    }
}

/// Reactive Dana notebook kernel state.
#[derive(Debug)]
pub struct KernelEngine {
    pub cfg: KernelConfig,
    pub canon_work_dir: PathBuf,
    pub cells: HashMap<String, CellState>,
    pub next_order: usize,
    pub sources: HashMap<String, AttachedSource>,
    pub schema_lock: Option<SchemaLockFile>,
    pub db_bindings: Vec<(String, String)>,
    pub sqlite_attachments: Vec<(Option<String>, String, String)>,
}

impl KernelEngine {
    /// Create a new [`KernelEngine`] confined to `cfg.work_dir`.
    ///
    /// # Errors
    /// Returns an error if `cfg.work_dir` cannot be resolved/canonicalized.
    pub fn new(cfg: KernelConfig) -> Result<Self, String> {
        let canon_work_dir = fs::canonicalize(&cfg.work_dir).map_err(|e| {
            format!(
                "kernel work directory `{}` is inaccessible: {e}",
                cfg.work_dir.display()
            )
        })?;
        Ok(Self {
            schema_lock: cfg.schema_lock.clone(),
            db_bindings: cfg.db_bindings.clone(),
            sqlite_attachments: cfg.sqlite_attachments.clone(),
            cfg,
            canon_work_dir,
            cells: HashMap::new(),
            next_order: 1,
            sources: HashMap::new(),
        })
    }

    #[must_use]
    pub fn policy(&self) -> Option<&Policy> {
        self.cfg.policy.as_ref()
    }

    #[must_use]
    pub fn reveal_tags(&self) -> TagSet {
        effective_reveal_tags(self.policy(), &self.cfg.show_sensitive)
    }

    /// Resolve a user-supplied path strictly within `canon_work_dir`.
    /// Rejects `..`, null bytes, and escaping symlinks.
    ///
    /// # Errors
    /// Returns [`KernelErr::Forbidden`] or [`KernelErr::BadRequest`] on unsafe/invalid paths.
    pub fn confine_work_dir_path(&self, raw_path: &str) -> Result<PathBuf, KernelErr> {
        if raw_path.is_empty() || raw_path.contains('\0') {
            return Err(KernelErr::BadRequest("invalid empty file path".to_string()));
        }
        let p = Path::new(raw_path);
        for comp in p.components() {
            if matches!(comp, Component::ParentDir | Component::Prefix(_)) {
                return Err(KernelErr::Forbidden(format!(
                    "path traversal is forbidden outside work_dir: `{raw_path}`"
                )));
            }
        }
        let joined = if p.is_absolute() {
            p.to_path_buf()
        } else {
            self.canon_work_dir.join(p)
        };

        if joined.exists() {
            let canon = fs::canonicalize(&joined)
                .map_err(|e| KernelErr::BadRequest(format!("cannot access `{raw_path}`: {e}")))?;
            if !canon.starts_with(&self.canon_work_dir) {
                return Err(KernelErr::Forbidden(format!(
                    "path escapes kernel work directory: `{raw_path}`"
                )));
            }
            return Ok(canon);
        }

        // Non-existent path (e.g. write target): verify nearest existing ancestor is inside work_dir.
        let mut ancestor = joined.parent();
        while let Some(dir) = ancestor {
            if dir.exists() {
                let canon_dir = fs::canonicalize(dir).map_err(|e| {
                    KernelErr::BadRequest(format!("cannot access `{}`: {e}", dir.display()))
                })?;
                if !canon_dir.starts_with(&self.canon_work_dir) {
                    return Err(KernelErr::Forbidden(format!(
                        "path escapes kernel work directory: `{raw_path}`"
                    )));
                }
                let rel_tail = joined
                    .strip_prefix(dir)
                    .map_err(|_| KernelErr::Forbidden("invalid confined path".to_string()))?;
                return Ok(canon_dir.join(rel_tail));
            }
            ancestor = dir.parent();
        }
        Err(KernelErr::Forbidden(format!(
            "path is outside kernel work directory: `{raw_path}`"
        )))
    }

    /// Analyze a cell specification without mutating engine state.
    fn build_cell_state(
        &self,
        spec: CellSpec,
        order: usize,
        existing: Option<&CellState>,
    ) -> Result<CellState, KernelErr> {
        let source_hash = compute_cell_hash(
            spec.kind,
            &spec.source,
            spec.db.as_deref(),
            spec.result_var.as_deref(),
        );
        let unchanged = existing.is_some_and(|e| {
            e.source_hash == source_hash && e.status == CellStatus::Ok && !e.dirty
        });
        let mut state = if unchanged && let Some(prev) = existing {
            let mut cloned = prev.clone();
            cloned.order = order;
            return Ok(cloned);
        } else {
            CellState {
                id: spec.id,
                kind: spec.kind,
                source: spec.source.clone(),
                order,
                db: spec.db,
                result_var: spec.result_var.clone(),
                source_hash,
                dirty: true,
                uses: Vec::new(),
                top_decls: Vec::new(),
                defines_vars: Vec::new(),
                defines_decls: Vec::new(),
                reads: Vec::new(),
                exec_count: existing.map_or(0, |e| e.exec_count),
                last_elapsed_ms: existing.map_or(0, |e| e.last_elapsed_ms),
                status: CellStatus::Pending,
                bindings: Vec::new(),
                primary_val: None,
                struct_layouts: HashMap::new(),
                stdout: Vec::new(),
                stderr: Vec::new(),
                error: None,
                replay_code: None,
                untyped_schemas: Vec::new(),
            }
        };
        if state.kind == CellKind::Sql
            && let Some(ref var_name) = state.result_var
            && !var_name.trim().is_empty()
        {
            state.defines_vars.push(var_name.trim().to_string());
        }

        if spec.kind != CellKind::Code {
            return Ok(state);
        }

        let (uses, body_src) = split_use_lines(&spec.source);
        state.uses = uses;

        if is_comment_only(&body_src) {
            return Ok(state);
        }

        let mut sm = SourceMap::new();
        let fid = sm.add_file(format!("<cell:{}>", state.id), format!("{body_src}\n"));
        let frag = parse_fragment(fid, &format!("{body_src}\n"))
            .map_err(|d| KernelErr::BadRequest(render_diagnostic(&d, &sm)))?;

        let mut local_defined: HashSet<String> = HashSet::new();
        let mut reads_set: HashSet<String> = HashSet::new();
        let mut decl_seen: HashSet<String> = HashSet::new();
        let mut var_seen: HashSet<String> = HashSet::new();

        for item in &frag.items {
            match item {
                FragmentItem::Top(top) => {
                    let (kind, name) = top_item_kind_name(top);
                    let snippet = body_src
                        .get(top.span().start as usize..top.span().end as usize)
                        .unwrap_or("")
                        .to_string();
                    state.top_decls.push(TopDeclRecord {
                        kind,
                        name: name.clone(),
                        source: snippet,
                    });
                    if decl_seen.insert(name.clone()) {
                        state.defines_decls.push(name);
                    }
                    collect_top_reads(top, &mut local_defined, &mut reads_set)?;
                }
                FragmentItem::Stmt(stmt) => {
                    collect_stmt_reads(stmt, &mut local_defined, &mut reads_set)?;
                    let mut lhs_vars = Vec::new();
                    match &stmt.kind {
                        StmtKind::Var { name, .. } => lhs_vars.push(name.name.clone()),
                        StmtKind::Assign { lhs, .. } => collect_lhs_bound_names(lhs, &mut lhs_vars),
                        _ => {}
                    }
                    for v in lhs_vars {
                        local_defined.insert(v.clone());
                        if var_seen.insert(v.clone()) {
                            state.defines_vars.push(v);
                        }
                    }
                }
            }
        }

        // Remove known built-ins, stdlib modules, DB names, and self-defined symbols from `reads`.
        let db_names: HashSet<&str> = self.db_bindings.iter().map(|(n, _)| n.as_str()).collect();
        let mut reads: Vec<String> = reads_set
            .into_iter()
            .filter(|sym| {
                !state.defines_vars.contains(sym)
                    && !state.defines_decls.contains(sym)
                    && !is_builtin_symbol(sym)
                    && !db_names.contains(sym.as_str())
                    && !self
                        .db_bindings
                        .iter()
                        .any(|(n, _)| n.to_ascii_lowercase() == *sym)
            })
            .collect();
        reads.sort();
        state.reads = reads;
        Ok(state)
    }

    /// Upsert one or more cells cleanly (validating duplicates and acyclicity before commit).
    ///
    /// # Errors
    /// Returns [`KernelErr::BadRequest`] on syntax errors, duplicate variable/declaration defs
    /// across cells, or dependency cycles.
    pub fn upsert_cells(&mut self, specs: Vec<CellSpec>) -> Result<Vec<String>, KernelErr> {
        let mut candidate = self.cells.clone();
        let mut next_ord = self.next_order;
        let mut touched = Vec::with_capacity(specs.len());

        for spec in specs {
            if spec.id.trim().is_empty() {
                return Err(KernelErr::BadRequest(
                    "cell `id` cannot be empty".to_string(),
                ));
            }
            let existing = candidate.get(&spec.id).cloned();
            let order = spec.order.unwrap_or_else(|| {
                existing.as_ref().map_or_else(
                    || {
                        let o = next_ord;
                        next_ord += 1;
                        o
                    },
                    |e| e.order,
                )
            });
            let cell = self.build_cell_state(spec, order, existing.as_ref())?;
            touched.push(cell.id.clone());
            candidate.insert(cell.id.clone(), cell);
        }

        validate_no_duplicates(&candidate)?;
        let _ = topo_sort_cells(&candidate)?;

        let mut dirty_roots = Vec::new();
        for cid in &touched {
            if candidate.get(cid).is_some_and(|c| c.dirty) {
                dirty_roots.push(cid.clone());
            }
        }
        for root in &dirty_roots {
            let deps = downstream_closure(&candidate, root);
            for dep_id in deps {
                if let Some(c) = candidate.get_mut(&dep_id) {
                    c.dirty = true;
                }
            }
        }

        self.cells = candidate;
        self.next_order = next_ord;
        Ok(touched)
    }

    /// Delete a cell from the notebook DAG.
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] if `cell_id` does not exist.
    pub fn delete_cell(&mut self, cell_id: &str) -> Result<(), KernelErr> {
        if self.cells.remove(cell_id).is_none() {
            return Err(KernelErr::NotFound(format!("cell `{cell_id}` not found")));
        }
        Ok(())
    }

    /// Ordered cell IDs across the whole notebook DAG.
    ///
    /// # Errors
    /// Returns [`KernelErr::BadRequest`] if the DAG contains a cycle.
    pub fn topo_order(&self) -> Result<Vec<String>, KernelErr> {
        topo_sort_cells(&self.cells)
    }

    /// Run either all cells (`target == None`) or `target` plus its transitive dependents in topo order.
    /// Does NOT re-run clean upstream cells!
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] if `target` is missing or [`KernelErr::BadRequest`] on DAG cycle.
    pub fn run_cells(&mut self, target: Option<&str>) -> Result<Vec<String>, KernelErr> {
        let targets = target.map(|t| vec![t.to_string()]);
        let (executed, _) =
            self.run_cells_with_opts(targets.as_deref(), true, false, None, |_, _| {})?;
        Ok(executed)
    }

    /// Run a batch of target cells (or all cells when `targets == None`) in one topological pass,
    /// skipping clean unchanged cells when `force == false`, supporting cooperative cancellation,
    /// policy-checked `dry_run`, and live SSE event callbacks.
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] if any target is missing or [`KernelErr::BadRequest`] on cycle.
    pub fn run_cells_with_opts<F>(
        &mut self,
        targets: Option<&[String]>,
        force: bool,
        dry_run: bool,
        cancel: Option<&Arc<AtomicBool>>,
        mut on_event: F,
    ) -> Result<(Vec<String>, bool), KernelErr>
    where
        F: FnMut(&str, &JsonValue),
    {
        let order = topo_sort_cells(&self.cells)?;
        let wave: Vec<String> = match targets {
            None => order,
            Some(roots) => {
                let mut closure = HashSet::new();
                for root_id in roots {
                    if !self.cells.contains_key(root_id) {
                        return Err(KernelErr::NotFound(format!("cell `{root_id}` not found")));
                    }
                    closure.extend(downstream_closure(&self.cells, root_id));
                }
                order
                    .into_iter()
                    .filter(|id| closure.contains(id))
                    .collect()
            }
        };

        let mut executed = Vec::new();
        let mut interrupted = false;
        for cid in &wave {
            if !force
                && self
                    .cells
                    .get(cid)
                    .is_some_and(|c| !c.dirty && c.status == CellStatus::Ok)
            {
                continue;
            }
            if cancel.is_some_and(|flag| flag.load(Ordering::SeqCst)) {
                interrupted = true;
                if let Some(c) = self.cells.get_mut(cid) {
                    c.status = CellStatus::Interrupted;
                }
                on_event(
                    "interrupted",
                    &json_obj(vec![("cell_id", json_str(cid.clone()))]),
                );
                break;
            }
            on_event(
                "cell_started",
                &json_obj(vec![("cell_id", json_str(cid.clone()))]),
            );
            self.execute_single_cell(cid, dry_run)?;
            executed.push(cid.clone());
            if let Some(c) = self.cells.get(cid) {
                for line in &c.stdout {
                    on_event(
                        "stdout",
                        &json_obj(vec![
                            ("cell_id", json_str(cid.clone())),
                            ("line", json_str(line.clone())),
                        ]),
                    );
                }
                if c.status == CellStatus::Error {
                    on_event(
                        "cell_error",
                        &json_obj(vec![
                            ("cell_id", json_str(cid.clone())),
                            ("error", json_str(c.error.clone().unwrap_or_default())),
                        ]),
                    );
                } else {
                    on_event(
                        "cell_finished",
                        &json_obj(vec![
                            ("cell_id", json_str(cid.clone())),
                            ("status", json_str(c.status.as_str())),
                            ("elapsed_ms", json_u64(c.last_elapsed_ms)),
                        ]),
                    );
                }
            }
        }
        Ok((executed, interrupted))
    }

    fn execute_single_cell(&mut self, cell_id: &str, dry_run: bool) -> Result<(), KernelErr> {
        let cell = self
            .cells
            .get(cell_id)
            .cloned()
            .ok_or_else(|| KernelErr::NotFound(format!("cell `{cell_id}` not found")))?;

        let start = Instant::now();
        match cell.kind {
            CellKind::Markdown => {
                if let Some(c) = self.cells.get_mut(cell_id) {
                    c.status = CellStatus::Ok;
                    c.dirty = false;
                    c.exec_count += 1;
                    c.last_elapsed_ms = elapsed_ms(start.elapsed());
                    c.error = None;
                    c.bindings.clear();
                    c.stdout.clear();
                    c.stderr.clear();
                    c.primary_val = Some((LTy::public(Ty::Text), Val::Text(c.source.clone())));
                }
                return Ok(());
            }
            CellKind::Sql => {
                let res = self.execute_sql_cell(&cell);
                let elapsed = elapsed_ms(start.elapsed());
                if let Some(c) = self.cells.get_mut(cell_id) {
                    c.exec_count += 1;
                    c.last_elapsed_ms = elapsed;
                    c.stdout.clear();
                    c.stderr.clear();
                    c.bindings.clear();
                    match res {
                        Ok((vm, tt)) => {
                            let arc_vm = Arc::new(vm);
                            let lty = LTy::new(Ty::Table(tt), TagSet::empty());
                            let val = Val::Columnar(arc_vm);
                            c.status = CellStatus::Ok;
                            c.dirty = false;
                            c.error = None;
                            if let Some(ref var_name) = c.result_var
                                && !var_name.trim().is_empty()
                            {
                                c.bindings.push(CachedBinding {
                                    name: var_name.trim().to_string(),
                                    lty: lty.clone(),
                                    val: val.clone(),
                                });
                            }
                            c.primary_val = Some((lty, val));
                        }
                        Err(msg) => {
                            c.status = CellStatus::Error;
                            c.dirty = true;
                            c.error = Some(msg);
                            c.primary_val = None;
                        }
                    }
                }
                return Ok(());
            }
            CellKind::Code => {}
        }

        let order = topo_sort_cells(&self.cells)?;
        let pos = order
            .iter()
            .position(|id| id == cell_id)
            .unwrap_or(order.len());
        let upstream_ids = &order[..pos];

        let outcome = self.compile_and_eval_code_cell(&cell, upstream_ids, dry_run);
        let elapsed = elapsed_ms(start.elapsed());

        if let Some(c) = self.cells.get_mut(cell_id) {
            c.exec_count += 1;
            c.last_elapsed_ms = elapsed;
            match outcome {
                Ok(ok) => {
                    c.status = CellStatus::Ok;
                    c.dirty = false;
                    c.error = None;
                    c.bindings = ok.bindings;
                    c.primary_val = ok.primary_val;
                    c.struct_layouts = ok.struct_layouts;
                    c.stdout = ok.stdout;
                    c.stderr = ok.stderr;
                    c.replay_code = ok.replay_code;
                    c.untyped_schemas = ok.untyped_schemas;
                }
                Err(err_msg) => {
                    c.status = CellStatus::Error;
                    c.dirty = true;
                    c.error = Some(err_msg);
                    c.bindings.clear();
                    c.primary_val = None;
                }
            }
        }
        Ok(())
    }

    fn collect_upstream_context(
        &self,
        cell: &CellState,
        upstream_ids: &[String],
    ) -> CellCompileContext {
        let mut uses = vec!["use Stats".to_string()];
        let mut top_decls = Vec::new();
        let mut upstream_vars: Vec<CachedBinding> = Vec::new();
        let mut replay_stmts: Vec<String> = Vec::new();

        for uid in upstream_ids {
            if let Some(uc) = self.cells.get(uid) {
                for u in &uc.uses {
                    if !uses.contains(u) {
                        uses.push(u.clone());
                    }
                }
                for td in &uc.top_decls {
                    top_decls.retain(|d: &TopDeclRecord| !(d.kind == td.kind && d.name == td.name));
                    top_decls.push(td.clone());
                }
                for b in &uc.bindings {
                    upstream_vars.retain(|existing| existing.name != b.name);
                    upstream_vars.push(b.clone());
                }
                if let Some(ref rc) = uc.replay_code {
                    replay_stmts.push(rc.clone());
                }
            }
        }
        for u in &cell.uses {
            if !uses.contains(u) {
                uses.push(u.clone());
            }
        }
        for td in &cell.top_decls {
            top_decls.retain(|d| !(d.kind == td.kind && d.name == td.name));
            top_decls.push(td.clone());
        }

        CellCompileContext {
            uses,
            top_decls,
            upstream_vars,
            replay_stmts,
        }
    }

    fn build_module_for_cell(
        &self,
        cell: &CellState,
        upstream_ids: &[String],
        extra_schemas: &[String],
        params_extra: &[(String, String)],
        stmts: &[String],
        tail_expr: &str,
    ) -> (String, HashMap<String, TagSet>) {
        let ctx = self.collect_upstream_context(cell, upstream_ids);

        let mut custom_tags: Vec<String> = Vec::new();
        let mut declared_tags: HashSet<String> =
            BUILT_IN_TAGS.iter().map(|t| (*t).to_string()).collect();
        for td in &ctx.top_decls {
            if td.kind == "tag" {
                declared_tags.insert(td.name.clone());
            }
        }

        let mut param_schemas: Vec<String> = Vec::new();
        let mut params = vec![
            "files: ReadFiles".to_string(),
            "console: Console".to_string(),
        ];
        let mut used_param_names = vec!["files".to_string(), "console".to_string()];
        for (idx, (db_name, _)) in self.db_bindings.iter().enumerate() {
            let internal = format!("__kernel_db_{idx}");
            params.push(format!("{internal}: ReadDB({db_name})"));
            used_param_names.push(internal);
            let lower = db_name.to_ascii_lowercase();
            if is_valid_lower_ident(&lower) && !used_param_names.contains(&lower) {
                params.push(format!("{lower}: ReadDB({db_name})"));
                used_param_names.push(lower);
            }
        }

        let mut bind_id = 0usize;
        let mut prebound_names = HashSet::new();
        let mut var_tags_map = HashMap::new();

        for b in &ctx.upstream_vars {
            var_tags_map.insert(b.name.clone(), b.lty.tags.clone());
            if let Some(rendered) = render_binding_param(
                &b.name,
                &b.lty,
                &mut bind_id,
                &ctx.top_decls,
                &declared_tags,
                &mut custom_tags,
                &mut param_schemas,
            ) && !used_param_names.contains(&b.name)
            {
                used_param_names.push(b.name.clone());
                params.push(rendered);
                prebound_names.insert(b.name.clone());
            }
        }

        for (pname, pty) in params_extra {
            params.push(format!("{pname}: {pty}"));
        }

        let auto_locked = self.collect_auto_lock_schemas(&ctx.top_decls);
        for decl in &auto_locked {
            for t in &decl.custom_tags {
                if declared_tags.insert(t.clone()) {
                    custom_tags.push(t.clone());
                }
            }
        }

        let mut out = String::new();
        out.push_str("module KernelSession\n");
        for u in &ctx.uses {
            out.push_str(u.trim());
            out.push('\n');
        }
        out.push('\n');

        for t in &custom_tags {
            let _ = writeln!(out, "tag {t}");
        }
        if !custom_tags.is_empty() {
            out.push('\n');
        }
        for s in extra_schemas {
            out.push_str(s);
            out.push('\n');
        }
        for s in &param_schemas {
            out.push_str(s);
            out.push('\n');
        }
        for decl in &auto_locked {
            out.push_str(&decl.schema_src);
            out.push('\n');
        }
        for td in &ctx.top_decls {
            out.push_str(td.source.trim());
            out.push_str("\n\n");
        }

        let _ = writeln!(out, "fn {KERNEL_ENTRY_FN}({})", params.join(", "));
        // Replay only upstream variables that could not be parameterized cleanly (e.g. closures).
        if ctx
            .upstream_vars
            .iter()
            .any(|b| !prebound_names.contains(&b.name))
        {
            for rs in &ctx.replay_stmts {
                for line in rs.lines() {
                    out.push_str("  ");
                    out.push_str(line);
                    out.push('\n');
                }
            }
        }
        for st in stmts {
            for line in st.lines() {
                out.push_str("  ");
                out.push_str(line);
                out.push('\n');
            }
        }
        for line in tail_expr.lines() {
            out.push_str("  ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("end\n");
        (
            out,
            prebound_names
                .into_iter()
                .map(|n| (n, TagSet::empty()))
                .collect(),
        )
    }

    fn rewrite_cell_source(
        &self,
        raw_body: &str,
        extra_schemas: &mut Vec<String>,
        params_extra: &mut Vec<(String, String)>,
        prebound: &mut Vec<(Ident, Val)>,
        untyped_schemas: &mut Vec<InferredSchema>,
    ) -> Result<String, String> {
        let mut next_u = 1usize;
        let rewritten_untyped = self.rewrite_untyped_calls_confined(
            raw_body,
            extra_schemas,
            params_extra,
            prebound,
            untyped_schemas,
            &mut next_u,
        )?;
        let mut next_l = 1usize;
        let rewritten_locked =
            self.rewrite_locked_db_table_calls(&rewritten_untyped, extra_schemas, &mut next_l)?;
        Ok(self.rewrite_db_cap_refs(&rewritten_locked))
    }

    fn compile_and_eval_code_cell(
        &self,
        cell: &CellState,
        upstream_ids: &[String],
        dry_run: bool,
    ) -> Result<CellExecOk, String> {
        let (_, body_src) = split_use_lines(&cell.source);
        if is_comment_only(&body_src) {
            return Ok(CellExecOk {
                bindings: Vec::new(),
                primary_val: None,
                struct_layouts: HashMap::new(),
                stdout: Vec::new(),
                stderr: Vec::new(),
                replay_code: None,
                untyped_schemas: Vec::new(),
            });
        }

        let ctx = self.collect_upstream_context(cell, upstream_ids);
        let mut extra_schemas: Vec<String> = Vec::new();
        let mut params_extra: Vec<(String, String)> = Vec::new();
        let mut prebound: Vec<(Ident, Val)> = Vec::new();
        for b in &ctx.upstream_vars {
            prebound.push((b.name.clone(), b.val.clone()));
        }
        let mut untyped_schemas: Vec<InferredSchema> = Vec::new();

        let rewritten = self.rewrite_cell_source(
            &body_src,
            &mut extra_schemas,
            &mut params_extra,
            &mut prebound,
            &mut untyped_schemas,
        )?;

        let mut sm = SourceMap::new();
        let fid = sm.add_file(format!("<cell:{}>", cell.id), format!("{rewritten}\n"));
        let frag = parse_fragment(fid, &format!("{rewritten}\n"))
            .map_err(|d| render_diagnostic(&d, &sm))?;

        let mut stmt_snippets: Vec<String> = Vec::new();
        let mut last_expr_snippet: Option<String> = None;
        let stmt_items: Vec<&Stmt> = frag
            .items
            .iter()
            .filter_map(|it| match it {
                FragmentItem::Stmt(s) => Some(s),
                FragmentItem::Top(_) => None,
            })
            .collect();

        if stmt_items.is_empty() {
            // Only top-level declarations (schema/struct/enum/fn/tag/const): type-check & succeed.
            let (module_src, _) = self.build_module_for_cell(
                cell,
                upstream_ids,
                &extra_schemas,
                &params_extra,
                &[],
                "Unit",
            );
            let lowered = self.compile_module(&module_src)?;
            let run_cfg = self.make_run_config(dry_run);
            match eval_exec_entry_vm(
                &lowered.exec,
                KERNEL_ENTRY_FN,
                &prebound,
                &run_cfg,
                &self.cfg.vm_cfg,
            ) {
                EvalProgramResult::Ok { stdout, stderr, .. } => {
                    return Ok(CellExecOk {
                        bindings: Vec::new(),
                        primary_val: None,
                        struct_layouts: lowered.exec.struct_layouts,
                        stdout,
                        stderr,
                        replay_code: None,
                        untyped_schemas,
                    });
                }
                EvalProgramResult::Stopped { bug, .. } => {
                    return Err(format!("runtime stop ({:?}): {}", bug.kind, bug.message));
                }
                EvalProgramResult::Failed { message, .. } => {
                    return Err(format!("runtime error: {message}"));
                }
            }
        }

        for (idx, st) in stmt_items.iter().enumerate() {
            let sn = rewritten
                .get(st.span.start as usize..st.span.end as usize)
                .unwrap_or("")
                .trim()
                .to_string();
            let is_last = idx + 1 == stmt_items.len();
            if is_last && matches!(st.kind, StmtKind::Expr(_)) {
                last_expr_snippet = Some(sn);
            } else if !sn.is_empty() {
                stmt_snippets.push(sn);
            }
        }

        let has_bindings = !cell.defines_vars.is_empty();
        let tail_expr = match (has_bindings, last_expr_snippet.as_ref()) {
            (false, Some(expr)) => expr.clone(),
            (false, None) => "Unit".to_string(),
            (true, None) => {
                if cell.defines_vars.len() == 1 {
                    cell.defines_vars[0].clone()
                } else {
                    format!("({})", cell.defines_vars.join(", "))
                }
            }
            (true, Some(expr)) => {
                if cell.defines_vars.len() == 1 {
                    format!("({}, {expr})", cell.defines_vars[0])
                } else {
                    format!("(({}), {expr})", cell.defines_vars.join(", "))
                }
            }
        };

        let (module_src, _) = self.build_module_for_cell(
            cell,
            upstream_ids,
            &extra_schemas,
            &params_extra,
            &stmt_snippets,
            &tail_expr,
        );
        let lowered = self.compile_module(&module_src)?;
        let run_cfg = self.make_run_config(dry_run);
        let eval_res = eval_exec_entry_vm(
            &lowered.exec,
            KERNEL_ENTRY_FN,
            &prebound,
            &run_cfg,
            &self.cfg.vm_cfg,
        );

        match eval_res {
            EvalProgramResult::Ok {
                val,
                ret_lty,
                stdout,
                stderr,
            } => {
                let (bindings, primary_val) = unpack_cell_return(
                    &cell.defines_vars,
                    last_expr_snippet.is_some(),
                    *val,
                    *ret_lty,
                );
                Ok(CellExecOk {
                    bindings,
                    primary_val,
                    struct_layouts: lowered.exec.struct_layouts,
                    stdout,
                    stderr,
                    replay_code: (!stmt_snippets.is_empty()).then(|| stmt_snippets.join("\n")),
                    untyped_schemas,
                })
            }
            EvalProgramResult::Stopped { bug, .. } => {
                Err(format!("runtime stop ({:?}): {}", bug.kind, bug.message))
            }
            EvalProgramResult::Failed { message, .. } => Err(format!("runtime error: {message}")),
        }
    }

    fn execute_sql_cell(&self, cell: &CellState) -> Result<(VmTable, TableTy), String> {
        let sql = cell.source.trim();
        validate_readonly_sql(sql)?;

        let db_name = cell
            .db
            .as_deref()
            .or_else(|| self.db_bindings.first().map(|(n, _)| n.as_str()))
            .ok_or_else(|| {
                "no database bound for SQL cell (attach a SQLite DB first)".to_string()
            })?;
        let uri = self
            .db_bindings
            .iter()
            .find(|(n, _)| n == db_name)
            .map(|(_, u)| u.as_str())
            .ok_or_else(|| format!("database `{db_name}` is not bound"))?;

        let parsed = DbUri::parse(uri).map_err(|e| e.to_string())?;
        let (raw_col_names, raw_rows, col_types, has_null) = match parsed {
            DbUri::Postgres(pg_uri) => {
                let mut pg = PostgresDriver::connect(&pg_uri).map_err(|e| e.to_string())?;
                let (pg_cols, pg_rows) =
                    pg.query_readonly_dynamic(sql).map_err(|e| e.to_string())?;
                let ncols = pg_cols.len();
                let mut inf_tys = vec![InferredTy::Empty; ncols];
                let mut nulls = vec![false; ncols];
                for r in &pg_rows {
                    for (ci, opt_s) in r.iter().enumerate() {
                        match opt_s.as_deref().and_then(classify_text_cell) {
                            None => nulls[ci] = true,
                            Some(t) => inf_tys[ci] = inf_tys[ci].join(t),
                        }
                    }
                }
                let scalar_tys: Vec<Option<ScalarTy>> = inf_tys
                    .iter()
                    .map(|t| Some(t.to_scalar_ty(false)))
                    .collect();
                let vals: Vec<Vec<Val>> = pg_rows
                    .into_iter()
                    .map(|r| {
                        r.into_iter()
                            .enumerate()
                            .map(|(ci, opt_s)| match opt_s {
                                None => Val::OptNone,
                                Some(s) => match inf_tys[ci] {
                                    InferredTy::Int => s.trim().parse::<i64>().map_or_else(
                                        |_| Val::Text(s),
                                        |n| Val::Int(BigInt::from(n)),
                                    ),
                                    InferredTy::Float => s.trim().parse::<f64>().map_or_else(
                                        |_| Val::Text(s),
                                        |f| Val::Float(Float64::from_f64(f)),
                                    ),
                                    InferredTy::Bool => Val::Bool(
                                        s.eq_ignore_ascii_case("t")
                                            || s.eq_ignore_ascii_case("true"),
                                    ),
                                    _ => Val::Text(s),
                                },
                            })
                            .collect()
                    })
                    .collect();
                (pg_cols, vals, scalar_tys, nulls)
            }
            DbUri::Sqlite(sqlite_uri) => {
                let conn = if sqlite_uri.path == ":memory:" {
                    SqliteConn::open_in_memory().map_err(|e| e.message)?
                } else {
                    SqliteConn::open(&sqlite_uri.path, SqliteOpenMode::ReadOnly)
                        .map_err(|e| e.message)?
                };
                let _ = conn.busy_timeout(5_000);
                for (schema_alias, path) in &sqlite_uri.attachments {
                    let escaped = path.replace('\'', "''");
                    conn.execute_batch(&format!(
                        "ATTACH DATABASE '{escaped}' AS \"{}\";",
                        schema_alias.replace('"', "\"\"")
                    ))
                    .map_err(|e| e.message)?;
                }
                for (filter, schema_alias, path) in &self.sqlite_attachments {
                    if filter.is_none() || filter.as_deref() == Some(db_name) {
                        let escaped = path.replace('\'', "''");
                        conn.execute_batch(&format!(
                            "ATTACH DATABASE '{escaped}' AS \"{}\";",
                            schema_alias.replace('"', "\"\"")
                        ))
                        .map_err(|e| e.message)?;
                    }
                }

                conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
                    .map_err(|e| e.message)?;
                type SqlCellScan = (Vec<String>, Vec<Vec<Val>>, Vec<Option<ScalarTy>>, Vec<bool>);
                let res: Result<SqlCellScan, String> = (|| {
                    let mut stmt = conn.prepare(sql).map_err(|e| e.message)?;
                    let ncols = stmt.column_count();
                    let mut raw_col_names = Vec::with_capacity(ncols);
                    for ci in 0..ncols {
                        raw_col_names
                            .push(stmt.column_name(ci).unwrap_or_else(|| format!("col_{ci}")));
                    }

                    let mut raw_rows: Vec<Vec<Val>> = Vec::new();
                    let mut col_types: Vec<Option<ScalarTy>> = vec![None; ncols];
                    let mut has_null: Vec<bool> = vec![false; ncols];

                    while stmt.step().map_err(|e| e.message)? == StepResult::Row {
                        let mut row = Vec::with_capacity(ncols);
                        for ci in 0..ncols {
                            let v = match stmt.column_type(ci) {
                                SqliteValueType::Null => {
                                    has_null[ci] = true;
                                    Val::OptNone
                                }
                                SqliteValueType::Integer => {
                                    if col_types[ci].is_none() {
                                        col_types[ci] = Some(ScalarTy::Int);
                                    }
                                    Val::Int(BigInt::from(stmt.column_int64(ci)))
                                }
                                SqliteValueType::Float => {
                                    col_types[ci] = Some(ScalarTy::Float);
                                    Val::Float(Float64::from_f64(stmt.column_double(ci)))
                                }
                                SqliteValueType::Text => {
                                    col_types[ci] = Some(ScalarTy::Text);
                                    let s = stmt.column_text(ci).map_err(|e| e.message)?;
                                    Val::Text(s)
                                }
                                SqliteValueType::Blob => {
                                    if col_types[ci].is_none() {
                                        col_types[ci] = Some(ScalarTy::Bytes);
                                    }
                                    Val::Bytes(stmt.column_blob(ci))
                                }
                            };
                            row.push(v);
                        }
                        raw_rows.push(row);
                    }
                    Ok((raw_col_names, raw_rows, col_types, has_null))
                })();
                let _ = conn.execute_batch("ROLLBACK;");
                res?
            }
        };
        let ncols = raw_col_names.len();

        // Collect known tags from locked tables for this DB to prevent tag laundering in SQL cells.
        let mut col_tag_map: HashMap<String, TagSet> = HashMap::new();
        let mut db_sensitive_tags = TagSet::empty();
        if let Some(lock_db) = self.schema_lock.as_ref().and_then(|l| l.find_db(db_name)) {
            for tbl in &lock_db.tables {
                for lc in &tbl.cols {
                    if !lc.tags.is_empty() {
                        db_sensitive_tags = db_sensitive_tags.union(&lc.tags);
                        let e = col_tag_map
                            .entry(lc.name.clone())
                            .or_insert_with(TagSet::empty);
                        *e = e.union(&lc.tags);
                    }
                }
            }
        }

        let mut cols = Vec::with_capacity(ncols);
        for (ci, name) in raw_col_names.iter().enumerate() {
            let base = col_types[ci].clone().unwrap_or(ScalarTy::Text);
            let ty = if has_null[ci] {
                ScalarTy::Option(Box::new(base))
            } else {
                base
            };
            let tags = col_tag_map.get(name).cloned().unwrap_or_else(TagSet::empty);
            cols.push(ColSpec {
                name: name.clone(),
                ty,
                tags,
                bucketed: false,
                agg_kind: AggKind::Raw,
            });
        }

        let wrapped_rows = raw_rows
            .into_iter()
            .map(|r| {
                let cells = r
                    .into_iter()
                    .enumerate()
                    .map(|(ci, v)| {
                        if has_null[ci] && !matches!(v, Val::OptNone) {
                            Val::OptSome(Box::new(v))
                        } else {
                            v
                        }
                    })
                    .collect();
                TableRow {
                    cells,
                    group_meta: None,
                }
            })
            .collect();

        // If any column with sensitive tags might appear aliased/derived (e.g. wildcard or expression),
        // also check SQL text conservatively against sensitive locked column names when tags aren't matched by name.
        let mut row_tags = TagSet::empty();
        let sql_lower = sql.to_ascii_lowercase();
        for (col_name, tags) in &col_tag_map {
            if sql_lower.contains(&col_name.to_ascii_lowercase())
                && !raw_col_names.iter().any(|c| c == col_name)
            {
                row_tags = row_tags.union(tags);
            }
        }
        let _ = db_sensitive_tags;

        let tv = TableVal {
            cols: cols.clone(),
            rows: wrapped_rows,
        };
        let tt = TableTy {
            cols,
            row_tags,
            order_tags: TagSet::empty(),
            grouped_by: None,
            summarized: false,
            distinct_by: None,
        };
        Ok((VmTable::from_table_val(&tv, 2048), tt))
    }

    fn compile_module(&self, src: &str) -> Result<crate::lower::LoweredProgram, String> {
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<kernel>".to_string(), src.to_string());
        let parsed = parse_module(fid, src).map_err(|d| render_diagnostic(&d, &sm))?;
        let resolved = resolve_module_in_dir(
            fid,
            parsed,
            Some(&self.canon_work_dir),
            self.cfg.policy.clone(),
            &mut sm,
        )
        .map_err(|ds| {
            ds.iter()
                .map(|d| render_diagnostic(d, &sm))
                .collect::<String>()
        })?;
        let checked =
            check_resolved_with_lock(&resolved, &sm, self.schema_lock.as_ref()).map_err(|ds| {
                ds.iter()
                    .map(|d| render_diagnostic(d, &sm))
                    .collect::<String>()
            })?;
        lower_program(checked).map_err(|d| render_diagnostic(&d, &sm))
    }

    fn make_run_config(&self, dry_run: bool) -> RunConfig {
        let mut db_map = HashMap::new();
        for (n, uri) in &self.db_bindings {
            db_map.insert(n.clone(), uri.clone());
        }
        RunConfig {
            args: Vec::new(),
            allow_export: TagSet::empty(),
            work_dir: Some(self.canon_work_dir.clone()),
            live_io: true,
            db_bindings: db_map,
            sqlite_attachments: self.sqlite_attachments.clone(),
            schema_lock: self.schema_lock.clone(),
            dry_run,
            ..RunConfig::default()
        }
    }

    fn collect_auto_lock_schemas(&self, top_decls: &[TopDeclRecord]) -> Vec<LockedSchemaSpec> {
        let Some(lock) = self.schema_lock.as_ref() else {
            return Vec::new();
        };
        let mut used_names: HashSet<String> = HashSet::new();
        for d in top_decls {
            if matches!(d.kind, "schema" | "struct" | "enum") {
                used_names.insert(d.name.clone());
            }
        }
        for (db_name, _) in &self.db_bindings {
            used_names.insert(db_name.clone());
        }
        for std_mod in STDLIB_MODULES {
            used_names.insert((*std_mod).to_string());
        }
        for reserved in [
            "Int",
            "Decimal",
            "Float",
            "Bool",
            "Text",
            "Bytes",
            "Date",
            "Timestamp",
            "Duration",
            "Unit",
            "Option",
            "Result",
            "List",
            "Map",
            "Table",
            "Json",
            "DynamicTable",
            "Chart",
            "Report",
            "Profile",
            "LinearModel",
            "StatTest",
            "Args",
            "Clock",
            "ReadFiles",
            "WriteFiles",
            "ReadDB",
            "RawReadDB",
            "WriteTable",
            "HttpsAllow",
            "LocalHttpAllow",
            "S3Allow",
            "LocalSocketAllow",
            "Declassify",
        ] {
            used_names.insert(reserved.to_string());
        }

        let mut ordered_dbs = Vec::new();
        let mut seen_dbs = HashSet::new();
        for (db_name, _) in &self.db_bindings {
            if let Some(db) = lock.find_db(db_name)
                && seen_dbs.insert(db.name.clone())
            {
                ordered_dbs.push(db);
            }
        }
        for db in &lock.dbs {
            if seen_dbs.insert(db.name.clone()) {
                ordered_dbs.push(db);
            }
        }

        let mut out = Vec::new();
        for db in ordered_dbs {
            for tbl in &db.tables {
                if incompatible_locked_table_reason(tbl).is_some() {
                    continue;
                }
                let base = locked_table_to_schema_name(&tbl.name);
                let chosen = if used_names.insert(base.clone()) {
                    base
                } else {
                    let qualified = format!("{}{}", locked_table_to_schema_name(&db.name), base);
                    if used_names.insert(qualified.clone()) {
                        qualified
                    } else {
                        continue;
                    }
                };
                let (schema_src, custom_tags) = render_locked_table_schema(&chosen, tbl);
                out.push(LockedSchemaSpec {
                    schema_src,
                    custom_tags,
                });
            }
        }
        out
    }

    fn rewrite_untyped_calls_confined(
        &self,
        src: &str,
        extra_schemas: &mut Vec<String>,
        params_extra: &mut Vec<(String, String)>,
        prebound: &mut Vec<(Ident, Val)>,
        untyped_schemas: &mut Vec<InferredSchema>,
        next_id: &mut usize,
    ) -> Result<String, String> {
        if !src.contains("untyped") {
            return Ok(src.to_string());
        }
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<kernel>".to_string(), format!("{src}\n"));
        let frag =
            parse_fragment(fid, &format!("{src}\n")).map_err(|d| render_diagnostic(&d, &sm))?;

        let mut calls: Vec<UntypedCallSite> = Vec::new();
        for item in &frag.items {
            if let FragmentItem::Stmt(st) = item {
                collect_untyped_calls_stmt(st, &mut calls)?;
            }
        }
        if calls.is_empty() {
            return Ok(src.to_string());
        }

        let mut replacements: Vec<(usize, usize, String)> = Vec::with_capacity(calls.len());
        for call in calls {
            let resolved_path = self
                .confine_work_dir_path(&call.path)
                .map_err(|e| match e {
                    KernelErr::BadRequest(m)
                    | KernelErr::Forbidden(m)
                    | KernelErr::NotFound(m)
                    | KernelErr::Internal(m) => m,
                })?;
            let id = *next_id;
            *next_id += 1;
            let schema_name = format!("KernelUntyped_{id}");
            let param_name = format!("__kernel_u_{id}");

            let (inferred, table) = match call.method.as_str() {
                "read_csv" => read_csv_file_untyped(&resolved_path, &schema_name, None)?,
                "read_jsonl" => read_jsonl_file_untyped(&resolved_path, &schema_name)?,
                "read_parquet" => read_parquet_file_untyped(&resolved_path, &schema_name)?,
                "read_xlsx" => {
                    read_xlsx_file_untyped(&resolved_path, call.sheet.as_deref(), &schema_name)?
                }
                other => {
                    return Err(format!(
                        "unknown `untyped` method `{other}` (expected `read_csv`, `read_jsonl`, `read_parquet`, or `read_xlsx`)"
                    ));
                }
            };

            let schema_src = render_untyped_public_schema(&schema_name, &inferred);
            extra_schemas.push(schema_src);
            params_extra.push((param_name.clone(), format!("Table({schema_name})")));
            let vm = Arc::new(VmTable::from_table_val(&table, 2048));
            prebound.push((param_name.clone(), Val::Columnar(vm)));
            untyped_schemas.push(inferred);
            replacements.push((call.start, call.end, param_name));
        }
        Ok(apply_span_replacements(src, &replacements))
    }

    pub(crate) fn rewrite_locked_db_table_calls(
        &self,
        src: &str,
        extra_schemas: &mut Vec<String>,
        next_id: &mut usize,
    ) -> Result<String, String> {
        let Some(lock) = self.schema_lock.as_ref() else {
            return Ok(src.to_string());
        };
        if !src.contains(".table(") {
            return Ok(src.to_string());
        }
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<kernel>".to_string(), format!("{src}\n"));
        let frag =
            parse_fragment(fid, &format!("{src}\n")).map_err(|d| render_diagnostic(&d, &sm))?;

        let mut replacements: Vec<(usize, usize, String)> = Vec::new();
        for item in &frag.items {
            if let FragmentItem::Stmt(st) = item {
                walk_stmt_exprs(st, &mut |expr| {
                    let ExprKind::Call { callee, args } = &expr.kind else {
                        return Ok(false);
                    };
                    let ExprKind::Field { receiver, member } = &callee.kind else {
                        return Ok(false);
                    };
                    if member.name != "table" {
                        return Ok(false);
                    }
                    let Some(db_name) = self.resolve_db_receiver_name(receiver) else {
                        return Ok(false);
                    };
                    let [
                        CallArg::Positional(Expr {
                            kind:
                                ExprKind::Text {
                                    value: table_lit, ..
                                },
                            ..
                        }),
                    ] = args.as_slice()
                    else {
                        return Ok(false);
                    };

                    let locked_db = lock.find_db(&db_name).ok_or_else(|| {
                        format!("database `{db_name}` was not found in schema.lock")
                    })?;
                    let locked_tbl = locked_db.resolve_table(table_lit).map_err(|_| {
                        format!("table `{table_lit}` not found in schema.lock for db `{db_name}`")
                    })?;
                    if let Some(reason) = incompatible_locked_table_reason(locked_tbl) {
                        return Err(format!(
                            "cannot auto-synthesize schema for `{db_name}.{}`: {reason}",
                            locked_tbl.name
                        ));
                    }

                    let id = *next_id;
                    *next_id += 1;
                    let schema_name = format!("KernelLock_{id}");
                    let (schema_src, _) = render_locked_table_schema(&schema_name, locked_tbl);
                    let recv_src = src
                        .get(receiver.span.start as usize..receiver.span.end as usize)
                        .unwrap_or(&db_name);
                    let escaped = escape_dana_str(&locked_tbl.name);
                    replacements.push((
                        expr.span.start as usize,
                        expr.span.end as usize,
                        format!("{recv_src}.table({schema_name}, from: \"{escaped}\")"),
                    ));
                    extra_schemas.push(schema_src);
                    Ok(true)
                })?;
            }
        }
        if replacements.is_empty() {
            Ok(src.to_string())
        } else {
            Ok(apply_span_replacements(src, &replacements))
        }
    }

    fn resolve_db_receiver_name(&self, receiver: &Expr) -> Option<String> {
        match &receiver.kind {
            ExprKind::CapName(cap) => self
                .db_bindings
                .iter()
                .find(|(db_name, _)| db_name == cap)
                .map(|(db_name, _)| db_name.clone()),
            ExprKind::Ident(ident) => self
                .db_bindings
                .iter()
                .find(|(db_name, _)| db_name.to_ascii_lowercase() == *ident)
                .map(|(db_name, _)| db_name.clone()),
            _ => None,
        }
    }

    fn rewrite_db_cap_refs(&self, src: &str) -> String {
        if self.db_bindings.is_empty() {
            return src.to_string();
        }
        let Ok(lexed) = lex(FileId(0), src) else {
            return src.to_string();
        };
        let toks = &lexed.tokens;
        let mut replacements: Vec<(usize, usize, String)> = Vec::new();
        for idx in 0..toks.len() {
            let TokenKind::CapName(ref name) = toks[idx].kind else {
                continue;
            };
            let Some(db_idx) = self.db_bindings.iter().position(|(n, _)| n == name) else {
                continue;
            };
            if self.cells.values().any(|c| c.defines_decls.contains(name)) {
                continue;
            }
            let next_is_dot = matches!(toks.get(idx + 1).map(|t| &t.kind), Some(TokenKind::Dot));
            let prev_is_type_ctx =
                idx >= 2 && matches!(toks[idx - 1].kind, TokenKind::LParen | TokenKind::Colon);
            if next_is_dot || !prev_is_type_ctx {
                replacements.push((
                    toks[idx].span.start as usize,
                    toks[idx].span.end as usize,
                    format!("__kernel_db_{db_idx}"),
                ));
            }
        }
        if replacements.is_empty() {
            src.to_string()
        } else {
            apply_span_replacements(src, &replacements)
        }
    }

    /// Paginate/sort/filter a cached cell's table output without re-executing anything.
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] if the cell has no output, or [`KernelErr::Forbidden`] on redacted sort/filter.
    pub fn cell_rows(&self, cell_id: &str, query: &RowsQuery) -> Result<RowsPage, KernelErr> {
        let cell = self
            .cells
            .get(cell_id)
            .ok_or_else(|| KernelErr::NotFound(format!("cell `{cell_id}` not found")))?;
        let Some((lty, val)) = &cell.primary_val else {
            return Err(KernelErr::BadRequest(format!(
                "cell `{cell_id}` has no cached output value"
            )));
        };
        query_table_rows(val, lty, &self.reveal_tags(), query).map_err(KernelErr::from)
    }

    /// Return redacted dataset profile JSON for a cell's cached table or profile output.
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] or [`KernelErr::BadRequest`] if the cell has no table/profile output.
    pub fn cell_profile(&self, cell_id: &str) -> Result<JsonValue, KernelErr> {
        let cell = self
            .cells
            .get(cell_id)
            .ok_or_else(|| KernelErr::NotFound(format!("cell `{cell_id}` not found")))?;
        let Some((lty, val)) = &cell.primary_val else {
            return Err(KernelErr::BadRequest(format!(
                "cell `{cell_id}` has no cached output value"
            )));
        };
        compute_profile_json(val, lty, &self.reveal_tags()).ok_or_else(|| {
            KernelErr::BadRequest(format!("cell `{cell_id}` output is not a table or profile"))
        })
    }

    /// Render a cell's cached `Chart` as standalone SVG (`403` if sensitive tags are redacted).
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`], [`KernelErr::BadRequest`], or [`KernelErr::Forbidden`].
    pub fn cell_chart_svg(&self, cell_id: &str) -> Result<String, KernelErr> {
        let cell = self
            .cells
            .get(cell_id)
            .ok_or_else(|| KernelErr::NotFound(format!("cell `{cell_id}` not found")))?;
        let Some((lty, val)) = &cell.primary_val else {
            return Err(KernelErr::NotFound(format!(
                "cell `{cell_id}` has no output"
            )));
        };
        let Val::Chart(chart) = val else {
            return Err(KernelErr::BadRequest(format!(
                "cell `{cell_id}` output is not a Chart"
            )));
        };
        if let Err(marker) = check_chart_export_allowed(lty, &self.reveal_tags()) {
            return Err(KernelErr::Forbidden(format!(
                "chart output contains sensitive data {marker}"
            )));
        }
        Ok(render_chart_svg(chart))
    }

    /// Generate query plan & SQL pushdown explanation for a cell without executing side effects.
    ///
    /// # Errors
    /// Returns [`KernelErr::NotFound`] or [`KernelErr::BadRequest`] on compile/plan failures.
    pub fn explain_cell(
        &self,
        cell_id: &str,
        dialect_override: Option<SqlDialect>,
    ) -> Result<String, KernelErr> {
        let cell = self
            .cells
            .get(cell_id)
            .cloned()
            .ok_or_else(|| KernelErr::NotFound(format!("cell `{cell_id}` not found")))?;
        if cell.kind != CellKind::Code {
            return Err(KernelErr::BadRequest(
                "explain is supported for Dana code cells only".to_string(),
            ));
        }

        let order = topo_sort_cells(&self.cells)?;
        let pos = order
            .iter()
            .position(|id| id == cell_id)
            .unwrap_or(order.len());
        let upstream_ids = &order[..pos];
        let ctx = self.collect_upstream_context(&cell, upstream_ids);
        let (_, body_src) = split_use_lines(&cell.source);

        let mut extra_schemas = Vec::new();
        let mut params_extra = Vec::new();
        let mut prebound = Vec::new();
        for b in &ctx.upstream_vars {
            prebound.push((b.name.clone(), b.val.clone()));
        }
        let mut untyped_schemas = Vec::new();
        let rewritten = self
            .rewrite_cell_source(
                &body_src,
                &mut extra_schemas,
                &mut params_extra,
                &mut prebound,
                &mut untyped_schemas,
            )
            .map_err(KernelErr::BadRequest)?;

        let mut sm = SourceMap::new();
        let fid = sm.add_file(format!("<explain:{cell_id}>"), format!("{rewritten}\n"));
        let frag = parse_fragment(fid, &format!("{rewritten}\n"))
            .map_err(|d| KernelErr::BadRequest(render_diagnostic(&d, &sm)))?;
        let mut stmts = Vec::new();
        let mut tail = "Unit".to_string();
        let stmt_items: Vec<&Stmt> = frag
            .items
            .iter()
            .filter_map(|it| match it {
                FragmentItem::Stmt(s) => Some(s),
                FragmentItem::Top(_) => None,
            })
            .collect();
        for (i, st) in stmt_items.iter().enumerate() {
            let sn = rewritten
                .get(st.span.start as usize..st.span.end as usize)
                .unwrap_or("")
                .trim()
                .to_string();
            if i + 1 == stmt_items.len() && matches!(st.kind, StmtKind::Expr(_)) {
                tail = sn;
            } else {
                stmts.push(sn);
            }
        }
        if !cell.defines_vars.is_empty() && tail == "Unit" {
            tail = if cell.defines_vars.len() == 1 {
                cell.defines_vars[0].clone()
            } else {
                format!("({})", cell.defines_vars.join(", "))
            };
        }

        let (module_src, _) = self.build_module_for_cell(
            &cell,
            upstream_ids,
            &extra_schemas,
            &params_extra,
            &stmts,
            &tail,
        );
        let lowered = self
            .compile_module(&module_src)
            .map_err(KernelErr::BadRequest)?;
        let Some(entry_fn) = lowered.exec.find_fun(KERNEL_ENTRY_FN) else {
            return Err(KernelErr::BadRequest("missing entry function".to_string()));
        };

        let mut local_plans: HashMap<String, ExecPlan> = HashMap::new();
        let mut var_tags: HashMap<Ident, TagSet> = HashMap::new();
        let mut table_vars: HashMap<Ident, TableTy> = HashMap::new();
        for (pname, plty) in &entry_fn.params {
            bind_lty_in_scope(pname, plty, &mut var_tags, &mut table_vars);
        }
        let body_tail = collect_let_plans_and_scope(
            &entry_fn.body,
            &mut local_plans,
            &mut var_tags,
            &mut table_vars,
        );
        let mut raw_plans: Vec<&ExecPlan> = Vec::new();
        collect_plans_in_expr(body_tail, &mut raw_plans);
        if raw_plans.is_empty()
            && let ExecExpr::Var(v) = body_tail
            && let Some(p) = local_plans.get(v)
        {
            let db_names = exec_plan_db_names(p, &lowered.exec);
            let db_name = db_names.first().map_or("", String::as_str);
            let dialect = dialect_override.unwrap_or_else(|| self.infer_dialect(db_name));
            return Ok(explain_exec_plan_with_pushdown_scoped(
                p,
                &lowered.exec,
                db_name,
                dialect,
                self.schema_lock.as_ref(),
                &var_tags,
                &table_vars,
            ));
        }

        let mut sections = Vec::new();
        for plan in raw_plans {
            let bound = bind_exec_plan_sources(plan, &local_plans);
            let db_names = exec_plan_db_names(&bound, &lowered.exec);
            let db_name = db_names.first().map_or("", String::as_str);
            let dialect = dialect_override.unwrap_or_else(|| self.infer_dialect(db_name));
            sections.push(explain_exec_plan_with_pushdown_scoped(
                &bound,
                &lowered.exec,
                db_name,
                dialect,
                self.schema_lock.as_ref(),
                &var_tags,
                &table_vars,
            ));
        }
        if sections.is_empty() {
            return Err(KernelErr::BadRequest(format!(
                "cell `{cell_id}` contains no query plan"
            )));
        }
        Ok(sections.join("\n"))
    }

    fn infer_dialect(&self, db_name: &str) -> SqlDialect {
        if !db_name.is_empty()
            && let Some((_, uri)) = self.db_bindings.iter().find(|(n, _)| n == db_name)
        {
            if uri.to_ascii_lowercase().starts_with("postgres") {
                return SqlDialect::Postgres;
            }
            return SqlDialect::Sqlite;
        }
        if let Some(db) = self
            .schema_lock
            .as_ref()
            .and_then(|l| l.find_db(db_name).or_else(|| l.dbs.first()))
        {
            return db.dialect;
        }
        SqlDialect::Sqlite
    }

    /// Infer schema for a confined file path (`csv`, `tsv`, `jsonl`, `parquet`, `xlsx`, `.gz`/`.zst`).
    ///
    /// # Errors
    /// Returns [`KernelErr`] on path traversal, I/O error, or schema inference failure.
    pub fn infer_schema(
        &self,
        raw_path: &str,
        schema_name: Option<&str>,
        format_override: Option<&str>,
        sheet: Option<&str>,
        sample_rows: usize,
    ) -> Result<SourceTableMeta, KernelErr> {
        let confined = self.confine_work_dir_path(raw_path)?;
        let default_name = default_schema_name_from_path(&confined);
        let chosen_name = schema_name
            .filter(|s| !s.trim().is_empty())
            .map_or(default_name, str::to_string);
        let inferred = infer_file_by_ext(
            &confined,
            &chosen_name,
            format_override,
            sheet,
            sample_rows.max(1),
        )
        .map_err(KernelErr::BadRequest)?;
        Ok(source_table_from_inferred(
            &chosen_name,
            raw_path,
            &inferred,
            sheet,
        ))
    }

    /// Attach a `file`, `db` (`sqlite`/`postgres`), or `modb` (`/describe`) source.
    ///
    /// # Errors
    /// Returns [`KernelErr`] on confinement/network/DB/inference errors.
    pub fn attach_source(
        &mut self,
        id: &str,
        kind: &str,
        target: &str,
        format_override: Option<&str>,
        sheet: Option<&str>,
        sqlite_attachments: &[String],
    ) -> Result<AttachedSource, KernelErr> {
        if id.trim().is_empty() {
            return Err(KernelErr::BadRequest(
                "source `id` cannot be empty".to_string(),
            ));
        }
        match kind.trim().to_ascii_lowercase().as_str() {
            "file" => {
                let meta = self.infer_schema(
                    target,
                    Some(&locked_table_to_schema_name(id)),
                    format_override,
                    sheet,
                    2000,
                )?;
                let src = AttachedSource {
                    id: id.to_string(),
                    kind: "file".to_string(),
                    label: target.to_string(),
                    uri_or_path: target.to_string(),
                    tables: vec![meta],
                };
                self.sources.insert(id.to_string(), src.clone());
                Ok(src)
            }
            "db" | "sqlite" | "postgres" => {
                let db_name = locked_table_to_schema_name(id);
                let parsed =
                    DbUri::parse(target).map_err(|e| KernelErr::BadRequest(e.to_string()))?;
                let effective_uri = if let DbUri::Sqlite(ref su) = parsed
                    && su.path != ":memory:"
                {
                    let confined = self.confine_work_dir_path(&su.path)?;
                    if su.read_only {
                        format!("sqlite://{}?mode=ro", confined.display())
                    } else {
                        format!("sqlite://{}", confined.display())
                    }
                } else {
                    target.to_string()
                };
                let mut conn = open_connection(&effective_uri)
                    .map_err(|e| KernelErr::BadRequest(e.to_string()))?;
                let mut attach_specs = Vec::new();
                for raw_att in sqlite_attachments {
                    let mut spec = parse_attach_spec(raw_att)
                        .map_err(|e| KernelErr::BadRequest(e.to_string()))?;
                    let confined_att = self.confine_work_dir_path(&spec.2)?;
                    spec.2 = confined_att.display().to_string();
                    if conn.dialect() == SqlDialect::Sqlite {
                        conn.attach_database(&spec.1, &spec.2)
                            .map_err(|e| KernelErr::BadRequest(e.to_string()))?;
                    }
                    attach_specs.push(spec);
                }
                let locked_db = conn
                    .introspect_schema(&db_name)
                    .map_err(|e| KernelErr::BadRequest(e.to_string()))?;
                let existing = self.schema_lock.clone().unwrap_or(SchemaLock {
                    version: SCHEMA_LOCK_VERSION,
                    dbs: Vec::new(),
                });
                let (merged, _) = merge_schema_lock(&existing, &locked_db);
                self.schema_lock = Some(merged);
                if let Some(pos) = self.db_bindings.iter().position(|(n, _)| n == &db_name) {
                    self.db_bindings[pos].1 = effective_uri.clone();
                } else {
                    self.db_bindings
                        .push((db_name.clone(), effective_uri.clone()));
                }
                self.sqlite_attachments.extend(attach_specs);

                let tables = locked_db
                    .tables
                    .iter()
                    .map(|t| source_table_from_locked(&db_name, t))
                    .collect();
                let src = AttachedSource {
                    id: id.to_string(),
                    kind: conn.dialect().as_str().to_string(),
                    label: db_name,
                    uri_or_path: effective_uri,
                    tables,
                };
                self.sources.insert(id.to_string(), src.clone());
                Ok(src)
            }
            "modb" => {
                let raw_target = target.trim().trim_end_matches('/');
                let authority_str = raw_target.strip_prefix("http://").unwrap_or(raw_target);
                let auth = parse_loopback_authority(authority_str)
                    .map_err(|e| KernelErr::Forbidden(e.message))?;
                if let Some(pol) = self.policy()
                    && !policy_allows_local_http(
                        pol,
                        &LocalHttpTarget::Pinned(auth.canonical_authority()),
                        &TagSet::empty(),
                    )
                {
                    return Err(KernelErr::Forbidden(format!(
                        "dana.policy forbids modb source `{}`",
                        auth.canonical_authority()
                    )));
                }
                let cfg = HttpsClientConfig {
                    timeout_secs: 10,
                    ..HttpsClientConfig::default()
                };
                let resp = local_http_get_json("/describe", &auth, &[], &cfg)
                    .map_err(|e| KernelErr::BadRequest(e.message))?;
                let tables = parse_modb_describe(resp.value());
                let base_url = format!("http://{}", auth.host_header());
                let src = AttachedSource {
                    id: id.to_string(),
                    kind: "modb".to_string(),
                    label: base_url.clone(),
                    uri_or_path: base_url,
                    tables,
                };
                self.sources.insert(id.to_string(), src.clone());
                Ok(src)
            }
            other => Err(KernelErr::BadRequest(format!(
                "unsupported source kind `{other}` (expected `file`, `db`, or `modb`)"
            ))),
        }
    }

    /// Serialize full kernel state (cells, DAG edges, sources, schema_lock summary) to JSON.
    #[must_use]
    pub fn state_to_json(&self) -> JsonValue {
        let mut ordered_cells: Vec<&CellState> = self.cells.values().collect();
        ordered_cells.sort_by_key(|c| (c.order, c.id.clone()));
        let mut producer_map: HashMap<&str, &str> = HashMap::new();
        for c in &ordered_cells {
            for v in c.defines_vars.iter().chain(c.defines_decls.iter()) {
                producer_map.insert(v.as_str(), c.id.as_str());
            }
        }

        let reveal = self.reveal_tags();
        let cells_json: Vec<JsonValue> = ordered_cells
            .iter()
            .map(|c| {
                let mut deps: Vec<String> = c
                    .reads
                    .iter()
                    .filter_map(|sym| producer_map.get(sym.as_str()).copied())
                    .filter(|pid| *pid != c.id)
                    .map(str::to_string)
                    .collect();
                deps.sort();
                deps.dedup();
                self.cell_summary_json(c, &deps, &reveal)
            })
            .collect();

        let mut sources_vec: Vec<&AttachedSource> = self.sources.values().collect();
        sources_vec.sort_by(|a, b| a.id.cmp(&b.id));
        let sources_json = sources_vec.into_iter().map(source_to_json).collect();

        let topo = topo_sort_cells(&self.cells).unwrap_or_default();

        json_obj(vec![
            (
                "work_dir",
                json_str(self.canon_work_dir.display().to_string()),
            ),
            (
                "topo_order",
                json_arr(topo.into_iter().map(JsonValue::Str).collect()),
            ),
            ("cells", json_arr(cells_json)),
            ("sources", json_arr(sources_json)),
            (
                "db_bindings",
                json_arr(self.db_bindings.iter().map(|(n, _)| json_str(n)).collect()),
            ),
            (
                "forbid_repl_sensitive",
                json_bool(self.policy().is_some_and(|p| p.forbid_repl_sensitive)),
            ),
        ])
    }

    #[must_use]
    pub fn cell_summary_json(&self, c: &CellState, deps: &[String], reveal: &TagSet) -> JsonValue {
        let output = c
            .primary_val
            .as_ref()
            .map_or(JsonValue::Null, |(lty, val)| {
                cell_value_to_json(&c.id, val, lty, reveal, &c.struct_layouts)
            });
        json_obj(vec![
            ("id", json_str(&c.id)),
            ("kind", json_str(c.kind.as_str())),
            ("source", json_str(&c.source)),
            ("order", json_usize(c.order)),
            ("db", c.db.as_ref().map_or(JsonValue::Null, json_str)),
            ("status", json_str(c.status.as_str())),
            ("exec_count", json_u64(c.exec_count)),
            ("elapsed_ms", json_u64(c.last_elapsed_ms)),
            (
                "defines",
                json_arr(
                    c.defines_vars
                        .iter()
                        .chain(c.defines_decls.iter())
                        .map(json_str)
                        .collect(),
                ),
            ),
            ("reads", json_arr(c.reads.iter().map(json_str).collect())),
            ("depends_on", json_arr(deps.iter().map(json_str).collect())),
            ("stdout", json_arr(c.stdout.iter().map(json_str).collect())),
            ("stderr", json_arr(c.stderr.iter().map(json_str).collect())),
            ("error", c.error.as_ref().map_or(JsonValue::Null, json_str)),
            ("output", output),
        ])
    }
}

struct CellCompileContext {
    uses: Vec<String>,
    top_decls: Vec<TopDeclRecord>,
    upstream_vars: Vec<CachedBinding>,
    replay_stmts: Vec<String>,
}

struct CellExecOk {
    bindings: Vec<CachedBinding>,
    primary_val: Option<(LTy, Val)>,
    struct_layouts: HashMap<Ident, StructLayout>,
    stdout: Vec<String>,
    stderr: Vec<String>,
    replay_code: Option<String>,
    untyped_schemas: Vec<InferredSchema>,
}

struct LockedSchemaSpec {
    schema_src: String,
    custom_tags: Vec<String>,
}

#[must_use]
pub fn source_to_json(s: &AttachedSource) -> JsonValue {
    json_obj(vec![
        ("id", json_str(&s.id)),
        ("kind", json_str(&s.kind)),
        ("label", json_str(&s.label)),
        ("uri_or_path", json_str(&s.uri_or_path)),
        (
            "tables",
            json_arr(s.tables.iter().map(source_table_to_json).collect()),
        ),
    ])
}

#[must_use]
pub fn source_table_to_json(t: &SourceTableMeta) -> JsonValue {
    json_obj(vec![
        ("name", json_str(&t.name)),
        ("schema_name", json_str(&t.schema_name)),
        ("schema_src", json_str(&t.schema_src)),
        ("read_snippet", json_str(&t.read_snippet)),
        (
            "columns",
            json_arr(
                t.cols
                    .iter()
                    .map(|c| {
                        json_obj(vec![
                            ("name", json_str(&c.name)),
                            ("ty", json_str(&c.ty)),
                            ("nullable", json_bool(c.nullable)),
                            ("pii_hint", json_bool(c.pii_hint)),
                            ("tags", json_arr(c.tags.iter().map(json_str).collect())),
                        ])
                    })
                    .collect(),
            ),
        ),
    ])
}

fn elapsed_ms(d: Duration) -> u64 {
    u64::try_from(d.as_millis()).unwrap_or(u64::MAX)
}

fn validate_no_duplicates(cells: &HashMap<String, CellState>) -> Result<(), KernelErr> {
    let mut var_owner: HashMap<&str, &str> = HashMap::new();
    let mut decl_owner: HashMap<&str, &str> = HashMap::new();
    let mut ordered: Vec<&CellState> = cells.values().collect();
    ordered.sort_by_key(|c| (c.order, c.id.clone()));

    for c in ordered {
        for v in &c.defines_vars {
            if let Some(prev) = var_owner.insert(v.as_str(), c.id.as_str())
                && prev != c.id
            {
                return Err(KernelErr::BadRequest(format!(
                    "duplicate variable definition `{v}` in cells `{prev}` and `{}`",
                    c.id
                )));
            }
        }
        for d in &c.defines_decls {
            if let Some(prev) = decl_owner.insert(d.as_str(), c.id.as_str())
                && prev != c.id
            {
                return Err(KernelErr::BadRequest(format!(
                    "duplicate declaration `{d}` in cells `{prev}` and `{}`",
                    c.id
                )));
            }
        }
    }
    Ok(())
}

fn topo_sort_cells(cells: &HashMap<String, CellState>) -> Result<Vec<String>, KernelErr> {
    let mut producers: HashMap<&str, &str> = HashMap::new();
    for c in cells.values() {
        for sym in c.defines_vars.iter().chain(c.defines_decls.iter()) {
            producers.insert(sym.as_str(), c.id.as_str());
        }
    }

    let mut indegree: HashMap<&str, usize> = HashMap::new();
    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for cid in cells.keys() {
        indegree.insert(cid.as_str(), 0);
        adj.insert(cid.as_str(), Vec::new());
    }

    for c in cells.values() {
        let mut seen_parents: HashSet<&str> = HashSet::new();
        for sym in &c.reads {
            if let Some(&pid) = producers.get(sym.as_str())
                && pid != c.id
                && seen_parents.insert(pid)
            {
                if let Some(list) = adj.get_mut(pid) {
                    list.push(c.id.as_str());
                }
                if let Some(deg) = indegree.get_mut(c.id.as_str()) {
                    *deg += 1;
                }
            }
        }
    }

    let mut ready: BTreeMap<(usize, String), String> = BTreeMap::new();
    for (id, deg) in &indegree {
        if *deg == 0 {
            let ord = cells[*id].order;
            ready.insert((ord, (*id).to_string()), (*id).to_string());
        }
    }

    let mut order = Vec::with_capacity(cells.len());
    while let Some((_, cid)) = ready.pop_first() {
        order.push(cid.clone());
        if let Some(children) = adj.get(cid.as_str()) {
            for &child in children {
                if let Some(d) = indegree.get_mut(child) {
                    *d -= 1;
                    if *d == 0 {
                        ready.insert((cells[child].order, child.to_string()), child.to_string());
                    }
                }
            }
        }
    }

    if order.len() != cells.len() {
        let mut cycle_ids: Vec<&str> = indegree
            .into_iter()
            .filter_map(|(id, deg)| (deg > 0).then_some(id))
            .collect();
        cycle_ids.sort_unstable();
        return Err(KernelErr::BadRequest(format!(
            "dependency cycle detected among cells: {}",
            cycle_ids.join(", ")
        )));
    }
    Ok(order)
}

fn downstream_closure(cells: &HashMap<String, CellState>, root_id: &str) -> HashSet<String> {
    let mut producers: HashMap<&str, &str> = HashMap::new();
    for c in cells.values() {
        for sym in c.defines_vars.iter().chain(c.defines_decls.iter()) {
            producers.insert(sym.as_str(), c.id.as_str());
        }
    }
    let mut children: HashMap<&str, Vec<&str>> = HashMap::new();
    for c in cells.values() {
        for sym in &c.reads {
            if let Some(&pid) = producers.get(sym.as_str())
                && pid != c.id
            {
                children.entry(pid).or_default().push(c.id.as_str());
            }
        }
    }
    let mut visited = HashSet::new();
    let mut stack = vec![root_id.to_string()];
    while let Some(cur) = stack.pop() {
        if visited.insert(cur.clone())
            && let Some(kids) = children.get(cur.as_str())
        {
            for &kid in kids {
                stack.push(kid.to_string());
            }
        }
    }
    visited
}

fn compute_cell_hash(
    kind: CellKind,
    source: &str,
    db: Option<&str>,
    result_var: Option<&str>,
) -> u64 {
    let mut h: u64 = 14_695_981_039_346_656_037;
    let mut mix = |s: &str| {
        for &b in s.as_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(1_099_511_628_211);
        }
        h ^= 0xff;
        h = h.wrapping_mul(1_099_511_628_211);
    };
    mix(kind.as_str());
    mix(source);
    mix(db.unwrap_or(""));
    mix(result_var.unwrap_or(""));
    h
}

pub fn split_use_lines(src: &str) -> (Vec<String>, String) {
    let mut uses = Vec::new();
    let mut rest = String::with_capacity(src.len());
    let mut in_triple = false;
    for line in src.lines() {
        let trimmed = line.trim();
        let triple_count = line.matches("\"\"\"").count();
        if !in_triple
            && let Ok(lexed) = lex(FileId(0), trimmed)
            && matches!(
                lexed.tokens.first().map(|t| &t.kind),
                Some(TokenKind::KwUse)
            )
        {
            uses.push(trimmed.to_string());
            rest.push('\n');
            continue;
        }
        if triple_count % 2 == 1 {
            in_triple = !in_triple;
        }
        rest.push_str(line);
        rest.push('\n');
    }
    (uses, rest)
}

fn top_item_kind_name(top: &TopItem) -> (&'static str, String) {
    match top {
        TopItem::Tag(t) => ("tag", t.name.name.clone()),
        TopItem::Schema(s) => ("schema", s.name.name.clone()),
        TopItem::Struct(s) => ("struct", s.name.name.clone()),
        TopItem::Enum(e) => ("enum", e.name.name.clone()),
        TopItem::Const(c) => ("const", c.name.name.clone()),
        TopItem::Fn(f) => ("fn", f.name.name.clone()),
        TopItem::Test(t) => ("test", t.name.clone()),
    }
}

fn is_builtin_symbol(sym: &str) -> bool {
    STDLIB_MODULES.contains(&sym)
        || matches!(
            sym,
            "Int"
                | "Decimal"
                | "Float"
                | "Bool"
                | "Text"
                | "Bytes"
                | "Date"
                | "Timestamp"
                | "Duration"
                | "Unit"
                | "Option"
                | "Result"
                | "List"
                | "Map"
                | "Table"
                | "Json"
                | "DynamicTable"
                | "Chart"
                | "Report"
                | "Profile"
                | "LinearModel"
                | "StatTest"
                | "Args"
                | "Clock"
                | "ReadFiles"
                | "WriteFiles"
                | "ReadDB"
                | "RawReadDB"
                | "WriteTable"
                | "HttpsAllow"
                | "LocalHttpAllow"
                | "S3Allow"
                | "LocalSocketAllow"
                | "Declassify"
                | "Some"
                | "Ok"
                | "Err"
                | "Error"
                | "None"
                | "true"
                | "false"
                | "untyped"
                | "files"
                | "console"
                | "table"
                | "profile"
                | "count"
                | "sum"
                | "mean"
                | "min"
                | "max"
                | "median"
                | "stddev"
                | "count_distinct"
                | "count_if"
                | "any"
                | "all"
                | "first"
                | "last"
                | "coarsen"
                | "bucket"
                | "row_number"
                | "rank"
                | "lag"
                | "lead"
                | "where"
                | "derive"
                | "select"
                | "group_by"
                | "summarize"
                | "sort_by"
                | "limit"
                | "offset"
                | "join"
                | "left_join"
                | "anti_join"
                | "semi_join"
                | "pivot"
                | "crosstab"
                | "redact"
                | "suppress_small_groups"
                | "chart_bar"
                | "chart_line"
                | "chart_scatter"
                | "chart_histogram"
                | "chart_heatmap"
                | "add_summary"
                | "add_chart"
                | "add_table"
                | "asc"
                | "desc"
                | "distinct_by"
                | "union_all"
        )
}

fn collect_for_target_names(t: &ForTarget, out: &mut HashSet<String>) {
    match t {
        ForTarget::Name(n) => {
            out.insert(n.name.clone());
        }
        ForTarget::Wildcard(_) => {}
        ForTarget::Tuple(ts, _) => {
            for sub in ts {
                collect_for_target_names(sub, out);
            }
        }
    }
}

fn collect_type_expr_reads(ty: &TypeExpr, reads: &mut HashSet<String>) {
    match &ty.kind {
        TypeKind::Named { name, args } => {
            reads.insert(name.name.clone());
            for a in args {
                match a {
                    TypeArg::Type(t) => collect_type_expr_reads(t, reads),
                    TypeArg::NamedType { ty, .. } => collect_type_expr_reads(ty, reads),
                    TypeArg::Text { .. } | TypeArg::NamedTags { .. } | TypeArg::RowRest { .. } => {}
                }
            }
        }
        TypeKind::Tuple(elems) => {
            for t in elems {
                collect_type_expr_reads(t, reads);
            }
        }
    }
}

fn collect_top_reads(
    top: &TopItem,
    local_defined: &mut HashSet<String>,
    reads: &mut HashSet<String>,
) -> Result<(), KernelErr> {
    match top {
        TopItem::Schema(s) => {
            for f in &s.fields {
                collect_type_expr_reads(&f.ty, reads);
                if let Some(c) = &f.constraint {
                    collect_expr_reads(c, local_defined, reads)?;
                }
            }
        }
        TopItem::Struct(s) => {
            for f in &s.fields {
                collect_type_expr_reads(&f.ty, reads);
            }
        }
        TopItem::Enum(e) => {
            for v in &e.variants {
                for f in &v.fields {
                    match f {
                        crate::syntax::VariantField::Named { ty, .. }
                        | crate::syntax::VariantField::Positional { ty, .. } => {
                            collect_type_expr_reads(ty, reads);
                        }
                    }
                }
            }
        }
        TopItem::Const(c) => {
            if let Some(t) = &c.ty {
                collect_type_expr_reads(t, reads);
            }
            collect_expr_reads(&c.value, local_defined, reads)?;
        }
        TopItem::Fn(f) => {
            let mut fn_locals = local_defined.clone();
            for p in &f.params {
                fn_locals.insert(p.name.name.clone());
                collect_type_expr_reads(&p.ty, reads);
            }
            if let Some(ret) = &f.ret_ty {
                collect_type_expr_reads(&ret.ty, reads);
            }
            for fst in &f.body {
                match fst {
                    crate::syntax::FnStmt::Stmt(st) => {
                        collect_stmt_reads(st, &mut fn_locals, reads)?;
                    }
                    crate::syntax::FnStmt::Promise { expr, .. } => {
                        collect_expr_reads(expr, &fn_locals, reads)?;
                    }
                    crate::syntax::FnStmt::Examples { stmts, .. } => {
                        let mut ex_locals = fn_locals.clone();
                        for st in stmts {
                            collect_stmt_reads(st, &mut ex_locals, reads)?;
                        }
                    }
                }
            }
        }
        TopItem::Tag(_) | TopItem::Test(_) => {}
    }
    Ok(())
}

fn collect_stmt_reads(
    st: &Stmt,
    locals: &mut HashSet<String>,
    reads: &mut HashSet<String>,
) -> Result<(), KernelErr> {
    match &st.kind {
        StmtKind::Var { name, ty, value } => {
            if let Some(t) = ty {
                collect_type_expr_reads(t, reads);
            }
            collect_expr_reads(value, locals, reads)?;
            locals.insert(name.name.clone());
        }
        StmtKind::Assign { lhs, rhs } => {
            collect_expr_reads(rhs, locals, reads)?;
            let mut bound = Vec::new();
            collect_lhs_bound_names(lhs, &mut bound);
            for b in bound {
                locals.insert(b);
            }
        }
        StmtKind::Assert(e) | StmtKind::Expr(e) => collect_expr_reads(e, locals, reads)?,
        StmtKind::Return { value, guard } => {
            if let Some(v) = value {
                collect_expr_reads(v, locals, reads)?;
            }
            if let Some(g) = guard {
                collect_expr_reads(g, locals, reads)?;
            }
        }
        StmtKind::Break { guard } | StmtKind::Continue { guard } => {
            if let Some(g) = guard {
                collect_expr_reads(g, locals, reads)?;
            }
        }
        StmtKind::Stop(e) => {
            if let Some(ex) = e {
                collect_expr_reads(ex, locals, reads)?;
            }
        }
        StmtKind::For { target, iter, body } => {
            collect_expr_reads(iter, locals, reads)?;
            let mut body_locals = locals.clone();
            collect_for_target_names(target, &mut body_locals);
            for sub in body {
                collect_stmt_reads(sub, &mut body_locals, reads)?;
            }
        }
        StmtKind::While { cond, body } => {
            collect_expr_reads(cond, locals, reads)?;
            let mut body_locals = locals.clone();
            for sub in body {
                collect_stmt_reads(sub, &mut body_locals, reads)?;
            }
        }
    }
    Ok(())
}

fn collect_expr_reads(
    expr: &Expr,
    locals: &HashSet<String>,
    reads: &mut HashSet<String>,
) -> Result<(), KernelErr> {
    let fake_stmt = Stmt {
        kind: StmtKind::Expr(expr.clone()),
        span: expr.span,
    };
    walk_stmt_exprs(&fake_stmt, &mut |e| {
        match &e.kind {
            ExprKind::Ident(n) => {
                if !locals.contains(n.as_str()) {
                    reads.insert(n.clone());
                }
            }
            ExprKind::CapName(c) => {
                reads.insert(c.clone());
            }
            ExprKind::Call { callee, args } => {
                // Record named schema argument in e.g. `files.read_csv(..., as: MySchema)`
                for a in args {
                    if let CallArg::Named { name, value, .. } = a
                        && name.name == "as"
                        && let ExprKind::CapName(schema_name) = &value.kind
                    {
                        reads.insert(schema_name.clone());
                    }
                }
                let _ = callee;
            }
            _ => {}
        }
        Ok(false)
    })
    .map_err(KernelErr::BadRequest)
}

fn render_binding_param(
    name: &str,
    lty: &LTy,
    bind_id: &mut usize,
    top_decls: &[TopDeclRecord],
    declared_tags: &HashSet<String>,
    custom_tags: &mut Vec<String>,
    param_schemas: &mut Vec<String>,
) -> Option<String> {
    match &lty.ty {
        Ty::Table(tt) => {
            // Check compatibility (valid identifiers, non-ADT columns).
            if tt.cols.is_empty() || tt.cols.iter().any(|c| scalar_has_data(&c.ty)) {
                return None;
            }
            // Synthesize schema merging row_tags + order_tags + outer lty.tags to preserve IFC cleanly.
            let mut merged_tt = tt.clone();
            merged_tt.row_tags = tt.row_tags.union(&tt.order_tags).union(&lty.tags);
            let sname = format!("KernelBind_{bind_id}");
            *bind_id += 1;
            for t in merged_tt.row_tags.elems() {
                if !declared_tags.contains(t) && !custom_tags.contains(t) {
                    custom_tags.push(t.clone());
                }
            }
            for c in &merged_tt.cols {
                for t in c.tags.elems() {
                    if !declared_tags.contains(t) && !custom_tags.contains(t) {
                        custom_tags.push(t.clone());
                    }
                }
            }
            param_schemas.push(render_table_ty_as_schema(&sname, &merged_tt));
            Some(format!("{name}: Table({sname})"))
        }
        other => {
            let ty_str = render_ty_surface(other, top_decls)?;
            for t in lty.tags.elems() {
                if !declared_tags.contains(t) && !custom_tags.contains(t) {
                    custom_tags.push(t.clone());
                }
            }
            if lty.tags.is_empty() {
                Some(format!("{name}: {ty_str}"))
            } else {
                Some(format!(
                    "{name}: {ty_str} [{}]",
                    lty.tags.elems().join(", ")
                ))
            }
        }
    }
}

fn scalar_has_data(ty: &ScalarTy) -> bool {
    match ty {
        ScalarTy::Data(_) => true,
        ScalarTy::Option(inner) => scalar_has_data(inner),
        _ => false,
    }
}

fn render_ty_surface(ty: &Ty, top_decls: &[TopDeclRecord]) -> Option<String> {
    match ty {
        Ty::Unit => Some("Unit".to_string()),
        Ty::Bool => Some("Bool".to_string()),
        Ty::Int => Some("Int".to_string()),
        Ty::Decimal => Some("Decimal".to_string()),
        Ty::Float => Some("Float".to_string()),
        Ty::Text => Some("Text".to_string()),
        Ty::Bytes => Some("Bytes".to_string()),
        Ty::Date => Some("Date".to_string()),
        Ty::Timestamp => Some("Timestamp".to_string()),
        Ty::Duration => Some("Duration".to_string()),
        Ty::Profile(_) => Some("Profile".to_string()),
        Ty::Chart(_) => Some("Chart".to_string()),
        Ty::Report(_) => Some("Report".to_string()),
        Ty::LinearModel => Some("LinearModel".to_string()),
        Ty::StatTest => Some("StatTest".to_string()),
        Ty::Option(inner) => Some(format!("{}?", render_ty_surface(inner, top_decls)?)),
        Ty::List(el) => Some(format!("List({})", render_ty_surface(&el.ty, top_decls)?)),
        Ty::Map { key, val } => Some(format!(
            "Map({}, {})",
            render_ty_surface(&key.ty, top_decls)?,
            render_ty_surface(&val.ty, top_decls)?
        )),
        Ty::Tuple(elems) => {
            let mut parts = Vec::with_capacity(elems.len());
            for el in elems {
                parts.push(render_ty_surface(&el.ty, top_decls)?);
            }
            Some(format!("({})", parts.join(", ")))
        }
        Ty::Result { ok_ty, err_ty } => Some(format!(
            "Result({}, {})",
            render_ty_surface(ok_ty, top_decls)?,
            render_ty_surface(err_ty, top_decls)?
        )),
        Ty::Data(name) => top_decls
            .iter()
            .any(|d| matches!(d.kind, "struct" | "enum" | "schema") && d.name == *name)
            .then(|| name.clone()),
        _ => None,
    }
}

fn normalize_cached_val(v: Val) -> Val {
    match &v {
        Val::Table(tv) => Val::Columnar(Arc::new(VmTable::from_table_val(tv, 2048))),
        _ => v,
    }
}

fn unpack_cell_return(
    defines_vars: &[String],
    has_tail_expr: bool,
    val: Val,
    ret_lty: LTy,
) -> (Vec<CachedBinding>, Option<(LTy, Val)>) {
    match (defines_vars.is_empty(), has_tail_expr) {
        (true, false) => (Vec::new(), None),
        (true, true) => (Vec::new(), Some((ret_lty, normalize_cached_val(val)))),
        (false, false) => {
            if defines_vars.len() == 1 {
                let norm = normalize_cached_val(val);
                let b = CachedBinding {
                    name: defines_vars[0].clone(),
                    lty: ret_lty.clone(),
                    val: norm.clone(),
                };
                (vec![b], Some((ret_lty, norm)))
            } else if let (Val::Tuple(vals), Ty::Tuple(ltys)) = (&val, &ret_lty.ty) {
                let mut out = Vec::with_capacity(defines_vars.len());
                for ((name, el), v) in defines_vars.iter().zip(ltys).zip(vals) {
                    let eff = LTy::new(el.ty.clone(), el.tags.union(&ret_lty.tags));
                    out.push(CachedBinding {
                        name: name.clone(),
                        lty: eff,
                        val: normalize_cached_val(v.clone()),
                    });
                }
                let primary = out.last().map(|b| (b.lty.clone(), b.val.clone()));
                (out, primary)
            } else {
                (Vec::new(), None)
            }
        }
        (false, true) => {
            if let (Val::Tuple(vals), Ty::Tuple(ltys)) = (&val, &ret_lty.ty)
                && vals.len() == 2
                && ltys.len() == 2
            {
                let vars_val = &vals[0];
                let expr_val = normalize_cached_val(vals[1].clone());
                let vars_lty_raw = &ltys[0];
                let expr_lty_raw = &ltys[1];
                let expr_lty = LTy::new(
                    expr_lty_raw.ty.clone(),
                    expr_lty_raw.tags.union(&ret_lty.tags),
                );
                let vars_lty = LTy::new(
                    vars_lty_raw.ty.clone(),
                    vars_lty_raw.tags.union(&ret_lty.tags),
                );
                let mut bindings = Vec::new();
                if defines_vars.len() == 1 {
                    bindings.push(CachedBinding {
                        name: defines_vars[0].clone(),
                        lty: vars_lty,
                        val: normalize_cached_val(vars_val.clone()),
                    });
                } else if let (Val::Tuple(vlist), Ty::Tuple(llist)) = (vars_val, &vars_lty.ty) {
                    for ((name, el), v) in defines_vars.iter().zip(llist).zip(vlist) {
                        bindings.push(CachedBinding {
                            name: name.clone(),
                            lty: LTy::new(el.ty.clone(), el.tags.union(&vars_lty.tags)),
                            val: normalize_cached_val(v.clone()),
                        });
                    }
                }
                (bindings, Some((expr_lty, expr_val)))
            } else {
                (Vec::new(), None)
            }
        }
    }
}

fn validate_readonly_sql(sql: &str) -> Result<(), String> {
    let trimmed = sql.trim().trim_end_matches(';').trim();
    if trimmed.is_empty() {
        return Err("SQL cell is empty".to_string());
    }
    if trimmed.contains(';') {
        return Err(
            "SQL cell supports a single statement only (multiple `;` statements rejected)"
                .to_string(),
        );
    }
    let first_word = trimmed
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_ascii_uppercase();
    if !matches!(
        first_word.as_str(),
        "SELECT" | "WITH" | "EXPLAIN" | "PRAGMA"
    ) {
        return Err(format!(
            "SQL cells are strictly read-only (`SELECT`/`WITH`/`EXPLAIN`/`PRAGMA`), rejected `{first_word}`"
        ));
    }
    let upper = trimmed.to_ascii_uppercase();
    for forbidden in [
        "INSERT ", "UPDATE ", "DELETE ", "DROP ", "ALTER ", "CREATE ", "ATTACH ", "DETACH ",
        "REPLACE ", "VACUUM",
    ] {
        if upper.contains(forbidden) {
            return Err(format!(
                "write/DDL SQL keyword `{}` is forbidden in kernel SQL cells",
                forbidden.trim()
            ));
        }
    }
    Ok(())
}

fn infer_file_by_ext(
    path: &Path,
    schema_name: &str,
    format_override: Option<&str>,
    sheet: Option<&str>,
    sample_rows: usize,
) -> Result<InferredSchema, String> {
    let lower = strip_compression_ext(&path.to_string_lossy()).to_ascii_lowercase();
    let fmt = format_override
        .map(str::to_ascii_lowercase)
        .unwrap_or_else(|| {
            if lower.ends_with(".parquet") {
                "parquet".to_string()
            } else if lower.ends_with(".xlsx") {
                "xlsx".to_string()
            } else if lower.ends_with(".tsv") {
                "tsv".to_string()
            } else if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") {
                "jsonl".to_string()
            } else {
                "csv".to_string()
            }
        });

    match fmt.as_str() {
        "parquet" => infer_parquet_schema_from_file(path, schema_name),
        "xlsx" => infer_xlsx_schema_from_file(path, sheet, schema_name),
        "tsv" => infer_schema_from_file(path, schema_name, Some(InferFormat::Tsv), sample_rows),
        "jsonl" => infer_schema_from_file(path, schema_name, Some(InferFormat::Jsonl), sample_rows),
        _ => infer_schema_from_file(path, schema_name, Some(InferFormat::Csv), sample_rows),
    }
}

fn source_table_from_inferred(
    schema_name: &str,
    raw_path: &str,
    inferred: &InferredSchema,
    sheet: Option<&str>,
) -> SourceTableMeta {
    let schema_src = render_untyped_public_schema(schema_name, inferred);
    let cols = inferred
        .cols
        .iter()
        .map(|c| {
            let pii = c.pii_hint || looks_like_pii_column(&c.name);
            SourceColMeta {
                name: c.name.clone(),
                ty: if c.nullable {
                    format!("{}?", c.ty.dana_name())
                } else {
                    c.ty.dana_name().to_string()
                },
                nullable: c.nullable,
                pii_hint: pii,
                tags: if pii {
                    vec!["pii".to_string()]
                } else {
                    Vec::new()
                },
            }
        })
        .collect();
    let esc = escape_dana_str(raw_path);
    let lower = strip_compression_ext(raw_path).to_ascii_lowercase();
    let read_snippet = if lower.ends_with(".parquet") {
        format!("rows = untyped.read_parquet(\"{esc}\")")
    } else if lower.ends_with(".xlsx") {
        if let Some(sh) = sheet {
            format!(
                "rows = untyped.read_xlsx(\"{esc}\", sheet: \"{}\")",
                escape_dana_str(sh)
            )
        } else {
            format!("rows = untyped.read_xlsx(\"{esc}\")")
        }
    } else if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") {
        format!("rows = untyped.read_jsonl(\"{esc}\")")
    } else {
        format!("rows = untyped.read_csv(\"{esc}\")")
    };
    SourceTableMeta {
        name: raw_path.to_string(),
        schema_name: schema_name.to_string(),
        schema_src,
        read_snippet,
        cols,
    }
}

fn source_table_from_locked(db_name: &str, tbl: &LockedTable) -> SourceTableMeta {
    let schema_name = locked_table_to_schema_name(&tbl.name);
    let (schema_src, _) = render_locked_table_schema(&schema_name, tbl);
    let cols = tbl
        .cols
        .iter()
        .map(|c| SourceColMeta {
            name: c.name.clone(),
            ty: format_scalar_ty_name(&c.effective_scalar_ty()),
            nullable: c.nullable,
            pii_hint: !c.tags.is_empty() || looks_like_pii_column(&c.name),
            tags: c.tags.elems().to_vec(),
        })
        .collect();
    let esc = escape_dana_str(&tbl.name);
    let read_snippet = format!(
        "{} = {db_name}.table(\"{esc}\")",
        tbl.name.to_ascii_lowercase().replace('.', "_")
    );
    SourceTableMeta {
        name: tbl.name.clone(),
        schema_name,
        schema_src,
        read_snippet,
        cols,
    }
}

fn parse_modb_describe(body: &JsonValue) -> Vec<SourceTableMeta> {
    let mut out = Vec::new();
    let collections = body
        .get("collections")
        .or_else(|| body.get("tables"))
        .and_then(|v| match v {
            JsonValue::Array(a) => Some(a.as_slice()),
            _ => None,
        })
        .unwrap_or(&[]);

    for entry in collections {
        let Some(name) = entry.get("name").and_then(JsonValue::as_str) else {
            continue;
        };
        let schema_name = locked_table_to_schema_name(name);
        let fields = entry
            .get("fields")
            .or_else(|| entry.get("columns"))
            .and_then(|v| match v {
                JsonValue::Array(a) => Some(a.as_slice()),
                _ => None,
            })
            .unwrap_or(&[]);

        let mut cols = Vec::new();
        let mut locked_cols = Vec::new();
        for f in fields {
            let Some(fname) = f.get("name").and_then(JsonValue::as_str) else {
                continue;
            };
            let fty_raw = f
                .get("type")
                .or_else(|| f.get("ty"))
                .and_then(JsonValue::as_str)
                .unwrap_or("Text");
            let nullable = match f.get("nullable") {
                Some(JsonValue::Bool(b)) => *b,
                _ => false,
            };
            let inferred_ty = match fty_raw.to_ascii_lowercase().as_str() {
                "int" | "integer" | "i64" => InferredTy::Int,
                "decimal" | "money" => InferredTy::Decimal,
                "float" | "f64" | "number" | "double" => InferredTy::Float,
                "bool" | "boolean" => InferredTy::Bool,
                "date" => InferredTy::Date,
                "timestamp" | "datetime" => InferredTy::Timestamp,
                "bytes" | "blob" => InferredTy::Bytes,
                _ => InferredTy::Text,
            };
            let tags_vec: Vec<String> = f
                .get("tags")
                .and_then(|v| match v {
                    JsonValue::Array(items) => Some(
                        items
                            .iter()
                            .filter_map(|t| t.as_str().map(str::to_string))
                            .collect(),
                    ),
                    _ => None,
                })
                .unwrap_or_default();
            let pii = !tags_vec.is_empty() || looks_like_pii_column(fname);
            cols.push(SourceColMeta {
                name: fname.to_string(),
                ty: if nullable {
                    format!("{}?", inferred_ty.dana_name())
                } else {
                    inferred_ty.dana_name().to_string()
                },
                nullable,
                pii_hint: pii,
                tags: tags_vec.clone(),
            });
            locked_cols.push(LockedCol {
                name: fname.to_string(),
                ty: inferred_ty.to_scalar_ty(false),
                nullable,
                pk: fname == "id",
                tags: TagSet::of_list(tags_vec),
            });
        }
        let locked_tbl = LockedTable {
            name: name.to_string(),
            cols: locked_cols,
        };
        let (schema_src, _) = render_locked_table_schema(&schema_name, &locked_tbl);
        out.push(SourceTableMeta {
            name: name.to_string(),
            schema_name,
            schema_src,
            read_snippet: format!("# MoDB collection `{name}` via LocalHttpAllow"),
            cols,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn make_run_config_preserves_dry_run_flag() -> Result<(), String> {
        let dir = std::env::temp_dir().join(format!("dana_kernel_cfg_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let engine = KernelEngine::new(KernelConfig {
            work_dir: dir.clone(),
            ..KernelConfig::default()
        })
        .map_err(|e| e.to_string())?;
        assert!(!engine.make_run_config(false).dry_run);
        assert!(engine.make_run_config(true).dry_run);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
