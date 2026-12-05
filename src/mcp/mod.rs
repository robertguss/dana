//! Zero-crate built-in MCP (Model Context Protocol) privacy-firewall server (`dana mcp`).
//!
//! Speaks JSON-RPC 2.0 over newline-delimited stdio (`stdin` -> `stdout`), keeping `stdout`
//! strictly for protocol frames. Every tool enforces path confinement, `dana.policy`,
//! `schema.lock`, and Dana's full privacy lattice so zero raw sensitive values or implicit
//! filter/sort/group side-channels leak to AI agents.

use std::collections::HashMap;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Component, Path, PathBuf};

use crate::base::{SourceMap, render_diagnostic};
use crate::check::{check_resolved_with_lock, resolve_path};
use crate::cli::graduate::{GraduateSource, graduate_pipeline};
use crate::cli::query::redact_table_for_output;
use crate::core::syntax::{LTy, Policy, ScalarTy, TagSet, Ty};
use crate::db::SqlDialect;
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::glob::{
    InstantLoadOpts, LoadedSource, load_instant_source_with_lock, split_db_table_spec,
};
use crate::formats::json::{JsonValue, format_json_array_table, parse_json, to_json_compact};
use crate::lower::{LoweredProgram, lower_program};
use crate::oracle::value::{TableVal, Val, redact_tags};
use crate::plan::explain_exec_plan_with_pushdown_scoped;
use crate::repl::{format_lty_human, format_repl_value};
use crate::runtime::{EvalProgramResult, RunConfig, RunResult};
use crate::stats::profile::{format_scalar_ty_name, profile_vm_table, render_profile_terminal};
use crate::vm::instant::{
    INSTANT_ENTRY, InstantSource, ROWS, compile_instant, eval_instant, load_rows_for,
};
use crate::vm::{VmConfig, run_exec_program_vm};

fn untrusted_text_handle(text: &str) -> String {
    use crate::formats::crypto::{sha256, to_hex_lower};
    let digest = to_hex_lower(&sha256(text.as_bytes()));
    format!(
        "[UNTRUSTED_TEXT:sha256:{}:len={}]",
        &digest[..12],
        text.len()
    )
}

fn mask_untrusted_text(value: &mut Val) {
    let cell = match value {
        Val::OptSome(inner) => inner.as_mut(),
        other => other,
    };
    if let Val::Text(text) = cell {
        *text = untrusted_text_handle(text);
    }
}

fn mask_query_value(
    value: &mut Val,
    ty: &Ty,
    outer: &TagSet,
    layouts: &HashMap<String, crate::runtime::ir::StructLayout>,
) -> Result<(), String> {
    let mask_child = |value: &mut Val, child: &LTy| {
        mask_query_value(value, &child.ty, &outer.union(&child.tags), layouts)
    };
    if !outer.remove("untrusted").is_empty() {
        if matches!(ty, Ty::Table(_) | Ty::DynamicTable(_)) {
            return Err(
                "E0202: privacy firewall blocked a query containing a sensitive table".into(),
            );
        }
        return Ok(());
    }
    match (value, ty) {
        (Val::Text(text), Ty::Text) if outer.contains("untrusted") => {
            *text = untrusted_text_handle(text);
        }
        (Val::OptSome(value), Ty::Option(ty)) => mask_query_value(value, ty, outer, layouts)?,
        (Val::ResOk(value), Ty::Result { ok_ty, .. }) => {
            mask_query_value(value, ok_ty, outer, layouts)?
        }
        (Val::ResErr(value), Ty::Result { err_ty, .. }) => {
            mask_query_value(value, err_ty, outer, layouts)?
        }
        (Val::List(values), Ty::List(child)) => {
            for value in values {
                mask_child(value, child)?;
            }
        }
        (Val::Tuple(values), Ty::Tuple(types)) => {
            for (value, child) in values.iter_mut().zip(types) {
                mask_child(value, child)?;
            }
        }
        (Val::Map(pairs), Ty::Map { key, val }) => {
            for (k, v) in pairs {
                mask_child(k, key)?;
                mask_child(v, val)?;
            }
        }
        (
            Val::Ctor {
                ctor_name, fields, ..
            },
            Ty::Data(data_name),
        ) => {
            if let Some(layout) = layouts.get(data_name).or_else(|| {
                layouts.get(&crate::check::types::enum_ctor_layout_key(
                    data_name, ctor_name,
                ))
            }) {
                for (field, child) in fields.iter_mut().zip(&layout.field_ltys) {
                    mask_child(field, child)?;
                }
            }
        }
        (value, Ty::Table(table_ty)) => {
            let row_tags = table_ty.row_tags.union(&table_ty.order_tags).union(outer);
            if !row_tags.remove("untrusted").is_empty() {
                return Err(
                    "E0202: privacy firewall blocked a query containing a sensitive table".into(),
                );
            }
            if let Some(mut table) = value.to_table_val() {
                for (index, (runtime, declared)) in
                    table.cols.iter().zip(&table_ty.cols).enumerate()
                {
                    let tags = runtime.tags.union(&declared.tags).union(&row_tags);
                    if tags == TagSet::singleton("untrusted") {
                        for row in &mut table.rows {
                            if let Some(cell) = row.cells.get_mut(index) {
                                mask_untrusted_text(cell);
                            }
                        }
                    }
                }
                *value = Val::Table(table);
            }
        }
        (_, Ty::Chart(tags) | Ty::Profile(tags) | Ty::Report(tags))
            if tags.contains("untrusted") || outer.contains("untrusted") =>
        {
            return Err(
                "E0202: privacy firewall blocked a display value carrying [untrusted]".into(),
            );
        }
        (Val::DynTable { headers, rows }, Ty::DynamicTable(tags)) => {
            let tags = tags.union(outer);
            if !tags.remove("untrusted").is_empty() {
                return Err(
                    "E0202: privacy firewall blocked a query containing a sensitive dynamic table"
                        .into(),
                );
            }
            if tags.contains("untrusted") {
                for header in headers {
                    *header = untrusted_text_handle(header);
                }
                for row in rows {
                    for cell in row {
                        mask_untrusted_text(cell);
                    }
                }
            }
        }
        _ => {}
    }
    Ok(())
}

const MAX_PAGE_LIMIT: usize = 100;

fn schema_column_fields(
    name: &str,
    ty: &ScalarTy,
    nullable: bool,
    tags: &[String],
) -> Vec<(String, JsonValue)> {
    vec![
        ("name".to_string(), JsonValue::Str(name.to_string())),
        (
            "type".to_string(),
            JsonValue::Str(format_scalar_ty_name(ty)),
        ),
        ("nullable".to_string(), JsonValue::Bool(nullable)),
        (
            "tags".to_string(),
            JsonValue::Array(tags.iter().cloned().map(JsonValue::Str).collect()),
        ),
    ]
}
const DEFAULT_PAGE_LIMIT: usize = 25;

/// Configuration for the privacy-firewall [`McpServer`].
#[derive(Clone, Debug)]
pub struct McpConfig {
    pub work_dir: PathBuf,
    pub policy: Option<Policy>,
    pub schema_lock: Option<SchemaLockFile>,
    pub db_bindings: Vec<(String, String)>,
}

impl Default for McpConfig {
    fn default() -> Self {
        Self {
            work_dir: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            policy: None,
            schema_lock: None,
            db_bindings: Vec::new(),
        }
    }
}

/// Zero-crate JSON-RPC 2.0 MCP privacy-firewall server.
#[derive(Debug)]
pub struct McpServer {
    cfg: McpConfig,
    metric_signer: Option<crate::ffi::crypto::Ed25519Keypair>,
    metric_policy_path: Option<PathBuf>,
    metric_lock_path: Option<PathBuf>,
}

impl McpServer {
    #[must_use]
    pub fn new(cfg: McpConfig) -> Self {
        Self {
            cfg,
            metric_signer: None,
            metric_policy_path: None,
            metric_lock_path: None,
        }
    }

    /// Run the JSON-RPC 2.0 loop over arbitrary `BufRead` / `Write` streams.
    ///
    /// # Errors
    /// Returns an I/O error if reading or writing fails.
    pub fn serve_io<R: BufRead, W: Write>(&self, mut reader: R, out: &mut W) -> io::Result<()> {
        let mut line = String::new();
        loop {
            line.clear();
            if reader.read_line(&mut line)? == 0 {
                break;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(resp) = self.handle_json_line(trimmed) {
                writeln!(out, "{}", to_json_compact(&resp))?;
                out.flush()?;
            }
        }
        Ok(())
    }

    /// Handle a single JSON-RPC 2.0 request line, returning `None` for notifications.
    #[must_use]
    pub fn handle_json_line(&self, raw: &str) -> Option<JsonValue> {
        let req = match parse_json(raw) {
            Ok(v) => v,
            Err(_) => {
                return Some(jsonrpc_error(
                    JsonValue::Null,
                    -32700,
                    "parse error: invalid JSON",
                ));
            }
        };
        let Some(entries) = req.as_object() else {
            return Some(jsonrpc_error(
                JsonValue::Null,
                -32600,
                "invalid request: expected JSON object",
            ));
        };
        let id = obj_get(entries, "id").cloned();
        let Some(method) = obj_get(entries, "method").and_then(JsonValue::as_str) else {
            return id.map(|i| jsonrpc_error(i, -32600, "invalid request: missing method"));
        };
        let params = obj_get(entries, "params");

        if method.starts_with("notifications/") {
            return None;
        }
        let req_id = id.unwrap_or(JsonValue::Null);

        let response = match method {
            "initialize" => jsonrpc_ok(
                req_id,
                JsonValue::Object(vec![
                    (
                        "protocolVersion".to_string(),
                        JsonValue::Str("2024-11-05".to_string()),
                    ),
                    (
                        "capabilities".to_string(),
                        JsonValue::Object(vec![
                            ("tools".to_string(), JsonValue::Object(Vec::new())),
                            ("resources".to_string(), JsonValue::Object(Vec::new())),
                        ]),
                    ),
                    (
                        "serverInfo".to_string(),
                        JsonValue::Object(vec![
                            ("name".to_string(), JsonValue::Str("dana-mcp".to_string())),
                            (
                                "version".to_string(),
                                JsonValue::Str(env!("CARGO_PKG_VERSION").to_string()),
                            ),
                        ]),
                    ),
                ]),
            ),
            "ping" => jsonrpc_ok(req_id, JsonValue::Object(Vec::new())),
            "tools/list" => jsonrpc_ok(
                req_id,
                JsonValue::Object(vec![("tools".to_string(), tool_definitions())]),
            ),
            "resources/list" => jsonrpc_ok(
                req_id,
                JsonValue::Object(vec![("resources".to_string(), self.list_resources_json())]),
            ),
            "resources/read" => match self.handle_resource_read(params) {
                Ok(v) => jsonrpc_ok(req_id, v),
                Err(msg) => jsonrpc_error(req_id, -32602, &msg),
            },
            "tools/call" => match self.handle_tool_call(params) {
                Ok(v) => jsonrpc_ok(req_id, v),
                Err(msg) => jsonrpc_ok(
                    req_id,
                    JsonValue::Object(vec![
                        ("isError".to_string(), JsonValue::Bool(true)),
                        (
                            "content".to_string(),
                            JsonValue::Array(vec![JsonValue::Object(vec![
                                ("type".to_string(), JsonValue::Str("text".to_string())),
                                ("text".to_string(), JsonValue::Str(msg)),
                            ])]),
                        ),
                    ]),
                ),
            },
            other => jsonrpc_error(req_id, -32601, &format!("method not found: `{other}`")),
        };
        Some(response)
    }

    fn handle_tool_call(&self, params: Option<&JsonValue>) -> Result<JsonValue, String> {
        let entries = params
            .and_then(JsonValue::as_object)
            .ok_or_else(|| "tools/call requires params object".to_string())?;
        let name = obj_get(entries, "name")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| "tools/call requires `name`".to_string())?;
        let empty_args: Vec<(String, JsonValue)> = Vec::new();
        let args = obj_get(entries, "arguments")
            .and_then(JsonValue::as_object)
            .unwrap_or(&empty_args);

        let payload = match name {
            "list_sources" => self.tool_list_sources(),
            "inspect_schema" => self.tool_inspect_schema(args)?,
            "profile_table" => self.tool_profile_table(args)?,
            "list_metrics" => self.tool_list_metrics(args)?,
            "evaluate_metric" => self.tool_evaluate_metric(args)?,
            "query_dana" => self.tool_query_dana(args)?,
            "explain_plan" => self.tool_explain_plan(args)?,
            "dry_run_script" => self.tool_dry_run_script(args)?,
            "graduate_script" => self.tool_graduate_script(args)?,
            other => return Err(format!("unknown tool `{other}`")),
        };

        Ok(JsonValue::Object(vec![
            ("isError".to_string(), JsonValue::Bool(false)),
            (
                "content".to_string(),
                JsonValue::Array(vec![JsonValue::Object(vec![
                    ("type".to_string(), JsonValue::Str("text".to_string())),
                    (
                        "text".to_string(),
                        JsonValue::Str(to_json_compact(&payload)),
                    ),
                ])]),
            ),
        ]))
    }

    fn list_resources_json(&self) -> JsonValue {
        let mut resources = Vec::new();
        for file in self.discover_data_files() {
            resources.push(JsonValue::Object(vec![
                (
                    "uri".to_string(),
                    JsonValue::Str(format!("dana://file/{file}")),
                ),
                ("name".to_string(), JsonValue::Str(file)),
                (
                    "mimeType".to_string(),
                    JsonValue::Str("application/json".to_string()),
                ),
            ]));
        }
        if let Some(ref lock) = self.cfg.schema_lock {
            for db in &lock.dbs {
                for tbl in &db.tables {
                    let label = format!("{}::{}", db.name, tbl.name);
                    resources.push(JsonValue::Object(vec![
                        (
                            "uri".to_string(),
                            JsonValue::Str(format!(
                                "dana://db/{}::{}",
                                crate::db::percent_encode(&db.name, false),
                                crate::db::percent_encode(&tbl.name, false)
                            )),
                        ),
                        ("name".to_string(), JsonValue::Str(label)),
                        (
                            "mimeType".to_string(),
                            JsonValue::Str("application/json".to_string()),
                        ),
                    ]));
                }
            }
        }
        JsonValue::Array(resources)
    }

    fn handle_resource_read(&self, params: Option<&JsonValue>) -> Result<JsonValue, String> {
        let entries = params
            .and_then(JsonValue::as_object)
            .ok_or_else(|| "resources/read requires params object".to_string())?;
        let uri = obj_get(entries, "uri")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| "resources/read requires `uri`".to_string())?;

        let payload_json = if let Some(source) = uri.strip_prefix("dana://file/") {
            self.tool_inspect_schema(&[("source".to_string(), JsonValue::Str(source.to_string()))])?
        } else if let Some(db_spec) = uri.strip_prefix("dana://db/") {
            let (db_name, table_name) = db_spec
                .split_once("::")
                .ok_or_else(|| format!("`{uri}` must have form `dana://db/<db>::<table>`"))?;
            let db_name = crate::db::percent_decode(db_name).map_err(|e| e.to_string())?;
            let table_name = crate::db::percent_decode(table_name).map_err(|e| e.to_string())?;
            let db = self
                .cfg
                .schema_lock
                .as_ref()
                .and_then(|lock| lock.find_db(&db_name))
                .ok_or_else(|| format!("unknown locked database resource `{db_name}`"))?;
            let tbl = db
                .tables
                .iter()
                .find(|t| t.name == table_name)
                .ok_or_else(|| format!("unknown locked table resource `{table_name}`"))?;
            let cols_json = tbl
                .cols
                .iter()
                .map(|c| {
                    let mut fields = schema_column_fields(
                        &c.name,
                        &c.effective_scalar_ty(),
                        c.nullable,
                        c.tags.elems(),
                    );
                    fields.push(("primary_key".to_string(), JsonValue::Bool(c.pk)));
                    JsonValue::Object(fields)
                })
                .collect();
            JsonValue::Object(vec![
                ("uri".to_string(), JsonValue::Str(uri.to_string())),
                ("db".to_string(), JsonValue::Str(db.name.clone())),
                (
                    "dialect".to_string(),
                    JsonValue::Str(db.dialect.to_string()),
                ),
                ("table".to_string(), JsonValue::Str(tbl.name.clone())),
                ("columns".to_string(), JsonValue::Array(cols_json)),
            ])
        } else {
            return Err(format!("unsupported resource uri `{uri}`"));
        };

        Ok(JsonValue::Object(vec![(
            "contents".to_string(),
            JsonValue::Array(vec![JsonValue::Object(vec![
                ("uri".to_string(), JsonValue::Str(uri.to_string())),
                (
                    "mimeType".to_string(),
                    JsonValue::Str("application/json".to_string()),
                ),
                (
                    "text".to_string(),
                    JsonValue::Str(to_json_compact(&payload_json)),
                ),
            ])]),
        )]))
    }

    fn discover_data_files(&self) -> Vec<String> {
        let mut out = Vec::new();
        collect_data_files_rec(&self.cfg.work_dir, &self.cfg.work_dir, &mut out, 0);
        out.sort();
        out
    }

    fn resolve_confined_source(&self, spec: &str) -> Result<String, String> {
        let trimmed = spec.trim();
        if trimmed.is_empty() || trimmed == "-" {
            return Err(
                "source must be a relative path or `file.db::table` within work_dir".to_string(),
            );
        }
        if let Some((db_part, table)) = split_db_table_spec(trimmed) {
            let lower = db_part.to_ascii_lowercase();
            if lower.starts_with("postgres://") || lower.starts_with("postgresql://") {
                return Err(
                    "direct unconfigured postgres URLs are forbidden in `dana mcp`".to_string(),
                );
            }
            let raw_path = db_part.strip_prefix("sqlite://").unwrap_or(db_part);
            let confined = self.confine_path(raw_path)?;
            return Ok(format!("{}::{table}", confined.display()));
        }
        let confined = self.confine_path(trimmed)?;
        Ok(confined.display().to_string())
    }

    fn confine_path(&self, raw: &str) -> Result<PathBuf, String> {
        let p = Path::new(raw);
        if p.is_absolute() {
            return Err(format!("path `{raw}` must be relative to workspace root"));
        }
        for comp in p.components() {
            if matches!(
                comp,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            ) {
                return Err(format!("path `{raw}` escapes workspace root"));
            }
        }
        let joined = self.cfg.work_dir.join(p);
        if joined.exists() {
            let canon_root =
                fs::canonicalize(&self.cfg.work_dir).unwrap_or_else(|_| self.cfg.work_dir.clone());
            let canon_target =
                fs::canonicalize(&joined).map_err(|e| format!("cannot access `{raw}`: {e}"))?;
            if !canon_target.starts_with(&canon_root) {
                return Err(format!("path `{raw}` resolves outside workspace root"));
            }
        }
        Ok(joined)
    }

    fn load_confined(&self, spec: &str) -> Result<LoadedSource, String> {
        let confined = self.resolve_confined_source(spec)?;
        load_instant_source_with_lock(
            &confined,
            &self.cfg.work_dir,
            &InstantLoadOpts::default(),
            &|_| None,
            self.cfg.schema_lock.as_ref(),
        )
    }

    fn tool_list_sources(&self) -> JsonValue {
        let files: Vec<JsonValue> = self
            .discover_data_files()
            .into_iter()
            .map(JsonValue::Str)
            .collect();
        let locked_tables: Vec<JsonValue> = self
            .cfg
            .schema_lock
            .as_ref()
            .map(|lock| {
                lock.dbs
                    .iter()
                    .flat_map(|db| {
                        db.tables
                            .iter()
                            .map(move |t| JsonValue::Str(format!("{}::{}", db.name, t.name)))
                    })
                    .collect()
            })
            .unwrap_or_default();
        JsonValue::Object(vec![
            ("files".to_string(), JsonValue::Array(files)),
            ("locked_tables".to_string(), JsonValue::Array(locked_tables)),
            (
                "policy_active".to_string(),
                JsonValue::Bool(self.cfg.policy.is_some()),
            ),
            (
                "privacy_mode".to_string(),
                JsonValue::Str("strict_redacted_firewall".to_string()),
            ),
        ])
    }

    fn tool_inspect_schema(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let loaded = self.load_confined(spec)?;
        let cols: Vec<JsonValue> = loaded
            .inferred
            .cols
            .iter()
            .map(|c| {
                JsonValue::Object(schema_column_fields(
                    &c.name,
                    &c.ty.to_scalar_ty(c.nullable),
                    c.nullable,
                    &c.tags,
                ))
            })
            .collect();
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            (
                "schema_name".to_string(),
                JsonValue::Str(loaded.schema_name.clone()),
            ),
            (
                "row_count".to_string(),
                JsonValue::Number(loaded.table.total_rows().to_string()),
            ),
            ("columns".to_string(), JsonValue::Array(cols)),
            (
                "dana_schema".to_string(),
                JsonValue::Str(loaded.inferred.render_dana()),
            ),
        ]))
    }

    fn tool_profile_table(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let loaded = self.load_confined(spec)?;
        let col_tags: Vec<(String, TagSet)> = loaded
            .table
            .cols
            .iter()
            .map(|c| (c.name.clone(), c.tags.clone()))
            .collect();
        let prof = profile_vm_table(&loaded.table, &TagSet::empty(), &col_tags);
        let rendered = render_profile_terminal(&prof);
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            (
                "row_count".to_string(),
                JsonValue::Number(loaded.table.total_rows().to_string()),
            ),
            ("profile".to_string(), JsonValue::Str(rendered)),
        ]))
    }

    fn tool_query_dana(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let pipeline = obj_get(args, "pipeline")
            .and_then(JsonValue::as_str)
            .unwrap_or("");
        let offset = arg_usize(args, "offset").unwrap_or(0);
        let limit = arg_usize(args, "limit")
            .unwrap_or(DEFAULT_PAGE_LIMIT)
            .clamp(1, MAX_PAGE_LIMIT);

        let loaded = load_rows_for(
            pipeline,
            &self.resolve_confined_source(spec)?,
            &InstantLoadOpts::default(),
            &self.cfg.work_dir,
            self.cfg.policy.as_ref(),
            self.cfg.schema_lock.as_ref(),
        )?;
        let (mut val, ret_lty, layouts) = self.eval_checked_pipeline(&loaded, pipeline)?;

        let untrusted = TagSet::singleton("untrusted");
        if let Ty::Table(ref tt) = ret_lty.ty {
            if !tt.row_tags.is_subset(&untrusted) {
                return Err(format!(
                    "E0202: privacy firewall blocked query with row-level sensitive taint [{}] (filter/group on sensitive data requires `suppress_small_groups` or removing sensitive predicates)",
                    tt.row_tags.elems().join(", ")
                ));
            }
            if !tt.order_tags.is_subset(&untrusted) {
                return Err(format!(
                    "E0202: privacy firewall blocked query with sensitive sort ordering [{}] (sorting by sensitive columns leaks ordering)",
                    tt.order_tags.elems().join(", ")
                ));
            }
            if !ret_lty.tags.is_subset(&untrusted) {
                return Err(format!(
                    "E0202: privacy firewall blocked query carrying outer sensitive taint [{}]",
                    ret_lty.tags.elems().join(", ")
                ));
            }

            let (total_rows, tv) = match &val {
                Val::Columnar(vm) => (
                    vm.total_rows(),
                    vm.slice_first(offset.saturating_add(limit)).to_table_val(),
                ),
                _ => {
                    let tv = val
                        .to_table_val()
                        .ok_or_else(|| "internal error: expected table result".to_string())?;
                    (tv.rows.len(), tv)
                }
            };
            let page = TableVal {
                cols: tv.cols,
                rows: tv.rows.into_iter().skip(offset).take(limit).collect(),
            };
            let mut safe_page = redact_table_for_output(&page, tt, &ret_lty.tags, &untrusted);
            let outer = tt.row_tags.union(&tt.order_tags).union(&ret_lty.tags);
            for (index, (static_col, runtime_col)) in tt.cols.iter().zip(&page.cols).enumerate() {
                let tags = static_col.tags.union(&runtime_col.tags).union(&outer);
                if tags == untrusted {
                    for row in &mut safe_page.rows {
                        if let Some(cell) = row.cells.get_mut(index) {
                            mask_untrusted_text(cell);
                        }
                    }
                }
            }
            let page_len = safe_page.rows.len();
            let page_rows =
                parse_json(&format_json_array_table(&safe_page)).map_err(|e| e.to_string())?;
            let cols: Vec<JsonValue> = tt
                .cols
                .iter()
                .map(|c| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::Str(c.name.clone())),
                        (
                            "type".to_string(),
                            JsonValue::Str(format_scalar_ty_name(&c.ty)),
                        ),
                        ("redacted".to_string(), JsonValue::Bool(!c.tags.is_empty())),
                        (
                            "tags".to_string(),
                            JsonValue::Array(
                                c.tags.elems().iter().cloned().map(JsonValue::Str).collect(),
                            ),
                        ),
                    ])
                })
                .collect();
            return Ok(JsonValue::Object(vec![
                ("kind".to_string(), JsonValue::Str("table".to_string())),
                (
                    "total_rows".to_string(),
                    JsonValue::Number(total_rows.to_string()),
                ),
                ("offset".to_string(), JsonValue::Number(offset.to_string())),
                ("limit".to_string(), JsonValue::Number(limit.to_string())),
                (
                    "has_more".to_string(),
                    JsonValue::Bool(offset.saturating_add(page_len) < total_rows),
                ),
                ("columns".to_string(), JsonValue::Array(cols)),
                ("rows".to_string(), page_rows),
            ]));
        }

        let untrusted_scalar = ret_lty.tags == untrusted
            && match &val {
                Val::Text(_) | Val::OptNone => true,
                Val::OptSome(cell) => matches!(cell.as_ref(), Val::Text(_)),
                _ => false,
            };
        if !ret_lty.tags.remove("untrusted").is_empty() || untrusted_scalar {
            let marker = match &val {
                Val::Text(text) if ret_lty.tags == untrusted => {
                    JsonValue::Str(untrusted_text_handle(text))
                }
                Val::OptSome(cell) if ret_lty.tags == untrusted => match cell.as_ref() {
                    Val::Text(text) => JsonValue::Str(untrusted_text_handle(text)),
                    _ => JsonValue::Str(redact_tags(&ret_lty.tags)),
                },
                Val::OptNone if ret_lty.tags == untrusted => JsonValue::Null,
                _ => JsonValue::Str(redact_tags(&ret_lty.tags)),
            };
            return Ok(JsonValue::Object(vec![
                ("kind".to_string(), JsonValue::Str("scalar".to_string())),
                (
                    "type".to_string(),
                    JsonValue::Str(format_lty_human(&ret_lty)),
                ),
                ("redacted".to_string(), JsonValue::Bool(true)),
                ("value".to_string(), marker),
            ]));
        }

        let formatting_tags = if matches!(ret_lty.ty, Ty::Chart(_) | Ty::Report(_) | Ty::Profile(_))
        {
            TagSet::empty()
        } else {
            mask_query_value(&mut val, &ret_lty.ty, &ret_lty.tags, &layouts)?;
            untrusted
        };
        let rendered = format_repl_value(&val, &ret_lty, &formatting_tags, &layouts);
        Ok(JsonValue::Object(vec![
            ("kind".to_string(), JsonValue::Str("scalar".to_string())),
            (
                "type".to_string(),
                JsonValue::Str(format_lty_human(&ret_lty)),
            ),
            ("redacted".to_string(), JsonValue::Bool(false)),
            ("value".to_string(), JsonValue::Str(rendered)),
        ]))
    }

    fn tool_list_metrics(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let path = self.confine_path(arg_str(args, "script")?)?;
        let (program, _) = crate::metric::load_metric_program(
            &path,
            self.cfg.policy.clone(),
            self.cfg.schema_lock.as_ref(),
            self.metric_policy_path.as_deref(),
            self.metric_lock_path.as_deref(),
        )?;
        let metrics = program
            .exec
            .metrics
            .iter()
            .map(crate::metric::metric_info)
            .collect();
        Ok(JsonValue::Object(vec![(
            "metrics".to_owned(),
            JsonValue::Array(metrics),
        )]))
    }

    fn tool_evaluate_metric(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let path = self.confine_path(arg_str(args, "script")?)?;
        let selector = arg_str(args, "metric")?;
        let signer = self
            .metric_signer
            .as_ref()
            .ok_or("evaluate_metric requires dana mcp --attest-key or --ephemeral-dev-key")?;
        let inputs = match obj_get(args, "inputs") {
            Some(value) => value.as_object().ok_or("metric inputs must be an object")?,
            None => &[],
        };
        let (program, hash) = crate::metric::load_metric_program(
            &path,
            self.cfg.policy.clone(),
            self.cfg.schema_lock.as_ref(),
            self.metric_policy_path.as_deref(),
            self.metric_lock_path.as_deref(),
        )?;
        let cfg = RunConfig {
            work_dir: Some(self.cfg.work_dir.clone()),
            confine_read_files: true,
            db_bindings: self.cfg.db_bindings.iter().cloned().collect(),
            schema_lock: self.cfg.schema_lock.clone(),
            ..RunConfig::default()
        };
        crate::metric::evaluate_metric(&program, selector, inputs, cfg, hash, Some(signer))
            .map(|(value, _)| value)
    }

    fn tool_explain_plan(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let pipeline = obj_get(args, "pipeline")
            .and_then(JsonValue::as_str)
            .unwrap_or("");
        let loaded = self.load_confined(spec)?;
        let lowered = self.compile_pipeline(&[InstantSource::rows(&loaded)], pipeline)?;
        let entry = lowered
            .exec
            .find_fun(INSTANT_ENTRY)
            .ok_or_else(|| format!("internal error: missing {INSTANT_ENTRY}"))?;
        let plan_text = match &entry.body {
            crate::runtime::ExecExpr::Rel(plan) => explain_exec_plan_with_pushdown_scoped(
                plan,
                &lowered.exec,
                "Db",
                SqlDialect::Sqlite,
                self.cfg.schema_lock.as_ref(),
                &HashMap::new(),
                &HashMap::new(),
            ),
            _ => format!(
                "scalar expression returning {}",
                format_lty_human(&entry.ret)
            ),
        };
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            (
                "return_type".to_string(),
                JsonValue::Str(format_lty_human(&entry.ret)),
            ),
            ("plan".to_string(), JsonValue::Str(plan_text)),
        ]))
    }

    fn tool_dry_run_script(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let raw_script = arg_str(args, "script")?;
        let script_path = self.confine_path(raw_script)?;
        let mut sm = SourceMap::new();
        let resolved = resolve_path(&script_path, self.cfg.policy.clone(), &mut sm)
            .map_err(|diags| join_diags(&diags, &sm))?;
        let checked = check_resolved_with_lock(&resolved, &sm, self.cfg.schema_lock.as_ref())
            .map_err(|diags| join_diags(&diags, &sm))?;
        let lowered = lower_program(checked).map_err(|d| render_diagnostic(&d, &sm))?;
        let run_cfg = RunConfig {
            work_dir: Some(self.cfg.work_dir.clone()),
            dry_run: true,
            confine_read_files: true,
            db_bindings: self.cfg.db_bindings.iter().cloned().collect(),
            schema_lock: self.cfg.schema_lock.clone(),
            ..RunConfig::default()
        };
        match run_exec_program_vm(&lowered.exec, &run_cfg, &VmConfig::default()) {
            RunResult::Ok {
                exit_code,
                stdout,
                stderr,
            } => Ok(JsonValue::Object(vec![
                ("dry_run".to_string(), JsonValue::Bool(true)),
                (
                    "exit_code".to_string(),
                    JsonValue::Number(exit_code.to_string()),
                ),
                (
                    "stdout".to_string(),
                    JsonValue::Array(stdout.into_iter().map(JsonValue::Str).collect()),
                ),
                (
                    "stderr".to_string(),
                    JsonValue::Array(stderr.into_iter().map(JsonValue::Str).collect()),
                ),
            ])),
            RunResult::Stopped { bug, .. } => Err(format!(
                "dry-run stopped ({:?}): {}",
                bug.kind,
                sanitize_err_msg(&bug.message)
            )),
            RunResult::Failed { message, .. } => {
                Err(format!("dry-run failed: {}", sanitize_err_msg(&message)))
            }
        }
    }

    fn tool_graduate_script(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let pipeline = obj_get(args, "pipeline")
            .and_then(JsonValue::as_str)
            .unwrap_or("");
        let out_name = obj_get(args, "name")
            .and_then(JsonValue::as_str)
            .unwrap_or("graduated_pipeline.dana");
        let mut loaded = self.load_confined(spec)?;
        loaded.spec = spec.trim().to_string();
        let script = graduate_pipeline(
            Path::new(out_name),
            vec![GraduateSource::from_loaded(ROWS, &loaded, None)?],
            pipeline,
            &self.cfg.work_dir,
            self.cfg.policy.as_ref(),
        )?;
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            ("script".to_string(), JsonValue::Str(script)),
        ]))
    }

    fn compile_pipeline(
        &self,
        sources: &[InstantSource<'_>],
        pipeline: &str,
    ) -> Result<LoweredProgram, String> {
        compile_instant(
            sources,
            pipeline,
            0..pipeline.len(),
            &self.cfg.work_dir,
            self.cfg.policy.as_ref(),
            self.cfg.schema_lock.as_ref(),
        )
    }

    fn eval_checked_pipeline(
        &self,
        loaded: &LoadedSource,
        pipeline: &str,
    ) -> Result<(Val, LTy, HashMap<String, crate::runtime::StructLayout>), String> {
        let sources = [InstantSource::rows(loaded)];
        let lowered = self.compile_pipeline(&sources, pipeline)?;
        let run_cfg = RunConfig {
            work_dir: Some(self.cfg.work_dir.clone()),
            dry_run: true,
            ..RunConfig::default()
        };
        match eval_instant(&lowered, &sources, &run_cfg) {
            EvalProgramResult::Ok { val, ret_lty, .. } => {
                Ok((*val, *ret_lty, lowered.exec.struct_layouts))
            }
            EvalProgramResult::Stopped { bug, .. } => Err(format!(
                "query stopped ({:?}): {}",
                bug.kind,
                sanitize_err_msg(&bug.message)
            )),
            EvalProgramResult::Failed { message, .. } => {
                Err(format!("query failed: {}", sanitize_err_msg(&message)))
            }
        }
    }
}

fn sanitize_err_msg(msg: &str) -> String {
    if msg.len() > 240 {
        format!("{}...", &msg[..240])
    } else {
        msg.to_string()
    }
}

fn join_diags(diags: &[crate::base::Diagnostic], sm: &SourceMap) -> String {
    diags
        .iter()
        .map(|d| render_diagnostic(d, sm))
        .collect::<Vec<_>>()
        .join("\n")
}

fn collect_data_files_rec(root: &Path, dir: &Path, out: &mut Vec<String>, depth: usize) {
    if depth > 4 || out.len() >= 200 {
        return;
    }
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_s = name.to_string_lossy();
        if path.is_dir() {
            if matches!(
                name_s.as_ref(),
                ".git" | "target" | "node_modules" | "vendor"
            ) || name_s.starts_with('.')
            {
                continue;
            }
            collect_data_files_rec(root, &path, out, depth + 1);
        } else if path.is_file() {
            let lower = name_s.to_ascii_lowercase();
            let is_data = [
                ".csv",
                ".tsv",
                ".jsonl",
                ".ndjson",
                ".parquet",
                ".xlsx",
                ".db",
                ".sqlite",
                ".sqlite3",
                ".csv.gz",
                ".csv.zst",
                ".jsonl.gz",
                ".jsonl.zst",
                ".dana",
            ]
            .iter()
            .any(|ext| lower.ends_with(ext));
            if is_data && let Ok(rel) = path.strip_prefix(root) {
                out.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
}

fn obj_get<'a>(entries: &'a [(String, JsonValue)], key: &str) -> Option<&'a JsonValue> {
    entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn arg_str<'a>(args: &'a [(String, JsonValue)], key: &str) -> Result<&'a str, String> {
    obj_get(args, key)
        .and_then(JsonValue::as_str)
        .ok_or_else(|| format!("missing required string argument `{key}`"))
}

fn arg_usize(args: &[(String, JsonValue)], key: &str) -> Option<usize> {
    obj_get(args, key).and_then(|v| match v {
        JsonValue::Number(s) => s.parse::<usize>().ok(),
        _ => None,
    })
}

fn jsonrpc_ok(id: JsonValue, result: JsonValue) -> JsonValue {
    JsonValue::Object(vec![
        ("jsonrpc".to_string(), JsonValue::Str("2.0".to_string())),
        ("id".to_string(), id),
        ("result".to_string(), result),
    ])
}

fn jsonrpc_error(id: JsonValue, code: i32, message: &str) -> JsonValue {
    JsonValue::Object(vec![
        ("jsonrpc".to_string(), JsonValue::Str("2.0".to_string())),
        ("id".to_string(), id),
        (
            "error".to_string(),
            JsonValue::Object(vec![
                ("code".to_string(), JsonValue::Number(code.to_string())),
                ("message".to_string(), JsonValue::Str(message.to_string())),
            ]),
        ),
    ])
}

fn tool_definitions() -> JsonValue {
    let tools = vec![
        tool_def(
            "list_sources",
            "List workspace data files, locked DB tables, and active privacy policy status.",
            &[],
        ),
        tool_def(
            "inspect_schema",
            "Infer schema, column types, nullability, and detected sensitivity tags for a data source.",
            &[("source", "string", true)],
        ),
        tool_def(
            "profile_table",
            "Compute a privacy-redacted statistical profile for a data source.",
            &[("source", "string", true)],
        ),
        tool_def(
            "query_dana",
            "Run a compiler-checked read-only Dana pipeline with automatic PII/FERPA/secret redaction and implicit-flow firewall. Each row is a JSON object: an Int or Float cell is a number, a Decimal cell is an exact string such as \"12.5\", and a Date or Timestamp cell is an ISO 8601 string.",
            &[
                ("source", "string", true),
                ("pipeline", "string", false),
                ("offset", "integer", false),
                ("limit", "integer", false),
            ],
        ),
        tool_def(
            "list_metrics",
            "List checked metric declarations, signatures, and version digests in a workspace script.",
            &[("script", "string", true)],
        ),
        tool_def(
            "evaluate_metric",
            "Evaluate a checked read-only metric and sign its value and input provenance.",
            &[
                ("script", "string", true),
                ("metric", "string", true),
                ("inputs", "object", false),
            ],
        ),
        tool_def(
            "explain_plan",
            "Explain the optimized query plan, SQL pushdown boundary, and sensitivity provenance.",
            &[("source", "string", true), ("pipeline", "string", false)],
        ),
        tool_def(
            "dry_run_script",
            "Execute a workspace .dana script strictly read-only in dry-run mode under dana.policy.",
            &[("script", "string", true)],
        ),
        tool_def(
            "graduate_script",
            "Generate a standalone canonically formatted .dana script from a source and pipeline.",
            &[
                ("source", "string", true),
                ("pipeline", "string", false),
                ("name", "string", false),
            ],
        ),
    ];
    JsonValue::Array(tools)
}

fn tool_def(name: &str, desc: &str, props: &[(&str, &str, bool)]) -> JsonValue {
    let prop_entries: Vec<(String, JsonValue)> = props
        .iter()
        .map(|(k, ty, _)| {
            (
                (*k).to_string(),
                JsonValue::Object(vec![(
                    "type".to_string(),
                    JsonValue::Str((*ty).to_string()),
                )]),
            )
        })
        .collect();
    let required: Vec<JsonValue> = props
        .iter()
        .filter(|(_, _, req)| *req)
        .map(|(k, _, _)| JsonValue::Str((*k).to_string()))
        .collect();
    JsonValue::Object(vec![
        ("name".to_string(), JsonValue::Str(name.to_string())),
        ("description".to_string(), JsonValue::Str(desc.to_string())),
        (
            "inputSchema".to_string(),
            JsonValue::Object(vec![
                ("type".to_string(), JsonValue::Str("object".to_string())),
                ("properties".to_string(), JsonValue::Object(prop_entries)),
                ("required".to_string(), JsonValue::Array(required)),
            ]),
        ),
    ])
}

/// Run the stdio MCP server on process `stdin`/`stdout`.
///
/// # Errors
/// Returns an I/O error if stdio transport fails.
pub fn run_mcp_stdio(cfg: McpConfig) -> io::Result<()> {
    run_mcp_stdio_signed(cfg, None, None, None)
}

pub(crate) fn run_mcp_stdio_signed(
    cfg: McpConfig,
    metric_signer: Option<crate::ffi::crypto::Ed25519Keypair>,
    metric_policy_path: Option<PathBuf>,
    metric_lock_path: Option<PathBuf>,
) -> io::Result<()> {
    let server = McpServer {
        cfg,
        metric_signer,
        metric_policy_path,
        metric_lock_path,
    };
    let stdin = io::stdin();
    let stdout = io::stdout();
    server.serve_io(stdin.lock(), &mut stdout.lock())
}

#[cfg(test)]
mod firewall_tests {
    use super::*;

    #[test]
    fn nested_dynamic_and_text_values_are_sanitized() {
        let integrity = TagSet::singleton("untrusted");
        let inner = Ty::Tuple(vec![
            LTy::public(Ty::DynamicTable(integrity.clone())),
            LTy::public(Ty::List(Box::new(LTy::new(
                Ty::Option(Box::new(Ty::Text)),
                integrity.clone(),
            )))),
        ]);
        let raw = Val::Text("quarantined text".into());
        let mut value = Val::Tuple(vec![
            Val::DynTable {
                headers: vec!["quarantined header".into()],
                rows: vec![vec![raw.clone()]],
            },
            Val::List(vec![Val::OptSome(Box::new(raw))]),
        ]);
        let layouts = HashMap::new();
        mask_query_value(&mut value, &inner, &TagSet::empty(), &layouts)
            .expect("mask nested output");
        let shown = format_repl_value(&value, &LTy::public(inner.clone()), &integrity, &layouts);
        assert_eq!(shown.matches("[UNTRUSTED_TEXT:sha256:").count(), 3);
        assert!(!shown.contains("quarantined"));
        let mut sensitive = Val::DynTable {
            headers: vec!["sensitive heading".into()],
            rows: vec![vec![Val::Int(1.into())]],
        };
        let tags = TagSet::singleton("pii");
        let ty = Ty::DynamicTable(tags.clone());
        let shown = format_repl_value(
            &sensitive,
            &LTy::public(ty.clone()),
            &TagSet::empty(),
            &layouts,
        );
        assert!(shown.contains("col_1"));
        assert!(!shown.contains("sensitive heading"));
        assert!(mask_query_value(&mut sensitive, &ty, &TagSet::empty(), &layouts).is_err());
    }
}
