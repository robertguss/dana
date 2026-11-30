//! Zero-crate built-in MCP (Model Context Protocol) privacy-firewall server (`dana mcp`).
//!
//! Speaks JSON-RPC 2.0 over newline-delimited stdio (`stdin` -> `stdout`), keeping `stdout`
//! strictly for protocol frames. Every tool enforces path confinement, `dana.policy`,
//! `schema.lock`, and Dana's full privacy lattice so zero raw sensitive values or implicit
//! filter/sort/group side-channels leak to AI agents.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Component, Path, PathBuf};

use crate::base::{SourceMap, render_diagnostic};
use crate::check::{check_resolved_with_lock, resolve_module_in_dir, resolve_path};
use crate::cli::query::{generate_graduated_query_script, redact_table_for_output};
use crate::core::syntax::{BUILT_IN_TAGS, LTy, Policy, TableTy, TagSet, Ty};
use crate::db::SqlDialect;
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::glob::{
    InstantLoadOpts, LoadedSource, load_instant_source, split_db_table_spec,
};
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::lower::lower_program;
use crate::oracle::value::{TableVal, Val, redact_tags, render_decimal, render_public_val};
use crate::plan::explain_exec_plan_with_pushdown_scoped;
use crate::repl::{format_lty_human, format_repl_value, render_table_ty_as_schema};
use crate::runtime::{EvalProgramResult, RunConfig, RunResult};
use crate::stats::profile::{format_scalar_ty_name, profile_table, render_profile_terminal};
use crate::syntax::parse_module;
use crate::vm::{VmConfig, eval_exec_entry_vm, run_exec_program_vm};

const MAX_PAGE_LIMIT: usize = 100;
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
}

impl McpServer {
    #[must_use]
    pub fn new(cfg: McpConfig) -> Self {
        Self { cfg }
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
                            JsonValue::Str(format!("dana://db/{label}")),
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
        let source = uri
            .strip_prefix("dana://file/")
            .ok_or_else(|| format!("unsupported resource uri `{uri}`"))?;
        let schema_json = self
            .tool_inspect_schema(&[("source".to_string(), JsonValue::Str(source.to_string()))])?;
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
                    JsonValue::Str(to_json_compact(&schema_json)),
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
        load_instant_source(&confined, &self.cfg.work_dir, &InstantLoadOpts::default())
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
                JsonValue::Object(vec![
                    ("name".to_string(), JsonValue::Str(c.name.clone())),
                    (
                        "type".to_string(),
                        JsonValue::Str(format_scalar_ty_name(&c.ty.to_scalar_ty(c.nullable))),
                    ),
                    ("nullable".to_string(), JsonValue::Bool(c.nullable)),
                    (
                        "tags".to_string(),
                        JsonValue::Array(c.tags.iter().cloned().map(JsonValue::Str).collect()),
                    ),
                ])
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
                JsonValue::Number(loaded.table.rows.len().to_string()),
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
        let prof = profile_table(&loaded.table, &TagSet::empty(), &col_tags);
        let rendered = render_profile_terminal(&prof);
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            (
                "row_count".to_string(),
                JsonValue::Number(loaded.table.rows.len().to_string()),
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

        let loaded = self.load_confined(spec)?;
        let (val, ret_lty, layouts) = self.eval_checked_pipeline(&loaded, pipeline)?;

        // IRON-CLAD PRIVACY FIREWALL: block implicit filter/order/group side channels.
        if let Ty::Table(ref tt) = ret_lty.ty {
            if !tt.row_tags.is_empty() {
                return Err(format!(
                    "E0202: privacy firewall blocked query with row-level sensitive taint [{}] (filter/group on sensitive data requires `suppress_small_groups` or removing sensitive predicates)",
                    tt.row_tags.elems().join(", ")
                ));
            }
            if !tt.order_tags.is_empty() {
                return Err(format!(
                    "E0202: privacy firewall blocked query with sensitive sort ordering [{}] (sorting by sensitive columns leaks ordering)",
                    tt.order_tags.elems().join(", ")
                ));
            }
            if !ret_lty.tags.is_empty() {
                return Err(format!(
                    "E0202: privacy firewall blocked query carrying outer sensitive taint [{}]",
                    ret_lty.tags.elems().join(", ")
                ));
            }

            let tv = val
                .to_table_val()
                .ok_or_else(|| "internal error: expected table result".to_string())?;
            let safe_tv = redact_table_for_output(&tv, tt, &ret_lty.tags, &TagSet::empty());
            let total_rows = safe_tv.rows.len();
            let page_rows: Vec<JsonValue> = safe_tv
                .rows
                .iter()
                .skip(offset)
                .take(limit)
                .map(|r| table_row_to_json(&safe_tv, r))
                .collect();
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
                    JsonValue::Bool(offset.saturating_add(page_rows.len()) < total_rows),
                ),
                ("columns".to_string(), JsonValue::Array(cols)),
                ("rows".to_string(), JsonValue::Array(page_rows)),
            ]));
        }

        if !ret_lty.tags.is_empty() {
            let marker = redact_tags(&ret_lty.tags);
            return Ok(JsonValue::Object(vec![
                ("kind".to_string(), JsonValue::Str("scalar".to_string())),
                (
                    "type".to_string(),
                    JsonValue::Str(format_lty_human(&ret_lty)),
                ),
                ("redacted".to_string(), JsonValue::Bool(true)),
                ("value".to_string(), JsonValue::Str(marker)),
            ]));
        }

        let rendered = format_repl_value(&val, &ret_lty, &TagSet::empty(), &layouts);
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

    fn tool_explain_plan(&self, args: &[(String, JsonValue)]) -> Result<JsonValue, String> {
        let spec = arg_str(args, "source")?;
        let pipeline = obj_get(args, "pipeline")
            .and_then(JsonValue::as_str)
            .unwrap_or("");
        let loaded = self.load_confined(spec)?;
        let (module_src, _) = build_query_module(&loaded, pipeline);
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<dana-mcp-explain>".to_string(), module_src.clone());
        let parsed = parse_module(fid, &module_src).map_err(|d| render_diagnostic(&d, &sm))?;
        let resolved = resolve_module_in_dir(
            fid,
            parsed,
            Some(&self.cfg.work_dir),
            self.cfg.policy.clone(),
            &mut sm,
        )
        .map_err(|diags| join_diags(&diags, &sm))?;
        let checked = check_resolved_with_lock(&resolved, &sm, self.cfg.schema_lock.as_ref())
            .map_err(|diags| join_diags(&diags, &sm))?;
        let lowered = lower_program(checked).map_err(|d| render_diagnostic(&d, &sm))?;
        let entry = lowered
            .exec
            .find_fun("__mcp_entry")
            .ok_or_else(|| "internal error: missing __mcp_entry".to_string())?;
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
        let loaded = self.load_confined(spec)?;
        let script = generate_graduated_query_script(&loaded, pipeline, Path::new(out_name));
        Ok(JsonValue::Object(vec![
            ("source".to_string(), JsonValue::Str(spec.to_string())),
            ("script".to_string(), JsonValue::Str(script)),
        ]))
    }

    fn eval_checked_pipeline(
        &self,
        loaded: &LoadedSource,
        pipeline: &str,
    ) -> Result<(Val, LTy, HashMap<String, crate::runtime::StructLayout>), String> {
        let (module_src, _) = build_query_module(loaded, pipeline);
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<dana-mcp>".to_string(), module_src.clone());
        let parsed = parse_module(fid, &module_src).map_err(|d| render_diagnostic(&d, &sm))?;
        let resolved = resolve_module_in_dir(
            fid,
            parsed,
            Some(&self.cfg.work_dir),
            self.cfg.policy.clone(),
            &mut sm,
        )
        .map_err(|diags| join_diags(&diags, &sm))?;
        let checked = check_resolved_with_lock(&resolved, &sm, self.cfg.schema_lock.as_ref())
            .map_err(|diags| join_diags(&diags, &sm))?;
        let lowered = lower_program(checked).map_err(|d| render_diagnostic(&d, &sm))?;
        let prebound = vec![("rows".to_string(), Val::Table(loaded.table.clone()))];
        let run_cfg = RunConfig {
            work_dir: Some(self.cfg.work_dir.clone()),
            dry_run: true,
            ..RunConfig::default()
        };
        match eval_exec_entry_vm(
            &lowered.exec,
            "__mcp_entry",
            &prebound,
            &run_cfg,
            &VmConfig::default(),
        ) {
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

fn build_query_module(loaded: &LoadedSource, pipeline: &str) -> (String, String) {
    let tt = TableTy {
        cols: loaded.table.cols.clone(),
        ..TableTy::default()
    };
    let schema_src = render_table_ty_as_schema(&loaded.schema_name, &tt);
    let trimmed = pipeline.trim();
    let body_expr = if trimmed.is_empty() {
        "rows".to_string()
    } else if trimmed.starts_with("|>") {
        format!("rows {trimmed}")
    } else if trimmed.starts_with("rows") || trimmed.starts_with("(rows") {
        trimmed.to_string()
    } else {
        format!("rows |> {trimmed}")
    };

    let mut module_src = String::new();
    module_src.push_str("module DanaMcp\nuse Stats\n\n");
    let mut custom_tags = Vec::new();
    for c in &tt.cols {
        for t in c.tags.elems() {
            if !BUILT_IN_TAGS.contains(&t.as_str()) && !custom_tags.contains(t) {
                custom_tags.push(t.clone());
            }
        }
    }
    for t in &custom_tags {
        let _ = writeln!(module_src, "tag {t}");
    }
    module_src.push_str(&schema_src);
    module_src.push('\n');
    let _ = writeln!(
        module_src,
        "fn __mcp_entry(rows: Table({}))\n  {body_expr}\nend",
        loaded.schema_name
    );
    (module_src, body_expr)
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

fn table_row_to_json(tv: &TableVal, row: &crate::oracle::value::TableRow) -> JsonValue {
    let pairs = tv
        .cols
        .iter()
        .enumerate()
        .map(|(ci, c)| {
            let v = row.cells.get(ci).map_or(JsonValue::Null, val_to_json);
            (c.name.clone(), v)
        })
        .collect();
    JsonValue::Object(pairs)
}

fn val_to_json(v: &Val) -> JsonValue {
    match v {
        Val::OptNone | Val::Unit => JsonValue::Null,
        Val::OptSome(inner) => val_to_json(inner),
        Val::Bool(b) => JsonValue::Bool(*b),
        Val::Int(n) => JsonValue::Number(n.to_string()),
        Val::Decimal(d) => JsonValue::Number(render_decimal(d)),
        Val::Float(f) => {
            let x = f.to_f64();
            if x.is_finite() {
                JsonValue::Number(x.to_string())
            } else {
                JsonValue::Null
            }
        }
        Val::Text(s) => JsonValue::Str(s.clone()),
        other => JsonValue::Str(render_public_val(other)),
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
            "Run a compiler-checked read-only Dana pipeline with automatic PII/FERPA/secret redaction and implicit-flow firewall.",
            &[
                ("source", "string", true),
                ("pipeline", "string", false),
                ("offset", "integer", false),
                ("limit", "integer", false),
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
    let server = McpServer::new(cfg);
    let stdin = io::stdin();
    let stdout = io::stdout();
    server.serve_io(stdin.lock(), &mut stdout.lock())
}
