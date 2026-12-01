//! Zero-crate JSON-RPC 2.0 Language Server Protocol implementation (`dana lsp`).
//!
//! Speaks standard Content-Length framed LSP over stdio with live compiler diagnostics,
//! UTF-16-safe hover (schema & sensitivity tags), compiler-backed SQL/VM pushdown & privacy
//! inlay hints on `|>` lines, pipeline-scoped `.column` & verb completion, workspace-edit
//! quick-fix code actions (`E0201`/`E0202`), and CodeLens.

use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use crate::base::{Diagnostic, FileId, LineCol, SourceMap};
use crate::check::{CheckedProgram, check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::{AggKind, ColSpec, Policy, ScalarTy, TableTy, TagSet, Ty};
use crate::db::SqlDialect;
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::plan::{
    SplitPlan, exec_plan_db_names, infer_exec_plan_schema, split_exec_plan_pushdown,
};
use crate::runtime::ir::{ExecExpr, ExecFun, ExecPlan, ExecProgram};
use crate::syntax::{Module, TopItem, TypeArg, TypeKind, parse_module};

const MAX_LSP_CONTENT_LENGTH: usize = 16 * 1024 * 1024;

#[derive(Clone, Debug)]
pub struct LspConfig {
    pub work_dir: PathBuf,
    pub policy: Option<Policy>,
    pub schema_lock: Option<SchemaLockFile>,
}

impl Default for LspConfig {
    fn default() -> Self {
        Self {
            work_dir: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            policy: None,
            schema_lock: None,
        }
    }
}

#[derive(Debug)]
struct OpenDoc {
    text: String,
    fid: FileId,
    sm: SourceMap,
    parsed: Option<Module>,
    checked: Option<CheckedProgram>,
    last_valid_parsed: Option<Module>,
    last_valid_checked: Option<CheckedProgram>,
    diags: Vec<(Diagnostic, SourceMap)>,
}

#[derive(Debug)]
pub struct LspServer {
    cfg: LspConfig,
    docs: HashMap<String, OpenDoc>,
    shutdown_requested: bool,
}

impl LspServer {
    #[must_use]
    pub fn new(cfg: LspConfig) -> Self {
        Self {
            cfg,
            docs: HashMap::new(),
            shutdown_requested: false,
        }
    }

    /// Run Content-Length framed LSP over arbitrary `BufRead`/`Write` streams.
    ///
    /// # Errors
    /// Returns an I/O error if reading or writing fails, or if framing exceeds limits.
    pub fn serve_io<R: BufRead, W: Write>(&mut self, mut reader: R, out: &mut W) -> io::Result<()> {
        while let Some(body) = read_lsp_frame(&mut reader)? {
            let responses = self.handle_message(&body);
            for msg in responses {
                write_lsp_frame(out, &to_json_compact(&msg))?;
            }
            if self.shutdown_requested && body.contains("\"exit\"") {
                break;
            }
        }
        Ok(())
    }

    /// Handle one JSON-RPC message and return zero or more outgoing JSON-RPC messages
    /// (responses and/or `textDocument/publishDiagnostics` notifications).
    pub fn handle_message(&mut self, raw: &str) -> Vec<JsonValue> {
        let Ok(val) = parse_json(raw) else {
            return Vec::new();
        };
        let Some(method) = val.get("method").and_then(JsonValue::as_str) else {
            return Vec::new();
        };
        let id = val.get("id").cloned();
        let params = val.get("params");

        match method {
            "initialize" => {
                let res = JsonValue::Object(vec![
                    (
                        "capabilities".to_string(),
                        JsonValue::Object(vec![
                            (
                                "textDocumentSync".to_string(),
                                JsonValue::Number("1".to_string()),
                            ),
                            ("hoverProvider".to_string(), JsonValue::Bool(true)),
                            (
                                "completionProvider".to_string(),
                                JsonValue::Object(vec![(
                                    "triggerCharacters".to_string(),
                                    JsonValue::Array(vec![
                                        JsonValue::Str(".".to_string()),
                                        JsonValue::Str(">".to_string()),
                                    ]),
                                )]),
                            ),
                            ("inlayHintProvider".to_string(), JsonValue::Bool(true)),
                            ("codeActionProvider".to_string(), JsonValue::Bool(true)),
                            (
                                "codeLensProvider".to_string(),
                                JsonValue::Object(vec![(
                                    "resolveProvider".to_string(),
                                    JsonValue::Bool(false),
                                )]),
                            ),
                        ]),
                    ),
                    (
                        "serverInfo".to_string(),
                        JsonValue::Object(vec![
                            ("name".to_string(), JsonValue::Str("dana-lsp".to_string())),
                            (
                                "version".to_string(),
                                JsonValue::Str(env!("CARGO_PKG_VERSION").to_string()),
                            ),
                        ]),
                    ),
                ]);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            "initialized" => Vec::new(),
            "shutdown" => {
                self.shutdown_requested = true;
                id.map(|i| jsonrpc_ok(i, JsonValue::Null))
                    .into_iter()
                    .collect()
            }
            "exit" => {
                self.shutdown_requested = true;
                Vec::new()
            }
            "textDocument/didOpen" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(JsonValue::as_str),
                        td.get("text").and_then(JsonValue::as_str),
                    )
                {
                    let notif = self.update_document(uri, text);
                    return vec![notif];
                }
                Vec::new()
            }
            "textDocument/didChange" => {
                if let Some(p) = params
                    && let Some(uri) = p
                        .get("textDocument")
                        .and_then(|td| td.get("uri"))
                        .and_then(JsonValue::as_str)
                    && let Some(JsonValue::Array(changes)) = p.get("contentChanges")
                    && let Some(last) = changes.last()
                    && let Some(text) = last.get("text").and_then(JsonValue::as_str)
                {
                    let notif = self.update_document(uri, text);
                    return vec![notif];
                }
                Vec::new()
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(JsonValue::as_str)
                {
                    self.docs.remove(uri);
                }
                Vec::new()
            }
            "textDocument/hover" => {
                let res = self.handle_hover(params);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            "textDocument/completion" => {
                let res = self.handle_completion(params);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            "textDocument/inlayHint" => {
                let res = self.handle_inlay_hints(params);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            "textDocument/codeAction" => {
                let res = self.handle_code_actions(params);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            "textDocument/codeLens" => {
                let res = self.handle_code_lens(params);
                id.map(|i| jsonrpc_ok(i, res)).into_iter().collect()
            }
            _ => id
                .map(|i| jsonrpc_ok(i, JsonValue::Null))
                .into_iter()
                .collect(),
        }
    }

    fn update_document(&mut self, uri: &str, text: &str) -> JsonValue {
        let mut sm = SourceMap::new();
        let fid = sm.add_file(uri.to_string(), text.to_string());
        let mut collected: Vec<(Diagnostic, SourceMap)> = Vec::new();
        let mut checked_out: Option<CheckedProgram> = None;
        let parsed = match parse_module(fid, text) {
            Ok(m) => {
                let cloned = m.clone();
                let dir = uri_to_dir(uri).unwrap_or_else(|| self.cfg.work_dir.clone());
                match resolve_module_in_dir(fid, m, Some(&dir), self.cfg.policy.clone(), &mut sm) {
                    Ok(resolved) => {
                        match check_resolved_with_lock(
                            &resolved,
                            &sm,
                            self.cfg.schema_lock.as_ref(),
                        ) {
                            Ok(checked) => {
                                for w in &checked.warnings {
                                    collected.push((w.clone(), sm.clone()));
                                }
                                checked_out = Some(checked);
                            }
                            Err(ds) => {
                                for d in ds {
                                    collected.push((d, sm.clone()));
                                }
                            }
                        }
                    }
                    Err(ds) => {
                        for d in ds {
                            collected.push((d, sm.clone()));
                        }
                    }
                }
                Some(cloned)
            }
            Err(d) => {
                collected.push((d, sm.clone()));
                None
            }
        };

        let lsp_diags: Vec<JsonValue> = collected.iter().map(|(d, s)| diag_to_lsp(d, s)).collect();
        let prev = self.docs.get(uri);
        let last_valid_parsed = parsed
            .clone()
            .or_else(|| prev.and_then(|p| p.last_valid_parsed.clone()));
        let last_valid_checked = checked_out
            .clone()
            .or_else(|| prev.and_then(|p| p.last_valid_checked.clone()));

        self.docs.insert(
            uri.to_string(),
            OpenDoc {
                text: text.to_string(),
                fid,
                sm,
                parsed,
                checked: checked_out,
                last_valid_parsed,
                last_valid_checked,
                diags: collected,
            },
        );

        JsonValue::Object(vec![
            ("jsonrpc".to_string(), JsonValue::Str("2.0".to_string())),
            (
                "method".to_string(),
                JsonValue::Str("textDocument/publishDiagnostics".to_string()),
            ),
            (
                "params".to_string(),
                JsonValue::Object(vec![
                    ("uri".to_string(), JsonValue::Str(uri.to_string())),
                    ("diagnostics".to_string(), JsonValue::Array(lsp_diags)),
                ]),
            ),
        ])
    }

    fn handle_hover(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some((uri, line, col)) = extract_doc_pos(params) else {
            return JsonValue::Null;
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Null;
        };
        let word = word_at_position(&doc.text, line, col);
        if word.is_empty() {
            return JsonValue::Null;
        }
        let clean = word.trim_start_matches('.');
        if let Some(ref m) = doc.parsed {
            for item in &m.items {
                match item {
                    TopItem::Schema(s) => {
                        if s.name.name == clean {
                            let fields: Vec<String> = s
                                .fields
                                .iter()
                                .map(|f| {
                                    if f.tags.is_empty() {
                                        format!("  {}", f.name.name)
                                    } else {
                                        let ts: Vec<&str> =
                                            f.tags.iter().map(|t| t.name.as_str()).collect();
                                        format!("  {} [{}]", f.name.name, ts.join(", "))
                                    }
                                })
                                .collect();
                            let md = format!(
                                "```dana\nschema {}\n{}\nend\n```",
                                s.name.name,
                                fields.join("\n")
                            );
                            return hover_markdown(&md);
                        }
                        for f in &s.fields {
                            if f.name.name == clean {
                                let tags = if f.tags.is_empty() {
                                    "public".to_string()
                                } else {
                                    let ts: Vec<&str> =
                                        f.tags.iter().map(|t| t.name.as_str()).collect();
                                    format!("[{}]", ts.join(", "))
                                };
                                let md = format!(
                                    "`{}.{}` — sensitivity: `{tags}`",
                                    s.name.name, f.name.name
                                );
                                return hover_markdown(&md);
                            }
                        }
                    }
                    TopItem::Fn(f) if f.name.name == clean => {
                        let ps: Vec<&str> = f.params.iter().map(|p| p.name.name.as_str()).collect();
                        let md = format!("`fn {}({})`", f.name.name, ps.join(", "));
                        return hover_markdown(&md);
                    }
                    _ => {}
                }
            }
        }
        JsonValue::Null
    }

    fn handle_completion(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some((uri, line, col)) = extract_doc_pos(params) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Array(Vec::new());
        };
        let line_text = doc.text.lines().nth(line).unwrap_or("");
        let byte_idx = utf16_col_to_byte_idx(line_text, col);
        let prefix = &line_text[..byte_idx];

        let mut items = Vec::new();
        let mut seen = HashSet::new();

        if extract_dot_completion_prefix(prefix).is_some() {
            if let Some(active_table) =
                resolve_active_pipeline_table(doc, line, self.cfg.schema_lock.as_ref())
            {
                for c in &active_table.cols {
                    let label = format!(".{}", c.name);
                    if seen.insert(label.clone()) {
                        let detail = format_col_detail(c);
                        items.push(completion_item(&label, &detail, 5));
                    }
                }
                return JsonValue::Array(items);
            }

            if let Some(m) = doc.parsed.as_ref().or(doc.last_valid_parsed.as_ref()) {
                for item in &m.items {
                    if let TopItem::Schema(s) = item {
                        for f in &s.fields {
                            let label = format!(".{}", f.name.name);
                            if seen.insert(label.clone()) {
                                let detail = if f.tags.is_empty() {
                                    s.name.name.clone()
                                } else {
                                    let ts: Vec<&str> =
                                        f.tags.iter().map(|t| t.name.as_str()).collect();
                                    format!("{} [{}]", s.name.name, ts.join(", "))
                                };
                                items.push(completion_item(&label, &detail, 5));
                            }
                        }
                    }
                }
            }
            if let Some(ref lock) = self.cfg.schema_lock {
                for db in &lock.dbs {
                    for tbl in &db.tables {
                        for c in &tbl.cols {
                            let label = format!(".{}", c.name);
                            if seen.insert(label.clone()) {
                                items.push(completion_item(&label, &tbl.name, 5));
                            }
                        }
                    }
                }
            }
        } else {
            for verb in [
                "where",
                "select",
                "drop",
                "rename",
                "derive",
                "sort_by",
                "sort_desc",
                "limit",
                "group_by",
                "summarize",
                "join_one",
                "join_many_to_one",
                "suppress_small_groups",
                "suppress_small_cells",
                "pseudonymize",
                "redact",
            ] {
                items.push(completion_item(verb, "Dana pipeline verb", 3));
            }
        }
        JsonValue::Array(items)
    }

    fn handle_inlay_hints(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Array(Vec::new());
        };

        let semantic_labels =
            doc.checked
                .as_ref()
                .zip(doc.parsed.as_ref())
                .map(|(checked, module)| {
                    compute_semantic_inlay_labels(
                        doc,
                        module,
                        checked,
                        self.cfg.schema_lock.as_ref(),
                    )
                });

        let mut hints = Vec::new();
        for (line_idx, line) in doc.text.lines().enumerate() {
            let trimmed = line.trim();
            if !trimmed.starts_with("|>") {
                continue;
            }
            let label = semantic_labels
                .as_ref()
                .and_then(|m| m.get(&line_idx).cloned())
                .unwrap_or_else(|| syntax_fallback_inlay_label(trimmed));
            let end_u16 = line.encode_utf16().count();
            hints.push(JsonValue::Object(vec![
                (
                    "position".to_string(),
                    JsonValue::Object(vec![
                        ("line".to_string(), JsonValue::Number(line_idx.to_string())),
                        (
                            "character".to_string(),
                            JsonValue::Number(end_u16.to_string()),
                        ),
                    ]),
                ),
                ("label".to_string(), JsonValue::Str(format!("  {label}"))),
                ("kind".to_string(), JsonValue::Number("1".to_string())),
            ]));
        }
        JsonValue::Array(hints)
    }

    fn handle_code_actions(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Array(Vec::new());
        };
        let mut actions = Vec::new();
        for (d, sm) in &doc.diags {
            let code = d.code().as_str();
            let (_sl, _sc, el, ec) = diag_range_utf16(d, sm);
            let target_line = doc.text.lines().nth(el).unwrap_or("");
            let line_end_u16 = target_line.encode_utf16().count();
            let indent: String = target_line
                .chars()
                .take_while(|c| c.is_whitespace())
                .collect();

            if code == "E0202" {
                let new_text = if target_line.trim_start().starts_with("|>") {
                    format!("\n{indent}|> suppress_small_groups(min: 5)")
                } else {
                    format!("\n{indent}  |> suppress_small_groups(min: 5)")
                };
                actions.push(make_quickfix_action(
                    "Add `|> suppress_small_groups(min: 5)` to clear sensitive tags",
                    uri,
                    el,
                    line_end_u16,
                    el,
                    line_end_u16,
                    &new_text,
                ));
            } else if code == "E0201" {
                actions.push(make_quickfix_action(
                    "Handle optional value with `?? default`",
                    uri,
                    el,
                    ec,
                    el,
                    ec,
                    " ?? default",
                ));
            }
        }
        JsonValue::Array(actions)
    }

    fn handle_code_lens(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Array(Vec::new());
        };
        let mut lenses = Vec::new();
        for (line_idx, line) in doc.text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("test \"") {
                lenses.push(make_code_lens(line_idx, "▶ Run test", "dana.runTest", uri));
            } else if trimmed == "examples" {
                lenses.push(make_code_lens(
                    line_idx,
                    "▶ Run examples",
                    "dana.runExamples",
                    uri,
                ));
            }
        }
        JsonValue::Array(lenses)
    }
}

fn syntax_fallback_inlay_label(trimmed: &str) -> String {
    let engine = if trimmed.contains("where(")
        || trimmed.contains("select(")
        || trimmed.contains("group_by(")
        || trimmed.contains("summarize(")
        || trimmed.contains("sort_by(")
        || trimmed.contains("sort_desc(")
        || trimmed.contains("limit(")
    {
        "⚡ SQL-eligible"
    } else {
        "⚙ VM"
    };
    let privacy = if trimmed.contains("suppress_small_")
        || trimmed.contains("pseudonymize(")
        || trimmed.contains("redact(")
    {
        " | declassifies"
    } else {
        ""
    };
    format!("{engine}{privacy}")
}

fn compute_semantic_inlay_labels(
    doc: &OpenDoc,
    module: &Module,
    checked: &CheckedProgram,
    lock: Option<&SchemaLockFile>,
) -> HashMap<usize, String> {
    let mut out = HashMap::new();
    let lines: Vec<&str> = doc.text.lines().collect();
    let Some(sf) = doc.sm.file(doc.fid) else {
        return out;
    };

    for item in &module.items {
        let TopItem::Fn(func) = item else {
            continue;
        };
        let start_line = sf.line_col(func.span.start).line.saturating_sub(1) as usize;
        let end_line = sf.line_col(func.span.end).line.saturating_sub(1) as usize;
        let Some(exec_fun) = checked
            .exec
            .funs
            .iter()
            .find(|ef| ef.name == func.name.name)
        else {
            continue;
        };

        let mut stages = Vec::new();
        collect_exec_fun_stages(exec_fun, &mut stages);
        let mut stage_cursor = 0usize;

        for (li, line) in lines
            .iter()
            .enumerate()
            .take(end_line.saturating_add(1).min(lines.len()))
            .skip(start_line)
        {
            let trimmed = line.trim();
            let Some(verb) = extract_pipe_verb(trimmed) else {
                continue;
            };
            while stage_cursor < stages.len() && !stage_matches_verb(stages[stage_cursor], verb) {
                stage_cursor += 1;
            }
            if let Some(&stage_plan) = stages.get(stage_cursor) {
                stage_cursor += 1;
                out.insert(li, render_stage_inlay(stage_plan, &checked.exec, lock));
            }
        }
    }
    out
}

fn collect_exec_fun_stages<'a>(fun: &'a ExecFun, out: &mut Vec<&'a ExecPlan>) {
    collect_expr_stages(&fun.body, out);
}

fn collect_expr_stages<'a>(expr: &'a ExecExpr, out: &mut Vec<&'a ExecPlan>) {
    match expr {
        ExecExpr::LetE { bound, body, .. } => {
            collect_expr_stages(bound, out);
            collect_expr_stages(body, out);
        }
        ExecExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            collect_expr_stages(cond, out);
            collect_expr_stages(then_br, out);
            collect_expr_stages(else_br, out);
        }
        ExecExpr::CaseE { scrut, arms } => {
            collect_expr_stages(scrut, out);
            for a in arms {
                collect_expr_stages(&a.body, out);
            }
        }
        ExecExpr::Lam { body, .. } => collect_expr_stages(body, out),
        ExecExpr::App { fn_expr, args } => {
            collect_expr_stages(fn_expr, out);
            for a in args {
                collect_expr_stages(a, out);
            }
        }
        ExecExpr::Call { args, .. }
        | ExecExpr::Tuple(args)
        | ExecExpr::Ctor { args, .. }
        | ExecExpr::Prim { args, .. }
        | ExecExpr::Host { args, .. } => {
            for a in args {
                collect_expr_stages(a, out);
            }
        }
        ExecExpr::Join { rhs, body, .. } => {
            collect_expr_stages(rhs, out);
            collect_expr_stages(body, out);
        }
        ExecExpr::ForLoop {
            iter_expr,
            body,
            after,
            ..
        } => {
            collect_expr_stages(iter_expr, out);
            collect_expr_stages(body, out);
            collect_expr_stages(after, out);
        }
        ExecExpr::WhileLoop {
            cond, body, after, ..
        } => {
            collect_expr_stages(cond, out);
            collect_expr_stages(body, out);
            collect_expr_stages(after, out);
        }
        ExecExpr::Proj { tup, .. } => collect_expr_stages(tup, out),
        ExecExpr::Assert { cond, .. } => collect_expr_stages(cond, out),
        ExecExpr::Fail(inner) => collect_expr_stages(inner, out),
        ExecExpr::Stop {
            detail: Some(inner),
            ..
        } => collect_expr_stages(inner, out),
        ExecExpr::Rel(plan) => collect_plan_chain(plan, out),
        ExecExpr::Lit(_)
        | ExecExpr::Var(_)
        | ExecExpr::ConstRef(_)
        | ExecExpr::Jump { .. }
        | ExecExpr::TableLit { .. }
        | ExecExpr::CheckPromise { .. }
        | ExecExpr::Stop { detail: None, .. } => {}
    }
}

fn collect_plan_chain<'a>(plan: &'a ExecPlan, out: &mut Vec<&'a ExecPlan>) {
    match plan {
        ExecPlan::SourceDB { cap, .. } => {
            collect_expr_stages(cap, out);
        }
        ExecPlan::SourceExpr(expr) => {
            collect_expr_stages(expr, out);
        }
        ExecPlan::Join { left, right, .. } => {
            collect_plan_chain(left, out);
            out.push(plan);
            collect_plan_chain(right, out);
        }
        ExecPlan::Union { left, right } => {
            collect_plan_chain(left, out);
            out.push(plan);
            collect_plan_chain(right, out);
        }
        other => {
            if let Some(input) = plan_input(other) {
                collect_plan_chain(input, out);
            }
            out.push(other);
        }
    }
}

const fn plan_input(plan: &ExecPlan) -> Option<&ExecPlan> {
    match plan {
        ExecPlan::Select { input, .. }
        | ExecPlan::Drop { input, .. }
        | ExecPlan::Rename { input, .. }
        | ExecPlan::Derive { input, .. }
        | ExecPlan::Filter { input, .. }
        | ExecPlan::Distinct { input, .. }
        | ExecPlan::DedupeBy { input, .. }
        | ExecPlan::Sort { input, .. }
        | ExecPlan::Limit { input, .. }
        | ExecPlan::GroupBy { input, .. }
        | ExecPlan::Summarize { input, .. }
        | ExecPlan::SuppressSmallGroups { input, .. }
        | ExecPlan::Shuffle { input, .. }
        | ExecPlan::SuppressSmallCells { input, .. }
        | ExecPlan::Window { input, .. }
        | ExecPlan::FillGaps { input, .. }
        | ExecPlan::PivotWider { input, .. }
        | ExecPlan::PivotLonger { input, .. }
        | ExecPlan::Crosstab { input, .. }
        | ExecPlan::Redact { input, .. }
        | ExecPlan::Pseudonymize { input, .. } => Some(input),
        ExecPlan::Join { left, .. } | ExecPlan::Union { left, .. } => Some(left),
        ExecPlan::SourceExpr(_) | ExecPlan::SourceDB { .. } => None,
    }
}

fn stage_matches_verb(plan: &ExecPlan, verb: &str) -> bool {
    matches!(
        (plan, verb),
        (ExecPlan::Filter { .. }, "where")
            | (ExecPlan::Select { .. }, "select")
            | (ExecPlan::Drop { .. }, "drop")
            | (ExecPlan::Rename { .. }, "rename")
            | (ExecPlan::Derive { .. }, "derive")
            | (ExecPlan::Sort { .. }, "sort_by" | "sort_desc")
            | (ExecPlan::Limit { .. }, "limit")
            | (ExecPlan::GroupBy { .. }, "group_by")
            | (ExecPlan::Summarize { .. }, "summarize")
            | (
                ExecPlan::SuppressSmallGroups { .. },
                "suppress_small_groups"
            )
            | (ExecPlan::SuppressSmallCells { .. }, "suppress_small_cells")
            | (ExecPlan::Redact { .. }, "redact")
            | (ExecPlan::Pseudonymize { .. }, "pseudonymize")
            | (ExecPlan::Distinct { .. }, "distinct")
            | (ExecPlan::DedupeBy { .. }, "dedupe_by")
            | (ExecPlan::Window { .. }, "window")
            | (ExecPlan::FillGaps { .. }, "fill_gaps")
            | (ExecPlan::PivotWider { .. }, "pivot_wider")
            | (ExecPlan::PivotLonger { .. }, "pivot_longer")
            | (ExecPlan::Crosstab { .. }, "crosstab")
            | (ExecPlan::Shuffle { .. }, "shuffle")
            | (
                ExecPlan::Join { .. },
                "join_one" | "join_many_to_one" | "join_many"
            )
            | (ExecPlan::Union { .. }, "union")
    )
}

fn extract_pipe_verb(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("|>")?.trim_start();
    let end = rest
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .unwrap_or(rest.len());
    let verb = &rest[..end];
    if verb.is_empty() { None } else { Some(verb) }
}

fn render_stage_inlay(
    stage: &ExecPlan,
    prog: &ExecProgram,
    lock: Option<&SchemaLockFile>,
) -> String {
    let dbs = exec_plan_db_names(stage, prog);
    let engine = if let Some(db_name) = dbs.first() {
        let dialect = lock
            .and_then(|lf| lf.dbs.iter().find(|d| d.name == *db_name))
            .map_or(SqlDialect::Postgres, |d| d.dialect);
        match split_exec_plan_pushdown(stage, prog, db_name, dialect, lock) {
            SplitPlan::FullyPushed(q) => format!("⚡ SQL ({})", q.dialect),
            SplitPlan::Hybrid { pushdown, .. } => {
                let reason = pushdown
                    .boundary_reason
                    .as_deref()
                    .unwrap_or("pushdown boundary");
                format!("⚙ VM ({reason})")
            }
            SplitPlan::LocalOnly { reason, .. } => format!("⚙ VM ({reason})"),
        }
    } else if matches!(
        stage,
        ExecPlan::Filter { .. }
            | ExecPlan::Select { .. }
            | ExecPlan::Drop { .. }
            | ExecPlan::Rename { .. }
            | ExecPlan::GroupBy { .. }
            | ExecPlan::Summarize { .. }
            | ExecPlan::Sort { .. }
            | ExecPlan::Limit { .. }
    ) {
        "⚡ SQL-eligible (⚙ VM: local Table)".to_string()
    } else {
        format!("⚙ VM ({})", exec_plan_op_name(stage))
    };

    let in_tags = plan_input(stage)
        .and_then(|p| infer_exec_plan_schema(p, prog))
        .map(|tt| tt.total_tags())
        .unwrap_or_default();
    let out_tags = infer_exec_plan_schema(stage, prog)
        .map(|tt| tt.total_tags())
        .unwrap_or_default();
    let privacy = if !in_tags.is_empty() && out_tags.is_empty() {
        " | declassifies -> [public]".to_string()
    } else if out_tags.is_empty() {
        " | [public]".to_string()
    } else {
        let names: Vec<&str> = out_tags.elems().iter().map(String::as_str).collect();
        format!(" | [{}]", names.join(", "))
    };
    format!("{engine}{privacy}")
}

const fn exec_plan_op_name(plan: &ExecPlan) -> &'static str {
    match plan {
        ExecPlan::Derive { .. } => "derive",
        ExecPlan::Window { .. } => "window",
        ExecPlan::SuppressSmallGroups { .. } => "suppress_small_groups",
        ExecPlan::SuppressSmallCells { .. } => "suppress_small_cells",
        ExecPlan::Redact { .. } => "redact",
        ExecPlan::Pseudonymize { .. } => "pseudonymize",
        ExecPlan::FillGaps { .. } => "fill_gaps",
        ExecPlan::PivotWider { .. } => "pivot_wider",
        ExecPlan::PivotLonger { .. } => "pivot_longer",
        ExecPlan::Crosstab { .. } => "crosstab",
        ExecPlan::Shuffle { .. } => "shuffle",
        ExecPlan::Distinct { .. } => "distinct",
        ExecPlan::DedupeBy { .. } => "dedupe_by",
        ExecPlan::Join { .. } => "join",
        ExecPlan::Union { .. } => "union",
        _ => "plan",
    }
}

fn extract_dot_completion_prefix(prefix: &str) -> Option<&str> {
    if prefix.trim_end().ends_with('.') {
        return Some("");
    }
    let tok = prefix
        .rsplit(|c: char| c.is_whitespace() || matches!(c, '(' | ',' | '[' | '{' | ':'))
        .next()?;
    tok.strip_prefix('.')
}

fn resolve_active_pipeline_table(
    doc: &OpenDoc,
    line: usize,
    lock: Option<&SchemaLockFile>,
) -> Option<TableTy> {
    let lines: Vec<&str> = doc.text.lines().collect();
    if line >= lines.len() {
        return None;
    }

    let mut pipe_lines = Vec::new();
    let mut cur = line;
    loop {
        let trimmed = lines[cur].trim();
        if trimmed.starts_with("|>") {
            if cur < line {
                pipe_lines.push(trimmed);
            }
            if cur == 0 {
                return None;
            }
            cur -= 1;
        } else {
            break;
        }
    }
    pipe_lines.reverse();

    let root_line = lines[cur].trim();
    if pipe_lines.is_empty() && !lines[line].trim().starts_with("|>") {
        return None;
    }

    let rhs = root_line
        .split_once('=')
        .map_or(root_line, |(_, r)| r.trim());
    let mut tt = resolve_root_expr_table(doc, rhs, line, lock)?;
    for step in pipe_lines {
        apply_pipe_step_text(&mut tt, step);
    }
    Some(tt)
}

fn resolve_root_expr_table(
    doc: &OpenDoc,
    root_expr: &str,
    cursor_line: usize,
    lock: Option<&SchemaLockFile>,
) -> Option<TableTy> {
    let schemas = collect_all_table_schemas(doc, lock);
    if let Some(checked) = doc.checked.as_ref().or(doc.last_valid_checked.as_ref()) {
        for cs in &checked.exec.schemas {
            let _ = cs;
        }
        let target_var = root_expr
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        if !target_var.is_empty()
            && let Some(tt) = find_var_table_ty(doc, checked, target_var, cursor_line)
        {
            return Some(tt);
        }
    }

    if let Some(parsed) = doc.parsed.as_ref().or(doc.last_valid_parsed.as_ref()) {
        let target_var = root_expr
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        for item in &parsed.items {
            if let TopItem::Fn(func) = item {
                for param in &func.params {
                    if param.name.name == target_var
                        && let TypeKind::Named { name, args } = &param.ty.kind
                        && name.name == "Table"
                        && let Some(TypeArg::Type(inner)) = args.first()
                        && let TypeKind::Named { name: sname, .. } = &inner.kind
                        && let Some(tt) = schemas.get(&sname.name)
                    {
                        return Some(tt.clone());
                    }
                }
            }
        }
    }

    // Also resolve `db.table(SchemaName, ...)` or `as: SchemaName`
    for sname in extract_schema_hints_from_expr(root_expr) {
        if let Some(tt) = schemas.get(&sname) {
            return Some(tt.clone());
        }
    }
    None
}

fn extract_schema_hints_from_expr(expr: &str) -> Vec<String> {
    let mut out = Vec::new();
    for tok in expr.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if tok.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
            out.push(tok.to_string());
        }
    }
    out
}

fn collect_all_table_schemas(
    doc: &OpenDoc,
    lock: Option<&SchemaLockFile>,
) -> HashMap<String, TableTy> {
    let mut map = HashMap::new();
    if let Some(checked) = doc.checked.as_ref().or(doc.last_valid_checked.as_ref()) {
        for cs in &checked.exec.schemas {
            map.insert(cs.decl.name.clone(), cs.decl.schema.clone());
        }
    }
    if let Some(parsed) = doc.parsed.as_ref().or(doc.last_valid_parsed.as_ref()) {
        for item in &parsed.items {
            if let TopItem::Schema(s) = item {
                let cols = s
                    .fields
                    .iter()
                    .map(|f| ColSpec {
                        name: f.name.name.clone(),
                        ty: ScalarTy::Text,
                        tags: TagSet::of_list(f.tags.iter().map(|t| t.name.clone()).collect()),
                        bucketed: false,
                        agg_kind: AggKind::Raw,
                    })
                    .collect();
                map.entry(s.name.name.clone()).or_insert_with(|| TableTy {
                    cols,
                    ..TableTy::default()
                });
            }
        }
    }
    if let Some(lf) = lock {
        for db in &lf.dbs {
            for tbl in &db.tables {
                let cols = tbl
                    .cols
                    .iter()
                    .map(|c| ColSpec {
                        name: c.name.clone(),
                        ty: c.effective_scalar_ty(),
                        tags: c.tags.clone(),
                        bucketed: false,
                        agg_kind: AggKind::Raw,
                    })
                    .collect();
                map.entry(tbl.name.clone()).or_insert_with(|| TableTy {
                    cols,
                    ..TableTy::default()
                });
            }
        }
    }
    map
}

fn find_var_table_ty(
    doc: &OpenDoc,
    checked: &CheckedProgram,
    var_name: &str,
    cursor_line: usize,
) -> Option<TableTy> {
    if let Some((sf, parsed)) = doc
        .sm
        .file(doc.fid)
        .zip(doc.parsed.as_ref().or(doc.last_valid_parsed.as_ref()))
    {
        for item in &parsed.items {
            if let TopItem::Fn(func) = item {
                let sl = sf.line_col(func.span.start).line.saturating_sub(1) as usize;
                let el = sf.line_col(func.span.end).line.saturating_sub(1) as usize;
                if cursor_line >= sl
                    && cursor_line <= el
                    && let Some(ef) = checked.exec.funs.iter().find(|f| f.name == func.name.name)
                    && let Some(tt) = find_table_ty_in_exec_fun(ef, &checked.exec, var_name)
                {
                    return Some(tt);
                }
            }
        }
    }
    for ef in &checked.exec.funs {
        if let Some(tt) = find_table_ty_in_exec_fun(ef, &checked.exec, var_name) {
            return Some(tt);
        }
    }
    None
}

fn find_table_ty_in_exec_fun(fun: &ExecFun, prog: &ExecProgram, var_name: &str) -> Option<TableTy> {
    for (name, lty) in &fun.params {
        if name == var_name
            && let Ty::Table(tt) = &lty.ty
        {
            return Some(tt.clone());
        }
    }
    let mut stack = vec![&fun.body];
    while let Some(cur) = stack.pop() {
        match cur {
            ExecExpr::LetE {
                name,
                lty,
                bound,
                body,
            } => {
                if name == var_name {
                    if let Ty::Table(tt) = &lty.ty {
                        return Some(tt.clone());
                    }
                    if let ExecExpr::Rel(plan) = bound.as_ref()
                        && let Some(tt) = infer_exec_plan_schema(plan, prog)
                    {
                        return Some(tt);
                    }
                }
                stack.push(body);
                stack.push(bound);
            }
            ExecExpr::IfE {
                cond,
                then_br,
                else_br,
            } => {
                stack.push(else_br);
                stack.push(then_br);
                stack.push(cond);
            }
            ExecExpr::CaseE { scrut, arms } => {
                for a in arms {
                    stack.push(&a.body);
                }
                stack.push(scrut);
            }
            ExecExpr::Join {
                params, rhs, body, ..
            } => {
                for (pn, plty) in params {
                    if pn == var_name
                        && let Ty::Table(tt) = &plty.ty
                    {
                        return Some(tt.clone());
                    }
                }
                stack.push(body);
                stack.push(rhs);
            }
            _ => {}
        }
    }
    None
}

fn apply_pipe_step_text(tt: &mut TableTy, step: &str) {
    let Some(verb) = extract_pipe_verb(step) else {
        return;
    };
    let args = step
        .split_once('(')
        .map(|(_, r)| r.trim_end().trim_end_matches(')'))
        .unwrap_or("");
    match verb {
        "select" => {
            let kept = extract_dot_col_args(args);
            if !kept.is_empty() {
                let kept_set: HashSet<String> = kept.into_iter().collect();
                tt.cols.retain(|c| kept_set.contains(&c.name));
            }
        }
        "drop" => {
            let dropped: HashSet<String> = extract_dot_col_args(args).into_iter().collect();
            tt.cols.retain(|c| !dropped.contains(&c.name));
        }
        "rename" => {
            for part in args.split(',') {
                if let Some((new_name, old_expr)) = part.split_once(':')
                    && let Some(old_col) = old_expr.trim().strip_prefix('.')
                {
                    let old_name = old_col.trim();
                    let new_name = new_name.trim();
                    for c in &mut tt.cols {
                        if c.name == old_name {
                            c.name = new_name.to_string();
                        }
                    }
                }
            }
        }
        "derive" => {
            for part in args.split(',') {
                if let Some((col_name, _)) = part.split_once(':') {
                    let cname = col_name.trim();
                    if !cname.is_empty() && !tt.cols.iter().any(|c| c.name == cname) {
                        tt.cols.push(ColSpec {
                            name: cname.to_string(),
                            ty: ScalarTy::Text,
                            tags: TagSet::empty(),
                            bucketed: false,
                            agg_kind: AggKind::Raw,
                        });
                    }
                }
            }
        }
        "group_by" => {
            let gcols = extract_dot_col_args(args);
            if !gcols.is_empty() {
                tt.grouped_by = Some(gcols);
            }
        }
        "summarize" => {
            let group_names: HashSet<String> = tt
                .grouped_by
                .clone()
                .unwrap_or_default()
                .into_iter()
                .collect();
            let mut next_cols: Vec<ColSpec> = tt
                .cols
                .iter()
                .filter(|c| group_names.contains(&c.name))
                .cloned()
                .collect();
            for part in args.split(',') {
                if let Some((agg_name, _)) = part.split_once(':') {
                    let aname = agg_name.trim();
                    if !aname.is_empty() && !next_cols.iter().any(|c| c.name == aname) {
                        next_cols.push(ColSpec {
                            name: aname.to_string(),
                            ty: ScalarTy::Int,
                            tags: TagSet::empty(),
                            bucketed: false,
                            agg_kind: AggKind::Blending,
                        });
                    }
                }
            }
            tt.cols = next_cols;
            tt.summarized = true;
        }
        "suppress_small_groups" => {
            tt.row_tags = TagSet::empty();
            tt.order_tags = TagSet::empty();
            for c in &mut tt.cols {
                c.tags = TagSet::empty();
            }
        }
        "redact" => {
            for cname in extract_dot_col_args(args) {
                for c in &mut tt.cols {
                    if c.name == cname {
                        c.tags = TagSet::empty();
                    }
                }
            }
        }
        _ => {}
    }
}

fn extract_dot_col_args(args: &str) -> Vec<String> {
    args.split(',')
        .filter_map(|raw| {
            let t = raw.trim();
            t.strip_prefix('.').map(|rest| {
                rest.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .to_string()
            })
        })
        .filter(|s| !s.is_empty())
        .collect()
}

fn format_col_detail(c: &ColSpec) -> String {
    if c.tags.is_empty() {
        format!("{:?}", c.ty)
    } else {
        let ts: Vec<&str> = c.tags.elems().iter().map(String::as_str).collect();
        format!("{:?} [{}]", c.ty, ts.join(", "))
    }
}

fn make_quickfix_action(
    title: &str,
    uri: &str,
    sl: usize,
    sc: usize,
    el: usize,
    ec: usize,
    new_text: &str,
) -> JsonValue {
    JsonValue::Object(vec![
        ("title".to_string(), JsonValue::Str(title.to_string())),
        ("kind".to_string(), JsonValue::Str("quickfix".to_string())),
        (
            "edit".to_string(),
            JsonValue::Object(vec![(
                "changes".to_string(),
                JsonValue::Object(vec![(
                    uri.to_string(),
                    JsonValue::Array(vec![JsonValue::Object(vec![
                        ("range".to_string(), lsp_range_json(sl, sc, el, ec)),
                        ("newText".to_string(), JsonValue::Str(new_text.to_string())),
                    ])]),
                )]),
            )]),
        ),
    ])
}

fn lsp_range_json(sl: usize, sc: usize, el: usize, ec: usize) -> JsonValue {
    JsonValue::Object(vec![
        (
            "start".to_string(),
            JsonValue::Object(vec![
                ("line".to_string(), JsonValue::Number(sl.to_string())),
                ("character".to_string(), JsonValue::Number(sc.to_string())),
            ]),
        ),
        (
            "end".to_string(),
            JsonValue::Object(vec![
                ("line".to_string(), JsonValue::Number(el.to_string())),
                ("character".to_string(), JsonValue::Number(ec.to_string())),
            ]),
        ),
    ])
}

fn make_code_lens(line: usize, title: &str, cmd: &str, uri: &str) -> JsonValue {
    JsonValue::Object(vec![
        ("range".to_string(), lsp_range_json(line, 0, line, 1)),
        (
            "command".to_string(),
            JsonValue::Object(vec![
                ("title".to_string(), JsonValue::Str(title.to_string())),
                ("command".to_string(), JsonValue::Str(cmd.to_string())),
                (
                    "arguments".to_string(),
                    JsonValue::Array(vec![JsonValue::Str(uri.to_string())]),
                ),
            ]),
        ),
    ])
}

fn hover_markdown(md: &str) -> JsonValue {
    JsonValue::Object(vec![(
        "contents".to_string(),
        JsonValue::Object(vec![
            ("kind".to_string(), JsonValue::Str("markdown".to_string())),
            ("value".to_string(), JsonValue::Str(md.to_string())),
        ]),
    )])
}

fn completion_item(label: &str, detail: &str, kind: u8) -> JsonValue {
    JsonValue::Object(vec![
        ("label".to_string(), JsonValue::Str(label.to_string())),
        ("detail".to_string(), JsonValue::Str(detail.to_string())),
        ("kind".to_string(), JsonValue::Number(kind.to_string())),
    ])
}

fn line_col_to_utf16(sm: &SourceMap, file_id: FileId, lc: LineCol) -> (usize, usize) {
    let line0 = lc.line.saturating_sub(1) as usize;
    let col_u16 = sm
        .file(file_id)
        .and_then(|f| f.line_text(lc.line))
        .map_or_else(
            || lc.col.saturating_sub(1) as usize,
            |lt| {
                lt.chars()
                    .take(lc.col.saturating_sub(1) as usize)
                    .map(char::len_utf16)
                    .sum()
            },
        );
    (line0, col_u16)
}

fn diag_range_utf16(d: &Diagnostic, sm: &SourceMap) -> (usize, usize, usize, usize) {
    d.primary()
        .and_then(|p| {
            let f = sm.file(p.span.file)?;
            let s = f.line_col(p.span.start);
            let e = f.line_col(p.span.end);
            let (sl, sc) = line_col_to_utf16(sm, p.span.file, s);
            let (el, ec) = line_col_to_utf16(sm, p.span.file, e);
            Some((sl, sc, el, ec))
        })
        .unwrap_or((0, 0, 0, 1))
}

fn diag_to_lsp(d: &Diagnostic, sm: &SourceMap) -> JsonValue {
    let (sl, sc, el, ec) = diag_range_utf16(d, sm);
    let sev = match d.severity() {
        crate::base::Severity::Error => 1,
        crate::base::Severity::Warning => 2,
    };
    JsonValue::Object(vec![
        ("range".to_string(), lsp_range_json(sl, sc, el, ec)),
        ("severity".to_string(), JsonValue::Number(sev.to_string())),
        (
            "code".to_string(),
            JsonValue::Str(d.code().as_str().to_string()),
        ),
        ("source".to_string(), JsonValue::Str("dana".to_string())),
        (
            "message".to_string(),
            JsonValue::Str(d.message().to_string()),
        ),
    ])
}

fn extract_doc_pos(params: Option<&JsonValue>) -> Option<(&str, usize, usize)> {
    let p = params?;
    let uri = p.get("textDocument")?.get("uri")?.as_str()?;
    let pos = p.get("position")?;
    let line = pos
        .get("line")?
        .as_i64()
        .and_then(|n| usize::try_from(n).ok())?;
    let col = pos
        .get("character")?
        .as_i64()
        .and_then(|n| usize::try_from(n).ok())?;
    Some((uri, line, col))
}

/// Convert an LSP UTF-16 character column offset on `line_str` to a valid UTF-8 byte index.
fn utf16_col_to_byte_idx(line_str: &str, utf16_col: usize) -> usize {
    let mut u16_pos = 0usize;
    for (byte_idx, ch) in line_str.char_indices() {
        if u16_pos >= utf16_col {
            return byte_idx;
        }
        u16_pos += ch.len_utf16();
    }
    line_str.len()
}

fn word_at_position(text: &str, line: usize, col: usize) -> String {
    let Some(line_str) = text.lines().nth(line) else {
        return String::new();
    };
    let idx = utf16_col_to_byte_idx(line_str, col);
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';

    let mut start = idx;
    for (bidx, ch) in line_str[..idx].char_indices().rev() {
        if is_word(ch) {
            start = bidx;
        } else {
            break;
        }
    }
    let mut end = idx;
    for (rel_idx, ch) in line_str[idx..].char_indices() {
        if is_word(ch) {
            end = idx + rel_idx + ch.len_utf8();
        } else {
            break;
        }
    }
    line_str[start..end].to_string()
}

fn uri_to_dir(uri: &str) -> Option<PathBuf> {
    let raw = uri.strip_prefix("file://").unwrap_or(uri);
    Path::new(raw).parent().map(Path::to_path_buf)
}

fn jsonrpc_ok(id: JsonValue, result: JsonValue) -> JsonValue {
    JsonValue::Object(vec![
        ("jsonrpc".to_string(), JsonValue::Str("2.0".to_string())),
        ("id".to_string(), id),
        ("result".to_string(), result),
    ])
}

/// Read one `Content-Length`-framed LSP message body from `reader`.
///
/// # Errors
/// Returns an I/O error if reading fails, `Content-Length` is malformed, or the frame exceeds
/// `MAX_LSP_CONTENT_LENGTH` (16 MiB).
pub fn read_lsp_frame<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut content_len: Option<usize> = None;
    let mut saw_header = false;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            if !saw_header {
                return Ok(None);
            }
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "truncated LSP header before body",
            ));
        }
        saw_header = true;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            let len = v.trim().parse::<usize>().map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "malformed LSP Content-Length header",
                )
            })?;
            if len > MAX_LSP_CONTENT_LENGTH {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "LSP Content-Length {len} exceeds maximum {MAX_LSP_CONTENT_LENGTH} bytes"
                    ),
                ));
            }
            content_len = Some(len);
        }
    }
    let Some(len) = content_len else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "missing LSP Content-Length header",
        ));
    };
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    Ok(Some(String::from_utf8_lossy(&buf).into_owned()))
}

/// Write one `Content-Length`-framed LSP message body to `out`.
///
/// # Errors
/// Returns an I/O error if writing fails.
pub fn write_lsp_frame<W: Write>(out: &mut W, body: &str) -> io::Result<()> {
    write!(out, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    out.flush()
}

/// Run the zero-crate LSP server on process `stdin`/`stdout`.
///
/// # Errors
/// Returns an I/O error on stdio failure.
pub fn run_lsp_stdio(cfg: LspConfig) -> io::Result<()> {
    let mut server = LspServer::new(cfg);
    let stdin = io::stdin();
    let stdout = io::stdout();
    server.serve_io(stdin.lock(), &mut stdout.lock())
}
