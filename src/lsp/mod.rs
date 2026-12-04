//! Zero-crate JSON-RPC 2.0 Language Server Protocol implementation (`dana lsp`).
//!
//! Speaks standard Content-Length framed LSP over stdio with live compiler diagnostics,
//! UTF-16-safe hover (schema & sensitivity tags), compiler-backed SQL/VM pushdown & privacy
//! inlay hints on `|>` lines, pipeline-scoped `.column` & verb completion, workspace-edit
//! quick-fix code actions (`E0202`), and CodeLens.

use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};

use crate::base::{Diagnostic, FileId, LineCol, SourceMap};
use crate::check::types::{ToolingObservations, ToolingStage, check_resolved_for_tooling};
use crate::check::{CheckedProgram, check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::{ColSpec, Policy, TagSet};
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::plan::pushdown::{PipelinePlacement, inspect_exec_pipeline};
use crate::syntax::{Module, Token, TokenKind, TopItem, lex, parse_module};

const MAX_LSP_CONTENT_LENGTH: usize = 16 * 1024 * 1024;
const MAX_LSP_HEADER_LENGTH: usize = 8 * 1024;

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
    fid: FileId,
    sm: SourceMap,
    version: Option<i64>,
    parsed: Option<Module>,
    observations: ToolingObservations,
    hints: Vec<(Position, String)>,
    diags: Vec<Diagnostic>,
}

impl OpenDoc {
    fn text(&self) -> &str {
        self.sm
            .file(self.fid)
            .map_or("", |file| file.source.as_str())
    }
}

type Position = (usize, usize);
type Range = (Position, Position);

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
                    let version = td.get("version").and_then(JsonValue::as_i64);
                    let notif = self.update_document(uri, text, version);
                    return vec![notif];
                }
                Vec::new()
            }
            "textDocument/didChange" => {
                if let Some(p) = params
                    && let Some(td) = p.get("textDocument")
                    && let Some(uri) = td.get("uri").and_then(JsonValue::as_str)
                    && let Some(JsonValue::Array(changes)) = p.get("contentChanges")
                    && let Some(last) = changes.last()
                    && let Some(text) = last.get("text").and_then(JsonValue::as_str)
                {
                    let version = td.get("version").and_then(JsonValue::as_i64);
                    let notif = self.update_document(uri, text, version);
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

    fn check_document(
        &self,
        uri: &str,
        fid: FileId,
        module: Module,
        sm: &mut SourceMap,
        observations: Option<&mut ToolingObservations>,
    ) -> Result<CheckedProgram, Vec<Diagnostic>> {
        let dir = uri_to_dir(uri).unwrap_or_else(|| self.cfg.work_dir.clone());
        let resolved = resolve_module_in_dir(fid, module, Some(&dir), self.cfg.policy.clone(), sm)?;
        let lock = self.cfg.schema_lock.as_ref();
        if let Some(observations) = observations {
            check_resolved_for_tooling(&resolved, sm, lock, observations)
        } else {
            check_resolved_with_lock(&resolved, sm, lock)
        }
    }

    fn update_document(&mut self, uri: &str, text: &str, version: Option<i64>) -> JsonValue {
        let mut sm = SourceMap::new();
        let fid = sm.add_file(uri, text);
        let mut observations = ToolingObservations::new(fid, true);
        let mut hints = Vec::new();
        let (parsed, diags) = match parse_module(fid, text) {
            Ok(module) => {
                let diags = match self.check_document(
                    uri,
                    fid,
                    module.clone(),
                    &mut sm,
                    Some(&mut observations),
                ) {
                    Ok(checked) => {
                        hints = semantic_hints(
                            &mut observations,
                            &sm,
                            &checked,
                            self.cfg.schema_lock.as_ref(),
                        );
                        checked.warnings
                    }
                    Err(diags) => diags,
                };
                (Some(module), diags)
            }
            Err(diag) => (None, vec![diag]),
        };
        observations.plans.clear();
        let lsp_diags = diags.iter().map(|d| diag_to_lsp(d, &sm)).collect();
        self.docs.insert(
            uri.to_string(),
            OpenDoc {
                fid,
                sm,
                version,
                parsed,
                observations,
                hints,
                diags,
            },
        );

        let mut params = vec![
            ("uri".to_string(), JsonValue::Str(uri.to_string())),
            ("diagnostics".to_string(), JsonValue::Array(lsp_diags)),
        ];
        if let Some(version) = version {
            params.push((
                "version".to_string(),
                JsonValue::Number(version.to_string()),
            ));
        }
        JsonValue::Object(vec![
            ("jsonrpc".to_string(), JsonValue::Str("2.0".to_string())),
            (
                "method".to_string(),
                JsonValue::Str("textDocument/publishDiagnostics".to_string()),
            ),
            ("params".to_string(), JsonValue::Object(params)),
        ])
    }

    fn handle_hover(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some((uri, line, col)) = extract_doc_pos(params) else {
            return JsonValue::Null;
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Null;
        };
        let word = word_at_position(doc.text(), line, col);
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
        let Some(source) = doc.sm.file(doc.fid) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(line_text) = u32::try_from(line)
            .ok()
            .and_then(|line| line.checked_add(1))
            .and_then(|line| source.line_text(line))
        else {
            return JsonValue::Array(Vec::new());
        };
        let byte_idx = utf16_col_to_byte_idx(line_text, col);
        if col != line_text[..byte_idx].encode_utf16().count() {
            return JsonValue::Array(Vec::new());
        }
        let mut items = Vec::new();

        if let Some((start, end)) = dot_completion_bounds(line_text, byte_idx) {
            let start_u16 = line_text[..start].encode_utf16().count();
            let end_u16 = line_text[..end].encode_utf16().count();
            let range = lsp_range_json(line, start_u16, line, end_u16);
            let line_start = source
                .source
                .split_inclusive('\n')
                .take(line)
                .map(str::len)
                .sum::<usize>();
            let byte_offset = line_start + start;
            let Ok(dot) = u32::try_from(byte_offset) else {
                return JsonValue::Array(items);
            };
            let Ok(lexed) = lex(doc.fid, &source.source) else {
                return JsonValue::Array(items);
            };
            if !is_column_dot(&lexed.tokens, dot) {
                return JsonValue::Array(items);
            }
            let current = stage_at(&doc.observations, dot);
            let scratch;
            let stage = if current.is_some() {
                current
            } else if doc.parsed.is_none() {
                scratch = self.reparse_completion(
                    uri,
                    doc,
                    &lexed.tokens,
                    dot,
                    byte_offset + (end - start),
                );
                scratch.as_ref().and_then(|m| stage_at(m, dot))
            } else {
                None
            };
            if let Some(stage) = stage {
                for c in &stage.input.cols {
                    let label = format!(".{}", c.name);
                    items.push(completion_item(
                        &label,
                        &format_col_detail(c),
                        5,
                        Some(&range),
                    ));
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
                "asof_join",
                "suppress_small_groups",
                "suppress_small_cells",
                "pseudonymize",
                "redact",
            ] {
                items.push(completion_item(verb, "Dana pipeline verb", 3, None));
            }
        }
        JsonValue::Array(items)
    }

    fn reparse_completion(
        &self,
        uri: &str,
        doc: &OpenDoc,
        tokens: &[Token],
        dot: u32,
        end: usize,
    ) -> Option<ToolingObservations> {
        let source = doc.text();
        // A valid field token lets the parser reach the enclosing verb. Its type error is
        // immaterial: the checker records the stage's input before checking that argument.
        let mut scratch = source.to_string();
        scratch.replace_range(dot as usize..end, ".__dana_lsp_column");
        let module = if let Ok(module) = parse_module(doc.fid, &scratch) {
            module
        } else {
            // Repair only unmatched delimiters enclosing the completion site, and only in
            // the scratch buffer. Do not infer a schema from a previous document revision.
            let closers = missing_closers(tokens, dot)?;
            scratch.insert_str(dot as usize + ".__dana_lsp_column".len(), &closers);
            match parse_module(doc.fid, &scratch) {
                Ok(module) => module,
                Err(_) if source[end..].trim().is_empty() => {
                    scratch.push_str("\nend\n");
                    parse_module(doc.fid, &scratch).ok()?
                }
                Err(_) => return None,
            }
        };
        let mut sm = SourceMap::new();
        let fid = sm.add_file(uri, scratch);
        let mut observations = ToolingObservations::new(fid, false);
        let _ = self.check_document(uri, fid, module, &mut sm, Some(&mut observations));
        Some(observations)
    }

    fn handle_inlay_hints(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some(params) = params else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = document_uri(params).and_then(|uri| self.docs.get(uri)) else {
            return JsonValue::Array(Vec::new());
        };
        let range = if let Some(value) = params.get("range") {
            let Some(range) = parse_range(value) else {
                return JsonValue::Array(Vec::new());
            };
            Some(range)
        } else {
            None
        };
        JsonValue::Array(
            doc.hints
                .iter()
                .filter_map(|(pos, label)| {
                    if range.is_some_and(|(start, end)| *pos < start || *pos >= end) {
                        return None;
                    }
                    Some(JsonValue::Object(vec![
                        ("position".to_string(), lsp_position_json(*pos)),
                        ("label".to_string(), JsonValue::Str(format!("  {label}"))),
                        ("kind".to_string(), JsonValue::Number("1".to_string())),
                    ]))
                })
                .collect(),
        )
    }

    fn handle_code_actions(&self, params: Option<&JsonValue>) -> JsonValue {
        let Some(params) = params else {
            return JsonValue::Array(Vec::new());
        };
        let Some(uri) = document_uri(params) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(range) = params.get("range").and_then(parse_range) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(context) = params.get("context") else {
            return JsonValue::Array(Vec::new());
        };
        if let Some(only) = context.get("only")
            && !matches!(only, JsonValue::Array(kinds) if kinds.iter().any(|k| matches!(k.as_str(), Some("" | "quickfix"))))
        {
            return JsonValue::Array(Vec::new());
        }
        let Some(JsonValue::Array(requested)) = context.get("diagnostics") else {
            return JsonValue::Array(Vec::new());
        };

        let mut actions = Vec::new();
        for d in &doc.diags {
            let Some(primary) = d.primary().filter(|p| p.span.file == doc.fid) else {
                continue;
            };
            if d.code().as_str() != "E0202" {
                continue;
            }
            let Some(floor) = doc.observations.suppression_fixes.get(&primary.span) else {
                continue;
            };
            let (sl, sc, el, ec) = diag_range_utf16(d, &doc.sm);
            let diag_range = ((sl, sc), (el, ec));
            if !ranges_intersect(range, diag_range)
                || !requested.iter().any(|client| {
                    client.get("code").and_then(JsonValue::as_str) == Some(d.code().as_str())
                        && client.get("range").and_then(parse_range) == Some(diag_range)
                        && client.get("message").and_then(JsonValue::as_str) == Some(d.message())
                })
            {
                continue;
            }
            let new_text = format!(" |> suppress_small_groups(min: {floor})");
            let mut candidate = doc.text().to_string();
            candidate.insert_str(primary.span.end as usize, &new_text);
            let mut sm = SourceMap::new();
            let fid = sm.add_file(uri, candidate.as_str());
            if let Ok(module) = parse_module(fid, &candidate)
                && self.check_document(uri, fid, module, &mut sm, None).is_ok()
            {
                actions.push(make_quickfix_action(
                    "Suppress small groups before printing",
                    uri,
                    doc.version,
                    (el, ec),
                    &new_text,
                    diag_to_lsp(d, &doc.sm),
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
        for (line_idx, line) in doc.text().lines().enumerate() {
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

fn semantic_hints(
    observations: &mut ToolingObservations,
    sm: &SourceMap,
    checked: &CheckedProgram,
    lock: Option<&SchemaLockFile>,
) -> Vec<(Position, String)> {
    let mut engines = HashMap::new();
    let mut inspected = HashSet::new();
    // Flow fixpoint passes can inspect the same source expression more than once.
    // Keep the most recent checked plan and split it just once.
    for plan in observations.plans.drain(..).rev() {
        if !inspected.insert(plan.extent) {
            continue;
        }
        let placement = inspect_exec_pipeline(&plan.plan, &checked.exec, &plan.scope, lock);
        for (index, span) in plan.stages.into_iter().enumerate() {
            let Some(span) = span else {
                continue;
            };
            let Some(stage) = observations.stages.get(&span) else {
                continue;
            };
            engines.entry(span).or_insert_with(|| match &placement {
                PipelinePlacement::Local => {
                    if matches!(
                        stage.verb.as_str(),
                        "where"
                            | "select"
                            | "drop"
                            | "rename"
                            | "group_by"
                            | "summarize"
                            | "sort_by"
                            | "sort_desc"
                            | "limit"
                    ) {
                        "⚙ VM (local Table; SQL-eligible verb)".to_string()
                    } else {
                        "⚙ VM (local Table)".to_string()
                    }
                }
                PipelinePlacement::Unknown(reason) => format!("execution unknown ({reason})"),
                PipelinePlacement::Split {
                    dialect,
                    local_nodes,
                    reason,
                } => {
                    if local_nodes.get(index).copied().unwrap_or(true) {
                        reason
                            .as_ref()
                            .map_or_else(|| "⚙ VM".to_string(), |r| format!("⚙ VM ({r})"))
                    } else {
                        format!("⚡ SQL ({dialect})")
                    }
                }
            });
        }
    }
    let mut stages: Vec<_> = observations.stages.iter().collect();
    stages.sort_unstable_by_key(|(span, _)| (span.end, span.start));
    let Some(source) = stages.first().and_then(|(span, _)| sm.file(span.file)) else {
        return Vec::new();
    };
    // All observations belong to this document. Walk its text once in end-offset
    // order rather than rescanning a long inline pipeline's line for every stage.
    let mut chars = source.source.char_indices().peekable();
    let mut position = (0, 0);
    let mut hints = Vec::new();
    for (span, stage) in stages {
        let Some(tags) = &stage.output_tags else {
            continue;
        };
        while let Some((_, ch)) = chars.next_if(|(off, _)| *off < span.end as usize) {
            if ch == '\n' {
                position = (position.0 + 1, 0);
            } else {
                position.1 += ch.len_utf16();
            }
        }
        let privacy = render_tags(tags);
        let cleared = matches!(
            stage.verb.as_str(),
            "suppress_small_groups" | "suppress_small_cells" | "redact" | "pseudonymize"
        ) && !stage.input_tags.diff(tags).is_empty();
        let transition = if cleared { "declassifies -> " } else { "" };
        let engine = engines
            .remove(span)
            .unwrap_or_else(|| "execution not analyzed".to_string());
        hints.push((position, format!("{engine} | {transition}{privacy}")));
    }
    hints
}

fn render_tags(tags: &TagSet) -> String {
    if tags.is_empty() {
        "[public]".to_string()
    } else {
        format!("[{}]", tags.elems().join(", "))
    }
}

fn stage_at(observations: &ToolingObservations, dot: u32) -> Option<&ToolingStage> {
    observations
        .stages
        .iter()
        .filter(|(span, _)| span.start <= dot && dot < span.end)
        .min_by_key(|(span, _)| span.end - span.start)
        .map(|(_, stage)| stage)
}

fn dot_completion_bounds(line: &str, cursor: usize) -> Option<(usize, usize)> {
    let name_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let bytes = line.as_bytes();
    let mut start = cursor;
    if start >= 2 && matches!(bytes[start - 1], b'?' | b'!') && name_byte(bytes[start - 2]) {
        start -= 1;
    }
    while start > 0 && name_byte(bytes[start - 1]) {
        start -= 1;
    }
    start = start.checked_sub(1)?;
    if bytes[start] != b'.' {
        return None;
    }
    let mut end = cursor;
    while end < bytes.len() && name_byte(bytes[end]) {
        end += 1;
    }
    if end > start + 1
        && (bytes.get(end) == Some(&b'?') && bytes.get(end + 1) != Some(&b'?')
            || bytes.get(end) == Some(&b'!') && bytes.get(end + 1) != Some(&b'='))
    {
        end += 1;
    }
    Some((start, end))
}

fn is_column_dot(tokens: &[Token], dot: u32) -> bool {
    let Some(index) = tokens
        .iter()
        .position(|t| t.span.start == dot && t.kind == TokenKind::Dot)
    else {
        return false;
    };
    // A row-column dot begins an expression, unlike a receiver's property-access dot.
    index.checked_sub(1).is_none_or(|prev| {
        matches!(
            tokens[prev].kind,
            TokenKind::LParen
                | TokenKind::LBrack
                | TokenKind::LBrace
                | TokenKind::Comma
                | TokenKind::Colon
                | TokenKind::Assign
                | TokenKind::Newline
                | TokenKind::Pipe
                | TokenKind::Eq
                | TokenKind::Ne
                | TokenKind::Lt
                | TokenKind::Le
                | TokenKind::Gt
                | TokenKind::Ge
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::KwAnd
                | TokenKind::KwOr
                | TokenKind::KwNot
                | TokenKind::KwIf
                | TokenKind::KwIn
                | TokenKind::KwIs
                | TokenKind::QQ
                | TokenKind::DotDot
                | TokenKind::TextHead { .. }
                | TokenKind::TextMid { .. }
        )
    })
}

fn missing_closers(tokens: &[Token], dot: u32) -> Option<String> {
    let mut open = Vec::new();
    for token in tokens {
        let closer = match token.kind {
            TokenKind::LParen => ')',
            TokenKind::LBrack => ']',
            TokenKind::LBrace => '}',
            TokenKind::RParen | TokenKind::RBrack | TokenKind::RBrace => {
                let expected = match token.kind {
                    TokenKind::RParen => ')',
                    TokenKind::RBrack => ']',
                    _ => '}',
                };
                if open.pop().is_none_or(|(_, kind)| kind != expected) {
                    return None;
                }
                continue;
            }
            _ => continue,
        };
        open.push((token.span.start, closer));
    }
    if open.len() > 8 || open.iter().any(|(start, _)| *start >= dot) {
        return None;
    }
    Some(open.into_iter().rev().map(|(_, closer)| closer).collect())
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
    version: Option<i64>,
    position: Position,
    new_text: &str,
    diagnostic: JsonValue,
) -> JsonValue {
    let (line, col) = position;
    let edits = JsonValue::Array(vec![JsonValue::Object(vec![
        ("range".to_string(), lsp_range_json(line, col, line, col)),
        ("newText".to_string(), JsonValue::Str(new_text.to_string())),
    ])]);
    let edit = if let Some(version) = version {
        (
            "documentChanges".to_string(),
            JsonValue::Array(vec![JsonValue::Object(vec![
                (
                    "textDocument".to_string(),
                    JsonValue::Object(vec![
                        ("uri".to_string(), JsonValue::Str(uri.to_string())),
                        (
                            "version".to_string(),
                            JsonValue::Number(version.to_string()),
                        ),
                    ]),
                ),
                ("edits".to_string(), edits),
            ])]),
        )
    } else {
        (
            "changes".to_string(),
            JsonValue::Object(vec![(uri.to_string(), edits)]),
        )
    };
    JsonValue::Object(vec![
        ("title".to_string(), JsonValue::Str(title.to_string())),
        ("kind".to_string(), JsonValue::Str("quickfix".to_string())),
        (
            "diagnostics".to_string(),
            JsonValue::Array(vec![diagnostic]),
        ),
        ("edit".to_string(), JsonValue::Object(vec![edit])),
    ])
}

fn lsp_position_json((line, col): Position) -> JsonValue {
    JsonValue::Object(vec![
        ("line".to_string(), JsonValue::Number(line.to_string())),
        ("character".to_string(), JsonValue::Number(col.to_string())),
    ])
}

fn lsp_range_json(sl: usize, sc: usize, el: usize, ec: usize) -> JsonValue {
    JsonValue::Object(vec![
        ("start".to_string(), lsp_position_json((sl, sc))),
        ("end".to_string(), lsp_position_json((el, ec))),
    ])
}

fn ranges_intersect((a, b): Range, (c, d): Range) -> bool {
    if a == b {
        (c <= a && a < d) || (c == d && a == c)
    } else if c == d {
        a <= c && c < b
    } else {
        a < d && c < b
    }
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

fn completion_item(label: &str, detail: &str, kind: u8, range: Option<&JsonValue>) -> JsonValue {
    let mut item = vec![
        ("label".to_string(), JsonValue::Str(label.to_string())),
        ("detail".to_string(), JsonValue::Str(detail.to_string())),
        ("kind".to_string(), JsonValue::Number(kind.to_string())),
    ];
    if let Some(range) = range {
        item.push((
            "textEdit".to_string(),
            JsonValue::Object(vec![
                ("range".to_string(), range.clone()),
                ("newText".to_string(), JsonValue::Str(label.to_string())),
            ]),
        ));
    }
    JsonValue::Object(item)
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

fn document_uri(params: &JsonValue) -> Option<&str> {
    params.get("textDocument")?.get("uri")?.as_str()
}

fn parse_position(pos: &JsonValue) -> Option<Position> {
    Some((
        usize::try_from(pos.get("line")?.as_i64()?).ok()?,
        usize::try_from(pos.get("character")?.as_i64()?).ok()?,
    ))
}

fn parse_range(range: &JsonValue) -> Option<Range> {
    let start = parse_position(range.get("start")?)?;
    let end = parse_position(range.get("end")?)?;
    (start <= end).then_some((start, end))
}

fn extract_doc_pos(params: Option<&JsonValue>) -> Option<(&str, usize, usize)> {
    let p = params?;
    let (line, col) = parse_position(p.get("position")?)?;
    Some((document_uri(p)?, line, col))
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
/// the header (8 KiB) or body (16 MiB) limit.
pub fn read_lsp_frame<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut content_len: Option<usize> = None;
    let mut total = 0;
    let mut line = Vec::new();
    loop {
        line.clear();
        // Bound the read itself: an unterminated line could otherwise allocate indefinitely.
        let remaining = MAX_LSP_HEADER_LENGTH - total;
        let n = reader
            .take((remaining + 1) as u64)
            .read_until(b'\n', &mut line)?;
        if n > remaining {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "LSP header exceeds maximum 8192 bytes",
            ));
        }
        if n == 0 && total == 0 {
            return Ok(None);
        }
        if line.last() != Some(&b'\n') {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "truncated LSP header before body",
            ));
        }
        total += n;
        let trimmed = std::str::from_utf8(&line)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?
            .trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            if content_len.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "duplicate LSP Content-Length header",
                ));
            }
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
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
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
