//! Zero-crate JSON-RPC 2.0 Language Server Protocol implementation (`dana lsp`).
//!
//! Speaks standard Content-Length framed LSP over stdio with live compiler diagnostics,
//! hover (schema & sensitivity tags), inline inlay hints (`SQL`/`VM` + privacy state on `|>` lines),
//! `.column` & pipeline verb completion, quick-fix code actions (`E0201`/`E0202`), and CodeLens.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use crate::base::{Diagnostic, SourceMap};
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::syntax::Policy;
use crate::db::schema_lock::SchemaLockFile;
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::syntax::{Module, TopItem, parse_module};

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
    parsed: Option<Module>,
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
    /// Returns an I/O error if reading or writing fails.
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
                                for w in checked.warnings {
                                    collected.push((w, sm.clone()));
                                }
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
                collected.push((d, sm));
                None
            }
        };

        let lsp_diags: Vec<JsonValue> = collected.iter().map(|(d, s)| diag_to_lsp(d, s)).collect();
        self.docs.insert(
            uri.to_string(),
            OpenDoc {
                text: text.to_string(),
                parsed,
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
        let prefix = &line_text[..col.min(line_text.len())];

        let mut items = Vec::new();
        let mut seen = std::collections::HashSet::new();

        if prefix.trim_end().ends_with('.')
            || prefix
                .rsplit(|c: char| c.is_whitespace() || c == '(')
                .next()
                .is_some_and(|w| w.starts_with('.'))
        {
            if let Some(ref m) = doc.parsed {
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
        let mut hints = Vec::new();
        for (line_idx, line) in doc.text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("|>") {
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
                hints.push(JsonValue::Object(vec![
                    (
                        "position".to_string(),
                        JsonValue::Object(vec![
                            ("line".to_string(), JsonValue::Number(line_idx.to_string())),
                            (
                                "character".to_string(),
                                JsonValue::Number(line.len().to_string()),
                            ),
                        ]),
                    ),
                    (
                        "label".to_string(),
                        JsonValue::Str(format!("  {engine}{privacy}")),
                    ),
                    ("kind".to_string(), JsonValue::Number("1".to_string())),
                ]));
            }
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
        for (d, _) in &doc.diags {
            let code = d.code().as_str();
            if code == "E0202" {
                actions.push(JsonValue::Object(vec![
                    (
                        "title".to_string(),
                        JsonValue::Str(
                            "Add `|> suppress_small_groups(min: 5)` or `|> drop(...)` to clear sensitive tags"
                                .to_string(),
                        ),
                    ),
                    ("kind".to_string(), JsonValue::Str("quickfix".to_string())),
                ]));
            } else if code == "E0201" {
                actions.push(JsonValue::Object(vec![
                    (
                        "title".to_string(),
                        JsonValue::Str(
                            "Handle optional value with `?? default` or fix column/verb name"
                                .to_string(),
                        ),
                    ),
                    ("kind".to_string(), JsonValue::Str("quickfix".to_string())),
                ]));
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

fn make_code_lens(line: usize, title: &str, cmd: &str, uri: &str) -> JsonValue {
    JsonValue::Object(vec![
        (
            "range".to_string(),
            JsonValue::Object(vec![
                (
                    "start".to_string(),
                    JsonValue::Object(vec![
                        ("line".to_string(), JsonValue::Number(line.to_string())),
                        ("character".to_string(), JsonValue::Number("0".to_string())),
                    ]),
                ),
                (
                    "end".to_string(),
                    JsonValue::Object(vec![
                        ("line".to_string(), JsonValue::Number(line.to_string())),
                        ("character".to_string(), JsonValue::Number("1".to_string())),
                    ]),
                ),
            ]),
        ),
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

fn diag_to_lsp(d: &Diagnostic, sm: &SourceMap) -> JsonValue {
    let (sl, sc, el, ec) = d
        .primary()
        .and_then(|p| {
            let f = sm.file(p.span.file)?;
            let s = f.line_col(p.span.start);
            let e = f.line_col(p.span.end);
            Some((
                s.line.saturating_sub(1),
                s.col.saturating_sub(1),
                e.line.saturating_sub(1),
                e.col.saturating_sub(1),
            ))
        })
        .unwrap_or((0, 0, 0, 1));
    let sev = match d.severity() {
        crate::base::Severity::Error => 1,
        crate::base::Severity::Warning => 2,
    };
    JsonValue::Object(vec![
        (
            "range".to_string(),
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
            ]),
        ),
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

fn word_at_position(text: &str, line: usize, col: usize) -> String {
    let Some(line_str) = text.lines().nth(line) else {
        return String::new();
    };
    let bytes = line_str.as_bytes();
    let idx = col.min(bytes.len());
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'.';
    let mut start = idx;
    while start > 0 && is_word(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx;
    while end < bytes.len() && is_word(bytes[end]) {
        end += 1;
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
/// Returns an I/O error if reading fails.
pub fn read_lsp_frame<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut content_len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            content_len = v.trim().parse::<usize>().ok();
        }
    }
    let Some(len) = content_len else {
        return Ok(None);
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
