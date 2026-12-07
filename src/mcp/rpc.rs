#![forbid(unsafe_code)]

use crate::frontend::json::{self, Json};
use crate::host::is_forbidden_scalar;
use crate::mcp::McpConfig;
use crate::mcp::firewall::scrub_error;
use crate::mcp::tools::{call_tool, tool_definitions};
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

pub const MAX_RPC_LINE_BYTES: usize = 4 * 1024 * 1024;
const PROTOCOL_VERSION: &str = "2024-11-05";
const MAX_ID_STRING_BYTES: usize = 1024;
const MAX_ID_NUMBER_BYTES: usize = 64;
const MAX_RETAINED_LINE_CAPACITY: usize = 64 * 1024;
const MAX_ECHO_IDENT_CHARS: usize = 64;

pub fn serve_stdio<R: BufRead, W: Write>(
    cfg: &McpConfig,
    mut reader: R,
    writer: &mut W,
) -> Result<(), String> {
    let mut line_buf = Vec::with_capacity(4096);
    loop {
        line_buf.clear();
        if line_buf.capacity() > MAX_RETAINED_LINE_CAPACITY {
            line_buf.shrink_to(4096);
        }
        let read_state = read_bounded_line(&mut reader, &mut line_buf, MAX_RPC_LINE_BYTES)?;
        match read_state {
            LineState::Eof => return Ok(()),
            LineState::Overflow => {
                let err = jsonrpc_error(
                    &Json::Null,
                    -32600,
                    "JSON-RPC request exceeds 4 MiB frame limit",
                );
                write_json_line(writer, &err)?;
                continue;
            }
            LineState::Line => {}
        }
        let trimmed = trim_line(&line_buf);
        if trimmed.is_empty() {
            continue;
        }
        let Ok(text) = std::str::from_utf8(trimmed) else {
            let err = jsonrpc_error(&Json::Null, -32700, "invalid UTF-8 in JSON-RPC request");
            write_json_line(writer, &err)?;
            continue;
        };
        if let Some(resp) = handle_rpc_line(cfg, text) {
            write_json_line(writer, &resp)?;
        }
    }
}

pub fn handle_rpc_line(cfg: &McpConfig, line: &str) -> Option<Json> {
    let parsed = match json::parse(line) {
        Ok(v) => v,
        Err(_) => {
            return Some(jsonrpc_error(&Json::Null, -32700, "invalid JSON"));
        }
    };
    let Json::Object(ref entries) = parsed else {
        return Some(jsonrpc_error(
            &Json::Null,
            -32600,
            "JSON-RPC request must be a JSON object",
        ));
    };

    let id = parsed.obj_get("id").cloned();
    let is_notification = id.is_none();
    let resp_id = id.unwrap_or(Json::Null);
    match &resp_id {
        Json::Null => {}
        Json::String(s) if s.len() <= MAX_ID_STRING_BYTES => {}
        Json::Number(n) if n.len() <= MAX_ID_NUMBER_BYTES => {}
        Json::String(_) | Json::Number(_) => {
            return Some(jsonrpc_error(
                &Json::Null,
                -32600,
                "JSON-RPC id exceeds maximum length",
            ));
        }
        _ => {
            return Some(jsonrpc_error(
                &Json::Null,
                -32600,
                "JSON-RPC id must be string, number, or null",
            ));
        }
    }

    let valid_ver = matches!(
        parsed.obj_get("jsonrpc"),
        Some(Json::String(v)) if v == "2.0"
    );
    if !valid_ver {
        return Some(jsonrpc_error(
            &resp_id,
            -32600,
            "jsonrpc version must be \"2.0\"",
        ));
    }

    let Some(Json::String(method)) = parsed.obj_get("method") else {
        return Some(jsonrpc_error(
            &resp_id,
            -32600,
            "missing string 'method' field",
        ));
    };

    for (k, _) in entries {
        if !matches!(k.as_str(), "jsonrpc" | "id" | "method" | "params") {
            return Some(jsonrpc_error(
                &resp_id,
                -32600,
                "unexpected top-level field in JSON-RPC request",
            ));
        }
    }

    let params = parsed.obj_get("params");

    if is_notification {
        return None;
    }

    let outcome = match method.as_str() {
        "notifications/initialized" | "notifications/cancelled" => {
            Err((-32601, "notification method must not include 'id'".into()))
        }
        "initialize" => {
            if let Err(err) = require_optional_object_params(params, "initialize") {
                Err(err)
            } else {
                Ok(Json::Object(vec![
                    (
                        "protocolVersion".into(),
                        Json::String(PROTOCOL_VERSION.into()),
                    ),
                    (
                        "capabilities".into(),
                        Json::Object(vec![("tools".into(), Json::Object(vec![]))]),
                    ),
                    (
                        "serverInfo".into(),
                        Json::Object(vec![
                            ("name".into(), Json::String("dana-mcp".into())),
                            (
                                "version".into(),
                                Json::String(env!("CARGO_PKG_VERSION").into()),
                            ),
                        ]),
                    ),
                ]))
            }
        }
        "ping" => require_empty_object_params(params, "ping").map(|()| Json::Object(vec![])),
        "tools/list" => require_empty_object_params(params, "tools/list")
            .map(|()| Json::Object(vec![("tools".into(), tool_definitions())])),
        "tools/call" => dispatch_tool_call(cfg, params),
        _ => Err((
            -32601,
            format!("method '{}' not found", truncate_ident(method)),
        )),
    };

    match outcome {
        Ok(result) => Some(jsonrpc_ok(&resp_id, result)),
        Err((code, msg)) => {
            let clean = scrub_error(&msg, &cfg.firewall);
            Some(jsonrpc_error(&resp_id, code, &clean))
        }
    }
}

fn require_optional_object_params(
    params: Option<&Json>,
    method: &str,
) -> Result<(), (i64, String)> {
    match params {
        None | Some(Json::Null) | Some(Json::Object(_)) => Ok(()),
        Some(_) => Err((-32602, format!("{method} params must be an object"))),
    }
}

fn require_empty_object_params(params: Option<&Json>, method: &str) -> Result<(), (i64, String)> {
    match params {
        None | Some(Json::Null) => Ok(()),
        Some(Json::Object(entries)) if entries.is_empty() => Ok(()),
        Some(Json::Object(_)) => Err((
            -32602,
            format!("{method} does not accept unexpected parameters"),
        )),
        Some(_) => Err((-32602, format!("{method} params must be an object"))),
    }
}

fn dispatch_tool_call(cfg: &McpConfig, params: Option<&Json>) -> Result<Json, (i64, String)> {
    let Some(Json::Object(entries)) = params else {
        return Err((-32602, "tools/call params must be an object".into()));
    };
    for (k, _) in entries {
        if !matches!(k.as_str(), "name" | "arguments") {
            return Err((
                -32602,
                format!("unexpected parameter '{}' in tools/call", truncate_ident(k)),
            ));
        }
    }
    let Some(Json::String(name)) = params.and_then(|p| p.obj_get("name")) else {
        return Err((-32602, "tools/call requires string 'name'".into()));
    };
    let empty_obj = Json::Object(vec![]);
    let args = match params.and_then(|p| p.obj_get("arguments")) {
        None | Some(Json::Null) => &empty_obj,
        Some(obj @ Json::Object(_)) => obj,
        Some(_) => {
            return Err((-32602, "tools/call 'arguments' must be an object".into()));
        }
    };
    call_tool(cfg, name, args)
}

pub(crate) fn truncate_ident(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i >= MAX_ECHO_IDENT_CHARS {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}

fn jsonrpc_ok(id: &Json, result: Json) -> Json {
    Json::Object(vec![
        ("jsonrpc".into(), Json::String("2.0".into())),
        ("id".into(), id.clone()),
        ("result".into(), result),
    ])
}

fn jsonrpc_error(id: &Json, code: i64, message: &str) -> Json {
    Json::Object(vec![
        ("jsonrpc".into(), Json::String("2.0".into())),
        ("id".into(), id.clone()),
        (
            "error".into(),
            Json::Object(vec![
                ("code".into(), Json::Number(code.to_string())),
                ("message".into(), Json::String(message.to_owned())),
            ]),
        ),
    ])
}

fn write_json_line<W: Write>(writer: &mut W, value: &Json) -> Result<(), String> {
    let mut out = String::with_capacity(256);
    encode_json(value, &mut out);
    out.push('\n');
    writer
        .write_all(out.as_bytes())
        .and_then(|()| writer.flush())
        .map_err(|e| format!("MCP stdout write error: {e}"))
}

pub fn encode_json(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Number(n) => out.push_str(n),
        Json::String(s) => encode_json_str(s, out),
        Json::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                encode_json(item, out);
            }
            out.push(']');
        }
        Json::Object(entries) => {
            out.push('{');
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                encode_json_str(k, out);
                out.push(':');
                encode_json(v, out);
            }
            out.push('}');
        }
    }
}

fn encode_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\x7f' || is_forbidden_scalar(c) => {
                let u = c as u32;
                if u <= 0xFFFF {
                    let _ = write!(out, "\\u{u:04x}");
                } else {
                    let adj = u - 0x10000;
                    let hi = 0xD800 + (adj >> 10);
                    let lo = 0xDC00 + (adj & 0x3FF);
                    let _ = write!(out, "\\u{hi:04x}\\u{lo:04x}");
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

enum LineState {
    Eof,
    Line,
    Overflow,
}

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    out: &mut Vec<u8>,
    max_bytes: usize,
) -> Result<LineState, String> {
    let mut total = 0usize;
    let mut overflowed = false;
    loop {
        let buf = match reader.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("MCP stdin read error: {e}")),
        };
        if buf.is_empty() {
            return if total == 0 {
                Ok(LineState::Eof)
            } else if overflowed {
                Ok(LineState::Overflow)
            } else {
                Ok(LineState::Line)
            };
        }
        if let Some(nl_pos) = buf.iter().position(|&b| b == b'\n') {
            let take = nl_pos + 1;
            if !overflowed {
                if total.saturating_add(take) > max_bytes {
                    overflowed = true;
                    out.clear();
                } else {
                    out.extend_from_slice(&buf[..take]);
                }
            }
            reader.consume(take);
            return Ok(if overflowed {
                LineState::Overflow
            } else {
                LineState::Line
            });
        }
        let len = buf.len();
        if !overflowed {
            if total.saturating_add(len) > max_bytes {
                overflowed = true;
                out.clear();
            } else {
                out.extend_from_slice(buf);
            }
        }
        total = total.saturating_add(len);
        reader.consume(len);
    }
}

fn trim_line(buf: &[u8]) -> &[u8] {
    let mut s = buf;
    while let Some(&last) = s.last() {
        if last == b'\n' || last == b'\r' {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}
