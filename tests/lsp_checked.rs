#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    reason = "older Clippy versions do not apply allow-expect-in-tests to test helpers"
)]
#![expect(
    clippy::panic,
    reason = "test assertions fail with the returned protocol values"
)]

use std::io::{BufReader, Cursor, ErrorKind};

use dana::db::schema_lock::parse_schema_lock;
use dana::formats::json::{JsonValue, parse_json, to_json_compact};
use dana::lsp::{LspConfig, LspServer, read_lsp_frame, write_lsp_frame};

const URI: &str = "file:///tmp/lsp-checked.dana";
const WHOLE_DOC: &str = r#"{"start":{"line":0,"character":0},"end":{"line":100,"character":0}}"#;

fn request(server: &mut LspServer, method: &str, args: &str) -> JsonValue {
    let message = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/{method}","params":{{"textDocument":{{"uri":"{URI}"}}{args}}}}}"#
    );
    server.handle_message(&message)[0]
        .get("result")
        .expect("request result")
        .clone()
}

fn open_message(text: &str, version: Option<i64>) -> String {
    let version = version.map_or_else(String::new, |v| format!(r#","version":{v}"#));
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{URI}","text":{}{version}}}}}}}"#,
        to_json_compact(&JsonValue::Str(text.to_string()))
    )
}

fn diagnostics(message: &JsonValue) -> &[JsonValue] {
    array(
        message
            .get("params")
            .and_then(|params| params.get("diagnostics"))
            .expect("published diagnostics"),
    )
}

fn array(value: &JsonValue) -> &[JsonValue] {
    let JsonValue::Array(values) = value else {
        panic!("expected array, got {value:?}");
    };
    values
}

fn field<'a>(value: &'a JsonValue, name: &str) -> &'a JsonValue {
    value.get(name).expect(name)
}

fn complete(server: &mut LspServer, text: &str, marker: &str) -> JsonValue {
    let (line, text) = text
        .lines()
        .enumerate()
        .find(|(_, text)| text.contains(marker))
        .expect("cursor marker");
    let offset = text.find(marker).expect("marker") + marker.len();
    let col = text[..offset].encode_utf16().count();
    request(
        server,
        "completion",
        &format!(r#","position":{{"line":{line},"character":{col}}}"#),
    )
}

#[test]
fn column_completion_observes_checked_and_scratch_pipeline_scopes() {
    let mut server = LspServer::new(LspConfig::default());
    let src = r#"module Checked

schema First
  first: Int
end
schema User
  id: Int
  other: Text [pii]
end
fn unrelated(rows: Table(First))
  rows |> where(.first > 0)
end
fn active(rows: Table(User))
  rows |> select(
    key: .id)
  # comment and blank line between stages

    |> where("😀" == "😀" and .key > 0)
end
"#;
    let opened = server.handle_message(&open_message(src, Some(1)));
    assert!(diagnostics(&opened[0]).is_empty(), "{opened:?}");
    let checked = complete(&mut server, src, r#""😀" and .k"#);
    let [key] = array(&checked) else {
        panic!("expected one column, got {checked:?}");
    };
    assert_eq!(field(key, "label").as_str(), Some(".key"));
    let edit = field(key, "textEdit");
    let range = field(edit, "range");
    assert_eq!(field(edit, "newText").as_str(), Some(".key"));
    let start = field(field(range, "start"), "character").as_i64();
    let end = field(field(range, "end"), "character").as_i64();
    assert_eq!(start, Some(30));
    assert_eq!(end, Some(34));

    // The current edit is syntactically incomplete and also renames the projection.
    // Repair the dot token and missing close only in the scratch buffer, not the live document.
    let incomplete = src
        .replace("key: .id", "current: .id")
        .replace(r#"where("😀" == "😀" and .key > 0)"#, "where(.");
    let changed = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{URI}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
        to_json_compact(&JsonValue::Str(incomplete.clone()))
    ));
    assert!(!diagnostics(&changed[0]).is_empty());
    let repaired = complete(&mut server, &incomplete, "    |> where(.");
    let [current] = array(&repaired) else {
        panic!("expected current schema, got {repaired:?}");
    };
    assert_eq!(field(current, "label").as_str(), Some(".current"));

    let eof = incomplete
        .trim_end()
        .strip_suffix("end")
        .expect("function end");
    server.handle_message(&open_message(eof, Some(3)));
    let repaired_at_eof = complete(&mut server, eof, "    |> where(.");
    let [current] = array(&repaired_at_eof) else {
        panic!("expected a schema without a closing delimiter or end: {repaired_at_eof:?}");
    };
    assert_eq!(field(current, "label").as_str(), Some(".current"));

    let invalid = incomplete.replace("current: .id", "current: .missing");
    server.handle_message(&open_message(&invalid, Some(4)));
    assert!(array(&complete(&mut server, &invalid, "    |> where(.")).is_empty());
    let comment = src.replace("# comment and blank line between stages", "# comment .key");
    server.handle_message(&open_message(&comment, Some(5)));
    assert!(array(&complete(&mut server, &comment, "comment .k")).is_empty());
}

#[test]
fn inlay_hint_uses_exact_stage_end_range_and_lexical_database_dialects() {
    let lock = parse_schema_lock(
        r#"version 1

db Local dialect sqlite
  table "users"
    col id: Int pk
    col score: Float tags [pii]
  end
end

db Remote dialect postgres
  table "users"
    col id: Int pk
    col score: Float tags [pii]
  end
end
"#,
    )
    .expect("lock");
    let mut server = LspServer::new(LspConfig {
        schema_lock: Some(lock),
        ..LspConfig::default()
    });
    let src = r#"module Checked
schema User
  id: Int
  score: Float [pii]
end
fn sqlite(db: ReadDB(Local))
  alias = db
  alias.table(User, from: "users") |> select(key: .id) |> where(.key > 0)
end
fn postgres(db: ReadDB(Remote))
  (db.table(User, from: "users") |> group_by(.id)) |> where(.id > 0)
    |> summarize(avg: mean(.score))
    |> suppress_small_groups(min: 5)
end
fn retained(rows: Table(User))
  rows |> group_by(.score) |> summarize(n: count()) |> suppress_small_groups(min: 5)
end
"#;
    let opened = server.handle_message(&open_message(src, None));
    assert!(diagnostics(&opened[0]).is_empty(), "{opened:?}");
    let hints = request(
        &mut server,
        "inlayHint",
        &format!(r#","range":{WHOLE_DOC}"#),
    );
    let labels = array(&hints)
        .iter()
        .map(|h| field(h, "label").as_str().expect("hint label"))
        .collect::<Vec<_>>();
    assert_eq!(labels.len(), 9, "{labels:?}");
    for label in &labels[..2] {
        assert!(label.contains("SQL (sqlite)"), "{labels:?}");
    }
    // The checker commutes the filter through the grouping; first-seen group order
    // blocks the complete aggregate from going to SQL without blocking the filter.
    assert!(
        labels[2].contains("VM") && labels[3].contains("SQL (postgres)"),
        "{labels:?}"
    );
    assert!(
        labels[4].contains("VM") && labels[4].contains("[pii]"),
        "{labels:?}"
    );
    assert!(labels[5].contains("declassifies -> [public]"), "{labels:?}");
    assert!(
        labels[8].contains("[pii]") && !labels[8].contains("declassifies"),
        "{labels:?}"
    );

    let ranged = request(
        &mut server,
        "inlayHint",
        r#","range":{"start":{"line":7,"character":55},"end":{"line":8,"character":0}}"#,
    );
    let [where_hint] = array(&ranged) else {
        panic!("range must select only the inline where stage: {ranged:?}");
    };
    let position = field(where_hint, "position");
    assert_eq!(field(position, "line").as_i64(), Some(7));
    assert_eq!(field(position, "character").as_i64(), Some(73));

    let mut no_lock = LspServer::new(LspConfig::default());
    no_lock.handle_message(&open_message(src, None));
    let unknown = to_json_compact(&request(&mut no_lock, "inlayHint", ""));
    assert!(
        unknown.contains("database dialect unavailable"),
        "{unknown}"
    );
    assert!(!unknown.contains("SQL (postgres)"), "{unknown}");
}

#[test]
fn suppression_completion_and_code_actions_use_checked_sensitivity() {
    let mut server = LspServer::new(LspConfig::default());
    let src = r#"module Checked
schema User
  score: Float [pii]
end
fn report(rows: Table(User), console: Console)
  summary = rows |> summarize(avg: mean(.score))
  console.print_table(summary)
end
"#;
    let opened = server.handle_message(&open_message(src, Some(7)));
    let [diagnostic] = diagnostics(&opened[0]) else {
        panic!("{opened:?}");
    };
    assert_eq!(field(diagnostic, "code").as_str(), Some("E0202"));
    let diag_list = to_json_compact(&JsonValue::Array(vec![diagnostic.clone()]));
    let actions = |server: &mut LspServer, range: &str, kind: &str, diags: &str| {
        request(
            server,
            "codeAction",
            &format!(r#","range":{range},"context":{{"only":["{kind}"],"diagnostics":{diags}}}"#),
        )
    };
    assert!(array(&actions(&mut server, WHOLE_DOC, "refactor", &diag_list)).is_empty());
    assert!(array(&actions(&mut server, WHOLE_DOC, "quickfix", "[]")).is_empty());
    let elsewhere = r#"{"start":{"line":0,"character":0},"end":{"line":1,"character":0}}"#;
    assert!(array(&actions(&mut server, elsewhere, "quickfix", &diag_list)).is_empty());

    let found = actions(&mut server, WHOLE_DOC, "quickfix", &diag_list);
    let [quickfix] = array(&found) else {
        panic!("expected a validated edit, got {found:?}");
    };
    assert_eq!(field(quickfix, "kind").as_str(), Some("quickfix"));
    let [change] = array(field(field(quickfix, "edit"), "documentChanges")) else {
        panic!("{quickfix:?}");
    };
    assert_eq!(
        field(field(change, "textDocument"), "version").as_i64(),
        Some(7)
    );
    let [edit] = array(field(change, "edits")) else {
        panic!("{change:?}");
    };
    let range = field(edit, "range");
    let start = field(range, "start");
    assert_eq!(start, field(range, "end"));
    assert_eq!(field(start, "line").as_i64(), Some(6));
    assert_eq!(field(start, "character").as_i64(), Some(29));
    let insert = field(edit, "newText").as_str().expect("insertion");
    let changed = src.replace(
        "print_table(summary)",
        &format!("print_table(summary{insert})"),
    );
    let reopened = server.handle_message(&open_message(&changed, Some(8)));
    assert!(diagnostics(&reopened[0]).is_empty(), "{reopened:?}");

    let after_suppression = src
        .replace(
            "summarize(avg: mean(.score))",
            "summarize(avg: mean(.score)) |> suppress_small_groups(min: 5)",
        )
        .replace("print_table(summary)", "print_table(summary |> select(.))");
    server.handle_message(&open_message(&after_suppression, Some(9)));
    let completion = complete(&mut server, &after_suppression, "select(.");
    let [avg] = array(&completion) else {
        panic!("{completion:?}");
    };
    assert_eq!(field(avg, "label").as_str(), Some(".avg"));
    assert!(
        !field(avg, "detail")
            .as_str()
            .expect("type detail")
            .contains("pii")
    );
}

#[test]
fn framing_bounds_each_header_read_and_the_total_and_distinguishes_eof() {
    const LIMIT: usize = 8192;
    let huge_line = vec![b'x'; LIMIT * 4];
    let mut buffered = BufReader::with_capacity(31, Cursor::new(huge_line));
    assert_eq!(
        read_lsp_frame(&mut buffered).unwrap_err().kind(),
        ErrorKind::InvalidData
    );
    assert!(buffered.get_ref().position() <= (LIMIT + 31) as u64);

    let huge_header = format!(
        "Content-Length: 2\r\n{}\r\n{{}}",
        "X: abc\r\n".repeat(LIMIT / 8)
    );
    assert_eq!(
        read_lsp_frame(&mut huge_header.as_bytes())
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidData
    );
    assert_eq!(
        read_lsp_frame(&mut &b"Content-Length: 2\r\nX: truncated"[..])
            .unwrap_err()
            .kind(),
        ErrorKind::UnexpectedEof
    );
    assert_eq!(
        read_lsp_frame(&mut &b"Content-Length: 2\r\n\r\n{"[..])
            .unwrap_err()
            .kind(),
        ErrorKind::UnexpectedEof
    );
    assert!(read_lsp_frame(&mut &b""[..]).unwrap().is_none());

    let mut input = Vec::new();
    write_lsp_frame(&mut input, &open_message("module Example\n", Some(1))).unwrap();
    write_lsp_frame(&mut input, &format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/inlayHint","params":{{"textDocument":{{"uri":"{URI}"}},"range":{WHOLE_DOC}}}}}"#,
    )).unwrap();
    let mut out = Vec::new();
    LspServer::new(LspConfig::default())
        .serve_io(Cursor::new(input), &mut out)
        .unwrap();
    let mut stream = out.as_slice();
    let first = parse_json(&read_lsp_frame(&mut stream).unwrap().unwrap()).unwrap();
    assert!(diagnostics(&first).is_empty());
    let second = parse_json(&read_lsp_frame(&mut stream).unwrap().unwrap()).unwrap();
    assert!(array(field(&second, "result")).is_empty());
    assert!(read_lsp_frame(&mut stream).unwrap().is_none());
}
