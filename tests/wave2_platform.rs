use std::fs;
use std::io::{Cursor, Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::process::Command;
use std::thread;
use std::time::Instant;

use dana::base::{FileId, SourceMap};
use dana::check::{check_resolved_with_lock, resolve_module_in_dir};
use dana::formats::json::to_json_compact;
use dana::lineage::{LineageFormat, build_codebase_index, render_index_json, render_lineage};
use dana::lsp::{LspConfig, LspServer, read_lsp_frame, write_lsp_frame};
use dana::syntax::{format_module, parse_module};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w24_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn contextual_schema_keys_and_relations_parse_format_and_validate() -> TestResult {
    let src = "module RelDemo\n\n\
schema Customer\n  \
  id: Int\n  \
  email: Text [pii]\n  \
  key: Text\n  \
  key .id\n  \
  has_many orders: Order on .customer_id\n\
end\n\n\
schema Order\n  \
  order_id: Int\n  \
  customer_id: Int\n  \
  amount: Int\n  \
  key (.order_id, .customer_id)\n  \
  belongs_to customer: Customer on .customer_id\n\
end\n";

    let mut sm = SourceMap::new();
    let fid = sm.add_file("rel.dana".to_string(), src.to_string());
    let parsed = parse_module(fid, src).map_err(|d| d.message().to_string())?;
    let formatted = format_module(&parsed);
    assert!(formatted.contains("key .id"));
    assert!(formatted.contains("key (.order_id, .customer_id)"));
    assert!(formatted.contains("has_many orders: Order on .customer_id"));
    assert!(formatted.contains("belongs_to customer: Customer on .customer_id"));
    // Round-trip format idempotency
    let reparsed = parse_module(FileId(1), &formatted).map_err(|d| d.message().to_string())?;
    assert_eq!(format_module(&reparsed), formatted);

    // Type/relation validation succeeds on valid columns & schemas
    let resolved = resolve_module_in_dir(fid, parsed, None, None, &mut sm)
        .map_err(|ds| ds[0].message().to_string())?;
    check_resolved_with_lock(&resolved, &sm, None).map_err(|ds| ds[0].message().to_string())?;

    // Invalid key column must be rejected
    let bad_src = "module BadRel\nschema S\n  id: Int\n  key .nope\nend\n";
    let mut sm2 = SourceMap::new();
    let fid2 = sm2.add_file("bad.dana".to_string(), bad_src.to_string());
    let p2 = parse_module(fid2, bad_src).map_err(|d| d.message().to_string())?;
    let r2 = resolve_module_in_dir(fid2, p2, None, None, &mut sm2)
        .map_err(|ds| ds[0].message().to_string())?;
    assert!(check_resolved_with_lock(&r2, &sm2, None).is_err());
    Ok(())
}

#[test]
fn lsp_protocol_diagnostics_hover_inlay_completion_actions_and_codelens() -> TestResult {
    let dir = temp_dir("lsp");
    let mut server = LspServer::new(LspConfig {
        work_dir: dir.clone(),
        ..LspConfig::default()
    });

    let init =
        server.handle_message(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
    assert_eq!(init.len(), 1);
    assert!(to_json_compact(&init[0]).contains("\"inlayHintProvider\":true"));

    let doc_text = "module Demo\nschema User\n  id: Int\n  email: Text [pii]\nend\nfn f(users: Table(User))\n  users\n    |> where(.id > 0)\nend\ntest \"smoke\"\n  assert 1 == 1\nend\n";
    let t0 = Instant::now();
    let open_msg = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file://{}/demo.dana","text":{}}}}}}}"#,
        dir.display(),
        to_json_compact(&dana::formats::json::JsonValue::Str(doc_text.to_string()))
    );
    let diag_notifs = server.handle_message(&open_msg);
    assert!(t0.elapsed().as_millis() < 200, "LSP didOpen must be fast");
    assert_eq!(diag_notifs.len(), 1);
    assert!(to_json_compact(&diag_notifs[0]).contains("publishDiagnostics"));

    let uri = format!("file://{}/demo.dana", dir.display());
    let hover = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":3,"character":4}}}}}}"#
    ));
    assert!(to_json_compact(&hover[0]).contains("[pii]"));

    let comp = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/completion","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":7,"character":15}}}}}}"#
    ));
    assert!(to_json_compact(&comp[0]).contains(".email"));

    let hints = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/inlayHint","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    ));
    assert!(to_json_compact(&hints[0]).contains("SQL-eligible"));

    let lenses = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/codeLens","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    ));
    assert!(to_json_compact(&lenses[0]).contains("Run test"));

    // Verify Content-Length framing round-trip via serve_io
    let mut framed_in = Vec::new();
    write_lsp_frame(
        &mut framed_in,
        r#"{"jsonrpc":"2.0","id":9,"method":"shutdown","params":{}}"#,
    )
    .map_err(|e| e.to_string())?;
    let mut framed_out = Vec::new();
    server
        .serve_io(Cursor::new(framed_in), &mut framed_out)
        .map_err(|e| e.to_string())?;
    let mut out_cur = Cursor::new(framed_out);
    let reply = read_lsp_frame(&mut out_cur)
        .map_err(|e| e.to_string())?
        .ok_or("missing LSP framed reply")?;
    assert!(reply.contains("\"id\":9"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn lineage_index_and_modb_schema_sync() -> TestResult {
    let dir = temp_dir("lineage");
    let script = dir.join("app.dana");
    fs::write(
        &script,
        "module App\n\
         schema Customer\n\
           id: Int\n\
           email: Text [pii]\n\
           key .id\n\
           has_many orders: Order on .customer_id\n\
         end\n\
         schema Order\n\
           id: Int\n\
           customer_id: Int\n\
           belongs_to customer: Customer on .customer_id\n\
         end\n\
         fn export_orders(orders: Table(Order), out: WriteFiles(\"out/\")) : Unit\n\
           Unit\n\
         end\n",
    )
    .map_err(|e| e.to_string())?;

    let idx = build_codebase_index(std::slice::from_ref(&script))?;
    let mmd = render_lineage(&idx, LineageFormat::Mermaid);
    assert!(
        mmd.contains("graph LR")
            && mmd.contains("email[pii]")
            && mmd.contains("has_many .customer_id")
    );
    let ol = render_lineage(&idx, LineageFormat::OpenLineage);
    assert!(ol.contains("OpenLineage.json") && !ol.contains("\"name\":\"Customer\""));
    let ij = render_index_json(&idx);
    assert!(ij.contains("\"keys\":[[\"id\"]]") && ij.contains("\"belongs_to\""));

    // Mock local MoDB `/describe` HTTP server -> `dana schema-sync --modb`
    let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let srv = thread::spawn(move || {
        if let Ok((mut s, _)) = listener.accept() {
            let mut req = Vec::new();
            let mut chunk = [0u8; 512];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                match s.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => req.extend_from_slice(&chunk[..n]),
                }
            }
            let body = r#"{"tables":[{"name":"students","columns":[{"name":"id","type":"int","primary_key":true},{"name":"email","type":"text","tags":["pii","ferpa"]}]}]}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = s.write_all(resp.as_bytes());
            let _ = s.flush();
            let _ = s.shutdown(std::net::Shutdown::Write);
        }
    });

    let lock_out = dir.join("modb.schema.lock");
    let sync = Command::new(dana_bin())
        .args([
            "schema-sync",
            "--modb",
            &format!("Campus=http://127.0.0.1:{port}/describe"),
            "--out",
            &lock_out.display().to_string(),
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    let _ = srv.join();
    assert!(
        sync.status.success(),
        "schema-sync --modb failed: {}",
        String::from_utf8_lossy(&sync.stderr)
    );
    let lock_text = fs::read_to_string(&lock_out).map_err(|e| e.to_string())?;
    assert!(
        lock_text.contains("db Campus")
            && lock_text.contains("table \"students\"")
            && lock_text.contains("pii")
            && lock_text.contains("ferpa"),
        "expected preserved MoDB sensitivity tags in schema.lock:\n{lock_text}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
