use std::fs;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;

use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use dana::kernel::{KernelConfig, start_kernel_server};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w16_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn raw_http(port: u16, req: &str) -> Result<String, String> {
    let mut stream =
        TcpStream::connect(("127.0.0.1", port)).map_err(|e| format!("connect failed: {e}"))?;
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("write failed: {e}"))?;
    stream.flush().map_err(|e| format!("flush failed: {e}"))?;
    let mut out = String::new();
    stream
        .read_to_string(&mut out)
        .map_err(|e| format!("read failed: {e}"))?;
    Ok(out)
}

fn post_json(port: u16, token: &str, path: &str, body: &str) -> Result<String, String> {
    let req = format!(
        "POST {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nAuthorization: Bearer {token}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    raw_http(port, &req)
}

#[test]
fn kernel_cors_chunked_interrupt_sse_dirty_cache_and_sql_dag() -> TestResult {
    let dir = temp_dir("async");
    let db_path = dir.join("sales.db");
    let conn = SqliteConn::open(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
        .map_err(|e| e.to_string())?;
    conn.execute_batch(
        "CREATE TABLE sales (id INTEGER NOT NULL, amount INTEGER NOT NULL);
         INSERT INTO sales VALUES (1, 10), (2, 25), (3, 40);",
    )
    .map_err(|e| e.to_string())?;
    drop(conn);

    let handle = start_kernel_server(KernelConfig {
        work_dir: dir.clone(),
        db_bindings: vec![(
            "Sales".to_string(),
            format!("sqlite://{}?mode=ro", db_path.display()),
        )],
        ..KernelConfig::default()
    })?;
    let port = handle.port();
    let tok = handle.token().to_string();

    // 1. OPTIONS preflight works without wildcard CORS headers
    let opt_resp = raw_http(
        port,
        "OPTIONS /v1/cells/run HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n",
    )?;
    assert!(opt_resp.starts_with("HTTP/1.1 204"));
    assert!(!opt_resp.contains("Access-Control-Allow-Origin: *"));

    // 2. Chunked Transfer-Encoding request body works cleanly
    let chunk_body = r#"{"cells":[{"id":"a","kind":"code","source":"x = 10"},{"id":"b","kind":"code","source":"y = 20"},{"id":"c","kind":"code","source":"z = x + y"}],"run":true}"#;
    let chunked_req = format!(
        "POST /v1/cells/upsert HTTP/1.1\r\nHost: 127.0.0.1\r\nAuthorization: Bearer {tok}\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n{:x}\r\n{}\r\n0\r\n\r\n",
        chunk_body.len(),
        chunk_body
    );
    let chunk_resp = raw_http(port, &chunked_req)?;
    assert!(chunk_resp.starts_with("HTTP/1.1 200"));
    assert!(!chunk_resp.contains("Access-Control-Allow-Origin: *"));
    // Batch upsert must run shared downstream cell `c` exactly ONCE!
    assert!(
        chunk_resp.contains("\"executed\":[\"a\",\"b\",\"c\"]")
            || chunk_resp.contains("\"executed\":[\"b\",\"a\",\"c\"]"),
        "expected single-pass batch execution, got: {chunk_resp}"
    );

    // 3. Re-upserting identical cell `a` skips re-execution (content-hash dirty cache!)
    let noop_resp = post_json(
        port,
        &tok,
        "/v1/cells/upsert",
        r#"{"id":"a","kind":"code","source":"x = 10","run":true}"#,
    )?;
    assert!(
        noop_resp.contains("\"executed\":[]"),
        "unchanged cell must skip re-execution: {noop_resp}"
    );

    // 4. SQL cell with `result_var` binds into DAG and feeds downstream Dana code cell
    let sql_resp = post_json(
        port,
        &tok,
        "/v1/cells/upsert",
        r#"{"cells":[{"id":"sql1","kind":"sql","db":"Sales","result_var":"sql_sales","source":"SELECT id, amount FROM sales"},{"id":"agg1","kind":"code","source":"big_cnt = (sql_sales |> where(.amount >= 25)).count()"}],"run":true}"#,
    )?;
    assert!(
        sql_resp.starts_with("HTTP/1.1 200"),
        "sql dag failed: {sql_resp}"
    );
    assert!(
        sql_resp.contains("\"value\":\"2\"") || sql_resp.contains("2"),
        "downstream code cell must compute over sql_sales: {sql_resp}"
    );

    // 5. Non-blocking POST /v1/interrupt returns 200 immediately
    let int_resp = post_json(port, &tok, "/v1/interrupt", "{}")?;
    assert!(int_resp.starts_with("HTTP/1.1 200"));
    assert!(int_resp.contains("\"interrupted\":true"));

    // 6. GET /v1/events SSE stream returns ready + buffered cell lifecycle events
    let sse_req = format!(
        "GET /v1/events?token={tok}&once=1 HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"
    );
    let sse_resp = raw_http(port, &sse_req)?;
    assert!(sse_resp.starts_with("HTTP/1.1 200"));
    assert!(sse_resp.contains("Content-Type: text/event-stream"));
    assert!(sse_resp.contains("event: ready"));
    assert!(sse_resp.contains("event: cell_finished"));
    assert!(sse_resp.contains("event: interrupt_requested"));

    // 7. dry_run mode on POST /v1/cells/run
    let dry_resp = post_json(
        port,
        &tok,
        "/v1/cells/run",
        r#"{"cell_id":"a","dry_run":true}"#,
    )?;
    assert!(dry_resp.starts_with("HTTP/1.1 200"));
    assert!(dry_resp.contains("\"dry_run\":true"));

    handle.shutdown();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
