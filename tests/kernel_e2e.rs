//! End-to-end integration tests for the zero-crate `dana kernel` server, reactive DAG
//! caching (`Arc<VmTable>`), privacy/FERPA redaction, path confinement, MoDB `/describe` attach,
//! SQLite pushdown/explain, verified `.dana` / HTML / Markdown exports, and `dana run --json`.

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use dana::base::SourceMap;
use dana::check::{check_resolved, parse_policy, resolve_module_in_dir};
use dana::core::syntax::TagSet;
use dana::ffi::{SqliteConn, SqliteOpenMode};
use dana::formats::json::{JsonValue, parse_json, to_json_compact};
use dana::kernel::protocol::{json_arr, json_bool, json_obj, json_str, json_usize};
use dana::kernel::{KernelConfig, start_kernel_server};
use dana::syntax::{format_module, parse_module};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn make_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "dana_kernel_test_{prefix}_{}_{}_{}",
        std::process::id(),
        nanos,
        seq
    ));
    fs::create_dir_all(&dir).map_err(|e| format!("create temp test dir: {e}"))?;
    Ok(dir)
}

struct HttpResp {
    status: u16,
    content_type: String,
    body: String,
}

impl HttpResp {
    fn json(&self) -> Result<JsonValue, String> {
        parse_json(&self.body).map_err(|e| {
            format!(
                "expected valid JSON response ({}): {e}\nbody={}",
                self.status, self.body
            )
        })
    }
}

fn http_call(
    base_url: &str,
    method: &str,
    path: &str,
    token: Option<&str>,
    body: Option<&str>,
) -> Result<HttpResp, String> {
    let authority = base_url
        .strip_prefix("http://")
        .ok_or_else(|| format!("expected http:// URL, got {base_url}"))?;
    let mut stream = TcpStream::connect(authority).map_err(|e| format!("connect kernel: {e}"))?;
    stream
        .set_read_timeout(Some(Duration::from_secs(30)))
        .map_err(|e| format!("set read timeout: {e}"))?;

    let payload = body.unwrap_or("");
    let mut req = format!("{method} {path} HTTP/1.1\r\nHost: {authority}\r\nConnection: close\r\n");
    if let Some(tok) = token {
        req.push_str(&format!("Authorization: Bearer {tok}\r\n"));
    }
    if body.is_some() {
        req.push_str("Content-Type: application/json\r\n");
        req.push_str(&format!("Content-Length: {}\r\n", payload.len()));
    }
    req.push_str("\r\n");
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("write request head: {e}"))?;
    if !payload.is_empty() {
        stream
            .write_all(payload.as_bytes())
            .map_err(|e| format!("write request body: {e}"))?;
    }
    stream.flush().map_err(|e| format!("flush: {e}"))?;

    let mut reader = BufReader::new(stream);
    let mut status_line = String::new();
    reader
        .read_line(&mut status_line)
        .map_err(|e| format!("read status line: {e}"))?;
    let status = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse::<u16>().ok())
        .ok_or_else(|| format!("malformed HTTP status line `{status_line}`"))?;

    let mut content_length = 0usize;
    let mut content_type = String::new();
    loop {
        let mut hline = String::new();
        reader
            .read_line(&mut hline)
            .map_err(|e| format!("read header: {e}"))?;
        let trimmed = hline.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_length = v.trim().parse().unwrap_or(0);
            } else if k.trim().eq_ignore_ascii_case("content-type") {
                content_type = v.trim().to_string();
            }
        }
    }
    let mut body_bytes = vec![0u8; content_length];
    if content_length > 0 {
        reader
            .read_exact(&mut body_bytes)
            .map_err(|e| format!("read body: {e}"))?;
    }
    let body_str =
        String::from_utf8(body_bytes).map_err(|e| format!("response body not UTF-8: {e}"))?;
    Ok(HttpResp {
        status,
        content_type,
        body: body_str,
    })
}

fn post_json(url: &str, path: &str, tok: &str, body: &JsonValue) -> Result<HttpResp, String> {
    http_call(url, "POST", path, Some(tok), Some(&to_json_compact(body)))
}

fn find_cell<'a>(cells: &'a [JsonValue], id: &str) -> Result<&'a JsonValue, String> {
    cells
        .iter()
        .find(|c| c.get("id").and_then(JsonValue::as_str) == Some(id))
        .ok_or_else(|| format!("cell `{id}` missing in response"))
}

fn as_array<'a>(val: &'a JsonValue, ctx: &str) -> Result<&'a [JsonValue], String> {
    match val {
        JsonValue::Array(arr) => Ok(arr.as_slice()),
        other => Err(format!("expected JSON array for {ctx}, got {other:?}")),
    }
}

#[test]
fn health_bearer_auth_ready_file_and_path_confinement() -> Result<(), String> {
    let dir = make_temp_dir("auth")?;
    let ready_file = dir.join("ready.json");
    let cfg = KernelConfig {
        work_dir: dir.clone(),
        ready_file: Some(ready_file.clone()),
        ..KernelConfig::default()
    };
    let handle = start_kernel_server(cfg)?;

    let ready_raw = fs::read_to_string(&ready_file).map_err(|e| format!("read ready file: {e}"))?;
    let ready_json = parse_json(&ready_raw).map_err(|e| format!("parse ready json: {e}"))?;
    assert_eq!(
        ready_json.get("url").and_then(JsonValue::as_str),
        Some(handle.url())
    );
    assert_eq!(
        ready_json.get("token").and_then(JsonValue::as_str),
        Some(handle.token())
    );

    let health = http_call(handle.url(), "GET", "/v1/health", None, None)?;
    assert_eq!(health.status, 200);
    assert_eq!(health.json()?.get("ok"), Some(&JsonValue::Bool(true)));

    assert_eq!(
        http_call(handle.url(), "GET", "/v1/state", None, None)?.status,
        401
    );
    assert_eq!(
        http_call(handle.url(), "GET", "/v1/state", Some("wrong-token"), None)?.status,
        401
    );
    assert_eq!(
        http_call(handle.url(), "GET", "/v1/state", Some(handle.token()), None)?.status,
        200
    );

    let esc_infer = post_json(
        handle.url(),
        "/v1/infer-schema",
        handle.token(),
        &json_obj(vec![("path", json_str("../etc/passwd"))]),
    )?;
    assert!(matches!(esc_infer.status, 400 | 403));

    let abs_attach = post_json(
        handle.url(),
        "/v1/sources/attach",
        handle.token(),
        &json_obj(vec![
            ("id", json_str("bad")),
            ("kind", json_str("file")),
            ("path", json_str("/etc/passwd")),
        ]),
    )?;
    assert!(matches!(abs_attach.status, 400 | 403));

    let bad_cell = post_json(
        handle.url(),
        "/v1/cells/upsert",
        handle.token(),
        &json_obj(vec![
            ("id", json_str("bad")),
            (
                "source",
                json_str("x = untyped.read_csv(\"../secret.csv\")"),
            ),
            ("run", json_bool(true)),
        ]),
    )?;
    assert_eq!(bad_cell.status, 200);
    let resp_json = bad_cell.json()?;
    let cells_val = resp_json
        .get("state")
        .and_then(|s| s.get("cells"))
        .ok_or_else(|| "missing state.cells".to_string())?;
    let cells_arr = as_array(cells_val, "state.cells")?;
    assert_eq!(
        cells_arr[0].get("status").and_then(JsonValue::as_str),
        Some("error")
    );

    handle.shutdown();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn reactive_dag_100k_csv_cache_pagination_sort_filter_and_profile() -> Result<(), String> {
    let dir = make_temp_dir("100k_dag")?;
    let csv_path = dir.join("big.csv");
    {
        let mut f = fs::File::create(&csv_path).map_err(|e| format!("create big.csv: {e}"))?;
        writeln!(f, "id,region,amount").map_err(|e| format!("write header: {e}"))?;
        let regions = ["North", "South", "East", "West"];
        for i in 0..100_000usize {
            writeln!(
                f,
                "{i},{},{:.2}",
                regions[i % 4],
                ((i % 97) + 1) as f64 * 1.25
            )
            .map_err(|e| format!("write csv row: {e}"))?;
        }
    }

    let handle = start_kernel_server(KernelConfig {
        work_dir: dir.clone(),
        ..KernelConfig::default()
    })?;
    let url = handle.url().to_string();
    let tok = handle.token().to_string();

    let up1 = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![
            (
                "cells",
                json_arr(vec![
                    json_obj(vec![
                        ("id", json_str("c1")),
                        ("source", json_str("sales = untyped.read_csv(\"big.csv\")")),
                    ]),
                    json_obj(vec![
                        ("id", json_str("c2")),
                        (
                            "source",
                            json_str(
                                "agg = sales |> group_by(.region) |> summarize(n: count(), total: sum(.amount)) |> sort_by(.region)",
                            ),
                        ),
                    ]),
                ]),
            ),
            ("run", json_bool(false)),
        ]),
    )?;
    assert_eq!(up1.status, 200);

    let run1 = post_json(
        &url,
        "/v1/cells/run",
        &tok,
        &json_obj(vec![("cell_id", json_str("c1"))]),
    )?;
    assert_eq!(run1.status, 200);
    let r1j = run1.json()?;
    let exec_val = r1j
        .get("executed_ids")
        .ok_or_else(|| "missing executed_ids".to_string())?;
    let exec1: Vec<&str> = as_array(exec_val, "executed_ids")?
        .iter()
        .filter_map(JsonValue::as_str)
        .collect();
    assert_eq!(exec1, vec!["c1", "c2"]);

    // Updating only c2 runs ONLY c2 while keeping c1.exec_count == 1 (Arc<VmTable> cache hit).
    let up2 = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![
            ("id", json_str("c2")),
            (
                "source",
                json_str(
                    "agg = sales |> group_by(.region) |> summarize(n: count(), top: max(.amount)) |> sort_by(.region)",
                ),
            ),
            ("run", json_bool(true)),
        ]),
    )?;
    assert_eq!(up2.status, 200);
    let up2_json = up2.json()?;
    let cells_val = up2_json
        .get("state")
        .and_then(|s| s.get("cells"))
        .ok_or_else(|| "missing state.cells".to_string())?;
    let cells = as_array(cells_val, "state.cells")?;
    let c1 = find_cell(cells, "c1")?;
    let c2 = find_cell(cells, "c2")?;
    assert_eq!(c1.get("exec_count").and_then(JsonValue::as_i64), Some(1));
    assert_eq!(c1.get("status").and_then(JsonValue::as_str), Some("ok"));
    assert_eq!(c2.get("exec_count").and_then(JsonValue::as_i64), Some(2));
    assert_eq!(c2.get("status").and_then(JsonValue::as_str), Some("ok"));

    let page = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![
            ("cell_id", json_str("c1")),
            ("offset", json_usize(50_000)),
            ("limit", json_usize(25)),
        ]),
    )?;
    assert_eq!(page.status, 200);
    let pj = page.json()?;
    assert_eq!(
        pj.get("total_rows").and_then(JsonValue::as_i64),
        Some(100_000)
    );
    let rows_val = pj.get("rows").ok_or_else(|| "missing rows".to_string())?;
    let rows_arr = as_array(rows_val, "rows")?;
    assert_eq!(rows_arr.len(), 25);
    let first_row = as_array(&rows_arr[0], "row[0]")?;
    assert_eq!(first_row[0].as_i64(), Some(50_000));

    let filtered_page = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![
            ("cell_id", json_str("c1")),
            ("offset", json_usize(0)),
            ("limit", json_usize(5)),
            ("sort_by", json_str("id")),
            ("sort_dir", json_str("desc")),
            (
                "filters",
                json_arr(vec![json_obj(vec![
                    ("column", json_str("region")),
                    ("op", json_str("eq")),
                    ("value", json_str("North")),
                ])]),
            ),
        ]),
    )?;
    assert_eq!(filtered_page.status, 200);
    assert_eq!(
        filtered_page
            .json()?
            .get("filtered_rows")
            .and_then(JsonValue::as_i64),
        Some(25_000)
    );

    let prof = post_json(
        &url,
        "/v1/cells/profile",
        &tok,
        &json_obj(vec![("cell_id", json_str("c1"))]),
    )?;
    assert_eq!(prof.status, 200);
    let prof_j = prof.json()?;
    assert_eq!(prof_j.get("redacted"), Some(&JsonValue::Bool(false)));
    assert!(prof_j.get("columns").is_some());

    let dup = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![
            ("id", json_str("dup_cell")),
            ("source", json_str("sales = 123")),
        ]),
    )?;
    assert_eq!(dup.status, 400);

    let cyc = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![(
            "cells",
            json_arr(vec![
                json_obj(vec![
                    ("id", json_str("ca")),
                    ("source", json_str("xa = xb + 1")),
                ]),
                json_obj(vec![
                    ("id", json_str("cb")),
                    ("source", json_str("xb = xa + 1")),
                ]),
            ]),
        )]),
    )?;
    assert_eq!(cyc.status, 400);
    let cyc_j = cyc.json()?;
    let cyc_msg = cyc_j.get("error").and_then(JsonValue::as_str).unwrap_or("");
    assert!(
        cyc_msg.contains("ca") && cyc_msg.contains("cb"),
        "{cyc_msg}"
    );

    handle.shutdown();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn sqlite_attach_sql_cell_explain_modb_attach_chart_and_verified_exports() -> Result<(), String> {
    let dir = make_temp_dir("db_modb_export")?;
    let db_path = dir.join("sales.sqlite");
    {
        let conn = SqliteConn::open(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
            .map_err(|e| e.message)?;
        conn.execute_batch(
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, region TEXT NOT NULL, amount INTEGER NOT NULL);
             INSERT INTO orders VALUES (1, 'West', 40), (2, 'West', 60), (3, 'East', 25);",
        )
        .map_err(|e| e.message)?;
    }

    let modb_listener =
        TcpListener::bind("127.0.0.1:0").map_err(|e| format!("bind mock modb: {e}"))?;
    let modb_port = modb_listener
        .local_addr()
        .map_err(|e| format!("mock local addr: {e}"))?
        .port();
    let modb_url = format!("http://127.0.0.1:{modb_port}");
    thread::spawn(move || {
        if let Ok((mut stream, _)) = modb_listener.accept() {
            let mut buf = [0u8; 1024];
            let _ = stream.read(&mut buf);
            let body = r#"{"collections":[{"name":"events","fields":[{"name":"id","type":"Int"},{"name":"email","type":"Text","tags":["pii"]},{"name":"score","type":"Float"}]}]}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                body.len(),
                body
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });

    let handle = start_kernel_server(KernelConfig {
        work_dir: dir.clone(),
        ..KernelConfig::default()
    })?;
    let url = handle.url().to_string();
    let tok = handle.token().to_string();

    let attach_db = post_json(
        &url,
        "/v1/sources/attach",
        &tok,
        &json_obj(vec![
            ("id", json_str("SalesDb")),
            ("kind", json_str("db")),
            ("uri", json_str("sqlite://sales.sqlite")),
        ]),
    )?;
    assert_eq!(
        attach_db.status, 200,
        "attach db failed: {}",
        attach_db.body
    );

    let attach_modb = post_json(
        &url,
        "/v1/sources/attach",
        &tok,
        &json_obj(vec![
            ("id", json_str("AppEvents")),
            ("kind", json_str("modb")),
            ("url", json_str(&modb_url)),
        ]),
    )?;
    assert_eq!(
        attach_modb.status, 200,
        "attach modb failed: {}",
        attach_modb.body
    );
    assert!(attach_modb.body.contains("email: Text [pii]"));

    let up = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![
            (
                "cells",
                json_arr(vec![
                    json_obj(vec![
                        ("id", json_str("note")),
                        ("kind", json_str("markdown")),
                        ("source", json_str("Quarterly Sales Summary")),
                    ]),
                    json_obj(vec![
                        ("id", json_str("summary")),
                        (
                            "source",
                            json_str(
                                "agg = SalesDb.table(\"orders\") |> where(.amount > 10) |> group_by(.region) |> summarize(n: count(), total: sum(.amount)) |> sort_by(.region)",
                            ),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("chart")),
                        (
                            "source",
                            json_str(
                                "agg |> chart_bar(x: .region, y: .total, title: \"Sales by Region\")",
                            ),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("sql_ok")),
                        ("kind", json_str("sql")),
                        ("db", json_str("SalesDb")),
                        (
                            "source",
                            json_str(
                                "SELECT region, SUM(amount) AS total FROM orders GROUP BY region ORDER BY region",
                            ),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("sql_bad")),
                        ("kind", json_str("sql")),
                        ("db", json_str("SalesDb")),
                        ("source", json_str("DELETE FROM orders")),
                    ]),
                ]),
            ),
            ("run", json_bool(true)),
        ]),
    )?;
    assert_eq!(up.status, 200);
    let up_json = up.json()?;
    let cells_val = up_json
        .get("state")
        .and_then(|s| s.get("cells"))
        .ok_or_else(|| "missing state.cells".to_string())?;
    let cells = as_array(cells_val, "state.cells")?;
    assert_eq!(
        find_cell(cells, "summary")?
            .get("status")
            .and_then(JsonValue::as_str),
        Some("ok"),
        "summary: {:?}",
        find_cell(cells, "summary")?
    );
    assert_eq!(
        find_cell(cells, "chart")?
            .get("status")
            .and_then(JsonValue::as_str),
        Some("ok"),
        "chart: {:?}",
        find_cell(cells, "chart")?
    );
    assert_eq!(
        find_cell(cells, "sql_ok")?
            .get("status")
            .and_then(JsonValue::as_str),
        Some("ok"),
        "sql_ok: {:?}",
        find_cell(cells, "sql_ok")?
    );
    assert_eq!(
        find_cell(cells, "sql_bad")?
            .get("status")
            .and_then(JsonValue::as_str),
        Some("error"),
        "sql_bad: {:?}",
        find_cell(cells, "sql_bad")?
    );

    let expl = post_json(
        &url,
        "/v1/explain",
        &tok,
        &json_obj(vec![("cell_id", json_str("summary"))]),
    )?;
    assert_eq!(expl.status, 200, "explain failed: {}", expl.body);
    let expl_j = expl.json()?;
    let report = expl_j
        .get("report")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "missing explain report".to_string())?;
    assert!(report.contains("SELECT"), "{report}");

    let svg_resp = http_call(&url, "GET", "/v1/cells/chart/chart.svg", Some(&tok), None)?;
    assert_eq!(svg_resp.status, 200);
    assert!(svg_resp.content_type.contains("image/svg+xml"));
    assert!(svg_resp.body.contains("<svg"));
    assert!(svg_resp.body.contains("Sales by Region"));

    let _ = post_json(
        &url,
        "/v1/cells/delete",
        &tok,
        &json_obj(vec![("cell_id", json_str("sql_bad"))]),
    )?;

    let exp_dana = post_json(
        &url,
        "/v1/export",
        &tok,
        &json_obj(vec![
            ("format", json_str("dana")),
            ("module_name", json_str("SalesAudit")),
            ("write_path", json_str("sales_audit.dana")),
        ]),
    )?;
    assert_eq!(
        exp_dana.status, 200,
        "dana export failed: {}",
        exp_dana.body
    );
    let exp_j = exp_dana.json()?;
    let dana_src = exp_j
        .get("content")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "missing dana export content".to_string())?;
    let mut sm = SourceMap::new();
    let fid = sm.add_file("sales_audit.dana".to_string(), dana_src.to_string());
    let parsed = parse_module(fid, dana_src).map_err(|d| format!("parse exported: {d:?}"))?;
    assert_eq!(
        format_module(&parsed),
        dana_src,
        "export must be canonically formatted"
    );
    let resolved = resolve_module_in_dir(fid, parsed, Some(&dir), None, &mut sm)
        .map_err(|ds| format!("resolve exported: {ds:?}"))?;
    check_resolved(&resolved, &sm).map_err(|ds| format!("check exported: {ds:?}"))?;

    let exp_html = post_json(
        &url,
        "/v1/export",
        &tok,
        &json_obj(vec![("format", json_str("html"))]),
    )?;
    assert_eq!(exp_html.status, 200);
    assert!(exp_html.body.contains("<!doctype html>") && exp_html.body.contains("<svg"));

    let exp_md = post_json(
        &url,
        "/v1/export",
        &tok,
        &json_obj(vec![("format", json_str("markdown"))]),
    )?;
    assert_eq!(exp_md.status, 200);
    assert!(exp_md.body.contains("# DanaBook Report"));

    handle.shutdown();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn adversarial_pii_and_ferpa_redaction_across_all_kernel_routes() -> Result<(), String> {
    let dir = make_temp_dir("ferpa_privacy")?;
    fs::write(
        dir.join("students.csv"),
        "ssn,gpa,major\nSSN-999-SECRET,3.987,CS\nSSN-888-HIDDEN,3.654,Math\n",
    )
    .map_err(|e| format!("write students.csv: {e}"))?;

    let mut sm = SourceMap::new();
    let pfid = sm.add_file("dana.policy", "version 1\nforbid repl_show_sensitive\n");
    let policy = parse_policy(pfid, "version 1\nforbid repl_show_sensitive\n")
        .map_err(|d| format!("parse policy: {d:?}"))?;
    let blocked = start_kernel_server(KernelConfig {
        work_dir: dir.clone(),
        policy: Some(policy.clone()),
        show_sensitive: TagSet::of_list(vec!["pii".to_string()]),
        ..KernelConfig::default()
    });
    assert!(blocked.is_err());

    let handle = start_kernel_server(KernelConfig {
        work_dir: dir.clone(),
        policy: Some(policy),
        ..KernelConfig::default()
    })?;
    let url = handle.url().to_string();
    let tok = handle.token().to_string();

    let setup = post_json(
        &url,
        "/v1/cells/upsert",
        &tok,
        &json_obj(vec![
            (
                "cells",
                json_arr(vec![
                    json_obj(vec![
                        ("id", json_str("schema_def")),
                        (
                            "source",
                            json_str(
                                "schema Student\n  ssn: Text [pii]\n  gpa: Float [ferpa]\n  major: Text\nend",
                            ),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("raw_students")),
                        (
                            "source",
                            json_str(
                                "(students, _) = try files.read_csv(\"students.csv\", as: Student)",
                            ),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("filtered_students")),
                        (
                            "source",
                            json_str("tainted = students |> where(.ssn != \"none\")"),
                        ),
                    ]),
                    json_obj(vec![
                        ("id", json_str("prof_students")),
                        ("source", json_str("students.profile()")),
                    ]),
                    json_obj(vec![
                        ("id", json_str("tainted_chart")),
                        (
                            "source",
                            json_str(
                                "tainted |> group_by(.major) |> summarize(n: count()) |> chart_bar(x: .major, y: .n, title: \"Leaky\")",
                            ),
                        ),
                    ]),
                ]),
            ),
            ("run", json_bool(true)),
        ]),
    )?;
    assert_eq!(setup.status, 200);
    for secret in ["SSN-999-SECRET", "SSN-888-HIDDEN", "3.987", "3.654"] {
        assert!(
            !setup.body.contains(secret),
            "secret `{secret}` leaked in upsert/run body: {}",
            setup.body
        );
    }

    let rows_raw = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![("cell_id", json_str("raw_students"))]),
    )?;
    assert_eq!(rows_raw.status, 200);
    assert!(rows_raw.body.contains("[REDACTED:pii]"));
    assert!(rows_raw.body.contains("[REDACTED:ferpa]"));
    assert!(!rows_raw.body.contains("SSN-999-SECRET"));
    assert!(!rows_raw.body.contains("3.987"));

    let sort_pii = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![
            ("cell_id", json_str("raw_students")),
            ("sort_by", json_str("ssn")),
        ]),
    )?;
    assert_eq!(sort_pii.status, 403);

    let filter_ferpa = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![
            ("cell_id", json_str("raw_students")),
            (
                "filters",
                json_arr(vec![json_obj(vec![
                    ("column", json_str("gpa")),
                    ("op", json_str("gt")),
                    ("value", json_str("3.0")),
                ])]),
            ),
        ]),
    )?;
    assert_eq!(filter_ferpa.status, 403);

    let search_tainted = post_json(
        &url,
        "/v1/cells/rows",
        &tok,
        &json_obj(vec![
            ("cell_id", json_str("filtered_students")),
            ("search", json_str("CS")),
        ]),
    )?;
    assert_eq!(search_tainted.status, 403);

    let prof_resp = post_json(
        &url,
        "/v1/cells/profile",
        &tok,
        &json_obj(vec![("cell_id", json_str("prof_students"))]),
    )?;
    assert_eq!(prof_resp.status, 200);
    assert!(!prof_resp.body.contains("SSN-999-SECRET"));
    assert!(!prof_resp.body.contains("3.987"));

    let chart_resp = http_call(
        &url,
        "GET",
        "/v1/cells/tainted_chart/chart.svg",
        Some(&tok),
        None,
    )?;
    assert_eq!(chart_resp.status, 403);

    for fmt in ["html", "markdown"] {
        let exp = post_json(
            &url,
            "/v1/export",
            &tok,
            &json_obj(vec![("format", json_str(fmt))]),
        )?;
        assert_eq!(exp.status, 200);
        for secret in ["SSN-999-SECRET", "SSN-888-HIDDEN", "3.987", "3.654"] {
            assert!(!exp.body.contains(secret), "{fmt} export leaked `{secret}`");
        }
    }

    handle.shutdown();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn cli_dana_run_json_flag_outputs_structured_json() -> Result<(), String> {
    let dir = make_temp_dir("cli_json")?;
    let ok_path = dir.join("ok.dana");
    fs::write(
        &ok_path,
        "module CliOk\nfn main(console: Console) : Int\n  console.print(\"hello json\")\n  0\nend\n",
    )
    .map_err(|e| format!("write ok.dana: {e}"))?;
    let bad_path = dir.join("bad.dana");
    fs::write(
        &bad_path,
        "module CliBad\nfn main() : Int\n  unknown_var\nend\n",
    )
    .map_err(|e| format!("write bad.dana: {e}"))?;

    let bin = env!("CARGO_BIN_EXE_dana");
    let out_ok = Command::new(bin)
        .args(["run", "--json", &ok_path.to_string_lossy()])
        .output()
        .map_err(|e| format!("run dana ok: {e}"))?;
    assert!(out_ok.status.success());
    let ok_str = std::str::from_utf8(&out_ok.stdout).map_err(|e| format!("utf8 ok: {e}"))?;
    let json_ok = parse_json(ok_str).map_err(|e| format!("valid ok json: {e}"))?;
    assert_eq!(json_ok.get("ok"), Some(&JsonValue::Bool(true)));
    assert_eq!(
        json_ok.get("exit_code").and_then(JsonValue::as_i64),
        Some(0)
    );

    let out_bad = Command::new(bin)
        .args(["run", "--json", &bad_path.to_string_lossy()])
        .output()
        .map_err(|e| format!("run dana bad: {e}"))?;
    assert!(!out_bad.status.success());
    let bad_str = std::str::from_utf8(&out_bad.stdout).map_err(|e| format!("utf8 bad: {e}"))?;
    let json_bad = parse_json(bad_str).map_err(|e| format!("valid bad json: {e}"))?;
    assert_eq!(json_bad.get("ok"), Some(&JsonValue::Bool(false)));
    assert!(json_bad.get("diagnostics").is_some());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
