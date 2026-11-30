//! Zero-crate HTTP/1.1 loopback listener implementing all `dana kernel` endpoints.

use std::collections::VecDeque;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Duration;

use crate::db::SqlDialect;
use crate::formats::json::{JsonValue, parse_json, to_json_compact};

use super::dag::{
    CellKind, CellSpec, KernelEngine, KernelErr, source_table_to_json, source_to_json,
};
use super::export::{ExportFormat, export_notebook};
use super::protocol::{
    FilterOp, MAX_ROWS_LIMIT, RowFilter, RowsQuery, json_arr, json_bool, json_error_body, json_obj,
    json_str, json_usize,
};

const MAX_REQUEST_HEAD_BYTES: usize = 64 * 1024;
const MAX_REQUEST_BODY_BYTES: usize = 16 * 1024 * 1024;
const SOCKET_TIMEOUT_SECS: u64 = 30;
const MAX_CONCURRENT_CONNS: usize = 32;
const MAX_BUFFERED_EVENTS: usize = 256;

struct KernelEventHub {
    seq: AtomicU64,
    queue: Mutex<VecDeque<(u64, String, String)>>,
    cv: Condvar,
}

impl KernelEventHub {
    fn new() -> Self {
        Self {
            seq: AtomicU64::new(0),
            queue: Mutex::new(VecDeque::with_capacity(64)),
            cv: Condvar::new(),
        }
    }

    fn emit(&self, event: &str, payload: &JsonValue) {
        let id = self.seq.fetch_add(1, Ordering::SeqCst) + 1;
        let data = to_json_compact(payload);
        let mut q = self
            .queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if q.len() >= MAX_BUFFERED_EVENTS {
            q.pop_front();
        }
        q.push_back((id, event.to_string(), data));
        self.cv.notify_all();
    }

    fn snapshot_after(&self, after_id: u64) -> Vec<(u64, String, String)> {
        let q = self
            .queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        q.iter()
            .filter(|(id, _, _)| *id > after_id)
            .cloned()
            .collect()
    }

    fn wait_after(&self, after_id: u64, timeout: Duration) -> Vec<(u64, String, String)> {
        let q = self
            .queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let avail: Vec<_> = q
            .iter()
            .filter(|(id, _, _)| *id > after_id)
            .cloned()
            .collect();
        if !avail.is_empty() {
            return avail;
        }
        let Ok((q2, _)) = self.cv.wait_timeout(q, timeout) else {
            return Vec::new();
        };
        q2.iter()
            .filter(|(id, _, _)| *id > after_id)
            .cloned()
            .collect()
    }
}

struct KernelRuntime {
    engine: Arc<Mutex<KernelEngine>>,
    work_dir: String,
    token: String,
    stop_flag: Arc<AtomicBool>,
    cancel_flag: Arc<AtomicBool>,
    running: Arc<AtomicBool>,
    cell_count: Arc<AtomicUsize>,
    source_count: Arc<AtomicUsize>,
    active_conns: Arc<AtomicUsize>,
    events: Arc<KernelEventHub>,
}

impl KernelRuntime {
    fn sync_counts(&self, eng: &KernelEngine) {
        self.cell_count.store(eng.cells.len(), Ordering::SeqCst);
        self.source_count.store(eng.sources.len(), Ordering::SeqCst);
    }
}

/// Bind a loopback-only [`TcpListener`] and return it with its actual bound port.
///
/// # Errors
/// Returns an error string if binding fails.
pub fn bind_loopback_listener(host: &str, port: u16) -> Result<(TcpListener, u16), String> {
    let listener = TcpListener::bind((host, port))
        .map_err(|e| format!("failed to bind {host}:{port}: {e}"))?;
    let actual_port = listener
        .local_addr()
        .map_err(|e| format!("failed to query local kernel address: {e}"))?
        .port();
    Ok((listener, actual_port))
}

/// Accept loop serving HTTP/1.1 requests until `stop_flag` becomes `true`.
pub fn run_http_server(
    listener: TcpListener,
    engine: Arc<Mutex<KernelEngine>>,
    token: String,
    stop_flag: Arc<AtomicBool>,
) {
    let (work_dir, init_cells, init_sources) = {
        let g = engine
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        (
            g.canon_work_dir.display().to_string(),
            g.cells.len(),
            g.sources.len(),
        )
    };
    let rt = Arc::new(KernelRuntime {
        engine,
        work_dir,
        token,
        stop_flag: Arc::clone(&stop_flag),
        cancel_flag: Arc::new(AtomicBool::new(false)),
        running: Arc::new(AtomicBool::new(false)),
        cell_count: Arc::new(AtomicUsize::new(init_cells)),
        source_count: Arc::new(AtomicUsize::new(init_sources)),
        active_conns: Arc::new(AtomicUsize::new(0)),
        events: Arc::new(KernelEventHub::new()),
    });

    while !stop_flag.load(Ordering::SeqCst) {
        let Ok((mut stream, _)) = listener.accept() else {
            break;
        };
        if stop_flag.load(Ordering::SeqCst) {
            break;
        }
        let cur = rt.active_conns.fetch_add(1, Ordering::SeqCst) + 1;
        if cur > MAX_CONCURRENT_CONNS {
            rt.active_conns.fetch_sub(1, Ordering::SeqCst);
            let resp = HttpResponse::json_err(
                503,
                "Service Unavailable",
                "kernel concurrency limit reached",
            );
            write_http_response(&mut stream, &resp);
            continue;
        }
        let rt_clone = Arc::clone(&rt);
        std::thread::spawn(move || {
            handle_client(stream, &rt_clone);
            rt_clone.active_conns.fetch_sub(1, Ordering::SeqCst);
        });
    }
    rt.events
        .emit("shutdown", &json_obj(vec![("ok", json_bool(true))]));
}

struct HttpRequest {
    method: String,
    path: String,
    query: String,
    auth_header: Option<String>,
    body: Vec<u8>,
}

struct HttpResponse {
    status: u16,
    reason: &'static str,
    content_type: &'static str,
    body: Vec<u8>,
}

impl HttpResponse {
    fn json(status: u16, reason: &'static str, val: &JsonValue) -> Self {
        Self {
            status,
            reason,
            content_type: "application/json; charset=utf-8",
            body: to_json_compact(val).into_bytes(),
        }
    }

    fn json_err(status: u16, reason: &'static str, msg: &str) -> Self {
        Self {
            status,
            reason,
            content_type: "application/json; charset=utf-8",
            body: json_error_body(msg).into_bytes(),
        }
    }

    fn svg(svg: String) -> Self {
        Self {
            status: 200,
            reason: "OK",
            content_type: "image/svg+xml; charset=utf-8",
            body: svg.into_bytes(),
        }
    }

    fn no_content() -> Self {
        Self {
            status: 204,
            reason: "No Content",
            content_type: "text/plain; charset=utf-8",
            body: Vec::new(),
        }
    }

    fn from_kernel_err(err: KernelErr) -> Self {
        match err {
            KernelErr::BadRequest(m) => Self::json_err(400, "Bad Request", &m),
            KernelErr::NotFound(m) => Self::json_err(404, "Not Found", &m),
            KernelErr::Forbidden(m) => Self::json_err(403, "Forbidden", &m),
            KernelErr::Internal(m) => Self::json_err(500, "Internal Server Error", &m),
        }
    }
}

fn write_http_response(stream: &mut TcpStream, resp: &HttpResponse) {
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Headers: Authorization, Content-Type\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nConnection: close\r\n\r\n",
        resp.status,
        resp.reason,
        resp.content_type,
        resp.body.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(&resp.body);
    let _ = stream.flush();
}

fn handle_client(stream: TcpStream, rt: &Arc<KernelRuntime>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(SOCKET_TIMEOUT_SECS)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(SOCKET_TIMEOUT_SECS)));
    let mut write_stream = match stream.try_clone() {
        Ok(s) => s,
        Err(_) => return,
    };

    let req = match parse_http_request(stream) {
        Ok(r) => r,
        Err(resp) => {
            write_http_response(&mut write_stream, &resp);
            return;
        }
    };

    if req.method == "OPTIONS" {
        write_http_response(&mut write_stream, &HttpResponse::no_content());
        return;
    }

    if req.method == "GET" && req.path == "/v1/events" {
        handle_sse_events(&req, rt, &mut write_stream);
        return;
    }

    let resp = dispatch_request(req, rt);
    write_http_response(&mut write_stream, &resp);
}

fn query_param<'a>(query: &'a str, key: &str) -> Option<&'a str> {
    query.split('&').find_map(|pair| {
        let (k, v) = pair.split_once('=')?;
        (k == key).then_some(v)
    })
}

fn handle_sse_events(req: &HttpRequest, rt: &Arc<KernelRuntime>, stream: &mut TcpStream) {
    let authed = check_bearer_auth(req.auth_header.as_deref(), &rt.token)
        || query_param(&req.query, "token")
            .is_some_and(|t| constant_time_eq(t.as_bytes(), rt.token.as_bytes()));
    if !authed {
        write_http_response(
            stream,
            &HttpResponse::json_err(401, "Unauthorized", "missing or invalid bearer token"),
        );
        return;
    }

    let header = "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nAccess-Control-Allow-Origin: *\r\nConnection: keep-alive\r\n\r\n";
    if stream.write_all(header.as_bytes()).is_err() {
        return;
    }
    if stream
        .write_all(b"event: ready\ndata: {\"ok\":true}\n\n")
        .is_err()
        || stream.flush().is_err()
    {
        return;
    }

    let mut last_id = query_param(&req.query, "after")
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(0);
    let once = query_param(&req.query, "once").is_some_and(|v| v == "1" || v == "true");

    let initial = rt.events.snapshot_after(last_id);
    for (id, ev, data) in initial {
        last_id = id;
        let frame = format!("id: {id}\nevent: {ev}\ndata: {data}\n\n");
        if stream.write_all(frame.as_bytes()).is_err() {
            return;
        }
    }
    let _ = stream.flush();
    if once {
        return;
    }

    while !rt.stop_flag.load(Ordering::SeqCst) {
        let batch = rt.events.wait_after(last_id, Duration::from_millis(250));
        if batch.is_empty() {
            if stream.write_all(b": keepalive\n\n").is_err() || stream.flush().is_err() {
                break;
            }
            continue;
        }
        for (id, ev, data) in batch {
            last_id = id;
            let frame = format!("id: {id}\nevent: {ev}\ndata: {data}\n\n");
            if stream.write_all(frame.as_bytes()).is_err() {
                return;
            }
        }
        if stream.flush().is_err() {
            break;
        }
    }
}

fn read_chunked_body<R: BufRead>(reader: &mut R) -> Result<Vec<u8>, HttpResponse> {
    let mut out = Vec::new();
    loop {
        let mut size_line = String::new();
        let n = reader.read_line(&mut size_line).map_err(|e| {
            HttpResponse::json_err(400, "Bad Request", &format!("chunked read error: {e}"))
        })?;
        if n == 0 {
            return Err(HttpResponse::json_err(
                400,
                "Bad Request",
                "unexpected EOF in chunked body",
            ));
        }
        let hex_part = size_line
            .trim_end_matches(['\r', '\n'])
            .split(';')
            .next()
            .unwrap_or("")
            .trim();
        let chunk_size = usize::from_str_radix(hex_part, 16)
            .map_err(|_| HttpResponse::json_err(400, "Bad Request", "invalid chunk size"))?;
        if chunk_size == 0 {
            let mut trailer = String::new();
            let _ = reader.read_line(&mut trailer);
            break;
        }
        if out.len().saturating_add(chunk_size) > MAX_REQUEST_BODY_BYTES {
            return Err(HttpResponse::json_err(
                413,
                "Payload Too Large",
                "chunked request body exceeds 16 MiB limit",
            ));
        }
        let start = out.len();
        out.resize(start + chunk_size, 0);
        reader.read_exact(&mut out[start..]).map_err(|e| {
            HttpResponse::json_err(400, "Bad Request", &format!("incomplete chunk data: {e}"))
        })?;
        let mut crlf = [0u8; 2];
        reader.read_exact(&mut crlf).map_err(|e| {
            HttpResponse::json_err(400, "Bad Request", &format!("missing chunk CRLF: {e}"))
        })?;
    }
    Ok(out)
}

fn parse_http_request(stream: TcpStream) -> Result<HttpRequest, HttpResponse> {
    let mut reader = BufReader::new(stream);
    let mut req_line = String::new();
    let n = reader
        .read_line(&mut req_line)
        .map_err(|e| HttpResponse::json_err(400, "Bad Request", &format!("read error: {e}")))?;
    if n == 0 {
        return Err(HttpResponse::json_err(400, "Bad Request", "empty request"));
    }
    let mut parts = req_line.trim_end_matches(['\r', '\n']).split_whitespace();
    let method = parts
        .next()
        .ok_or_else(|| HttpResponse::json_err(400, "Bad Request", "missing HTTP method"))?
        .to_ascii_uppercase();
    let target = parts
        .next()
        .ok_or_else(|| HttpResponse::json_err(400, "Bad Request", "missing HTTP target"))?;
    let (path, query) = match target.split_once('?') {
        Some((p, q)) => (p.to_string(), q.to_string()),
        None => (target.to_string(), String::new()),
    };

    let mut head_bytes = req_line.len();
    let mut content_length = 0usize;
    let mut is_chunked = false;
    let mut auth_header = None;

    loop {
        let mut line = String::new();
        let len = reader.read_line(&mut line).map_err(|e| {
            HttpResponse::json_err(400, "Bad Request", &format!("header read error: {e}"))
        })?;
        if len == 0 {
            break;
        }
        head_bytes += len;
        if head_bytes > MAX_REQUEST_HEAD_BYTES {
            return Err(HttpResponse::json_err(
                431,
                "Request Header Fields Too Large",
                "HTTP headers exceed 64 KiB limit",
            ));
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            let key = k.trim();
            let val = v.trim();
            if key.eq_ignore_ascii_case("content-length") {
                content_length = val.parse::<usize>().map_err(|_| {
                    HttpResponse::json_err(400, "Bad Request", "invalid Content-Length")
                })?;
                if content_length > MAX_REQUEST_BODY_BYTES {
                    return Err(HttpResponse::json_err(
                        413,
                        "Payload Too Large",
                        "request body exceeds 16 MiB limit",
                    ));
                }
            } else if key.eq_ignore_ascii_case("transfer-encoding")
                && val.to_ascii_lowercase().contains("chunked")
            {
                is_chunked = true;
            } else if key.eq_ignore_ascii_case("authorization") {
                auth_header = Some(val.to_string());
            }
        }
    }

    let body = if is_chunked {
        read_chunked_body(&mut reader)?
    } else if content_length > 0 {
        let mut buf = vec![0u8; content_length];
        reader.read_exact(&mut buf).map_err(|e| {
            HttpResponse::json_err(400, "Bad Request", &format!("incomplete request body: {e}"))
        })?;
        buf
    } else {
        Vec::new()
    };

    Ok(HttpRequest {
        method,
        path,
        query,
        auth_header,
        body,
    })
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn check_bearer_auth(auth_header: Option<&str>, expected_token: &str) -> bool {
    let Some(raw) = auth_header else {
        return false;
    };
    let Some((scheme, supplied)) = raw.split_once(' ') else {
        return false;
    };
    if !scheme.eq_ignore_ascii_case("bearer") {
        return false;
    }
    constant_time_eq(supplied.trim().as_bytes(), expected_token.as_bytes())
}

fn parse_body_json(body: &[u8]) -> Result<JsonValue, HttpResponse> {
    if body.is_empty() {
        return Ok(JsonValue::Object(Vec::new()));
    }
    let s = std::str::from_utf8(body).map_err(|_| {
        HttpResponse::json_err(400, "Bad Request", "request body must be valid UTF-8")
    })?;
    parse_json(s)
        .map_err(|e| HttpResponse::json_err(400, "Bad Request", &format!("invalid JSON: {e}")))
}

fn dispatch_request(req: HttpRequest, rt: &Arc<KernelRuntime>) -> HttpResponse {
    if req.method == "GET" && req.path == "/v1/health" {
        return HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("ok", json_bool(true)),
                ("version", json_str(env!("CARGO_PKG_VERSION"))),
                ("work_dir", json_str(rt.work_dir.clone())),
                (
                    "cell_count",
                    json_usize(rt.cell_count.load(Ordering::SeqCst)),
                ),
                (
                    "source_count",
                    json_usize(rt.source_count.load(Ordering::SeqCst)),
                ),
                ("running", json_bool(rt.running.load(Ordering::SeqCst))),
            ]),
        );
    }

    if !check_bearer_auth(req.auth_header.as_deref(), &rt.token) {
        return HttpResponse::json_err(401, "Unauthorized", "missing or invalid bearer token");
    }

    if req.method == "POST" && req.path == "/v1/interrupt" {
        rt.cancel_flag.store(true, Ordering::SeqCst);
        rt.events.emit(
            "interrupt_requested",
            &json_obj(vec![("ok", json_bool(true))]),
        );
        return HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("ok", json_bool(true)),
                ("interrupted", json_bool(true)),
            ]),
        );
    }

    if req.method == "POST" && req.path == "/v1/shutdown" {
        rt.cancel_flag.store(true, Ordering::SeqCst);
        rt.stop_flag.store(true, Ordering::SeqCst);
        return HttpResponse::json(200, "OK", &json_obj(vec![("ok", json_bool(true))]));
    }

    let Ok(mut guard) = rt.engine.lock() else {
        return HttpResponse::json_err(500, "Internal Server Error", "kernel lock poisoned");
    };

    if req.method == "GET" && req.path == "/v1/state" {
        return HttpResponse::json(200, "OK", &guard.state_to_json());
    }

    if req.method == "GET" && req.path == "/v1/sources" {
        let mut srcs: Vec<_> = guard.sources.values().collect();
        srcs.sort_by(|a, b| a.id.cmp(&b.id));
        return HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![(
                "sources",
                json_arr(srcs.into_iter().map(source_to_json).collect()),
            )]),
        );
    }

    if req.method == "GET"
        && let Some(rest) = req.path.strip_prefix("/v1/cells/")
        && let Some(raw_id) = rest.strip_suffix("/chart.svg")
    {
        let cell_id = percent_decode_path_segment(raw_id);
        return match guard.cell_chart_svg(&cell_id) {
            Ok(svg) => HttpResponse::svg(svg),
            Err(e) => HttpResponse::from_kernel_err(e),
        };
    }

    let json = match parse_body_json(&req.body) {
        Ok(v) => v,
        Err(resp) => return resp,
    };

    let resp = match (req.method.as_str(), req.path.as_str()) {
        ("POST", "/v1/cells/upsert") => handle_cells_upsert(&mut guard, rt, &json),
        ("POST", "/v1/cells/delete") => handle_cells_delete(&mut guard, &json),
        ("POST", "/v1/cells/run") => handle_cells_run(&mut guard, rt, &json),
        ("POST", "/v1/cells/rows") => handle_cells_rows(&guard, &json),
        ("POST", "/v1/cells/profile") => handle_cells_profile(&guard, &json),
        ("POST", "/v1/explain") => handle_explain(&guard, &json),
        ("POST", "/v1/sources/attach") => handle_sources_attach(&mut guard, &json),
        ("POST", "/v1/infer-schema") => handle_infer_schema(&guard, &json),
        ("POST", "/v1/export") => handle_export(&guard, &json),
        _ => HttpResponse::json_err(
            404,
            "Not Found",
            &format!("unknown route {} {}", req.method, req.path),
        ),
    };
    rt.sync_counts(&guard);
    resp
}

fn handle_cells_upsert(
    engine: &mut KernelEngine,
    rt: &Arc<KernelRuntime>,
    json: &JsonValue,
) -> HttpResponse {
    let mut specs = Vec::new();
    if let Some(JsonValue::Array(arr)) = json.get("cells") {
        for item in arr {
            match parse_cell_spec(item) {
                Ok(s) => specs.push(s),
                Err(m) => return HttpResponse::json_err(400, "Bad Request", &m),
            }
        }
    } else if json.get("id").is_some() {
        match parse_cell_spec(json) {
            Ok(s) => specs.push(s),
            Err(m) => return HttpResponse::json_err(400, "Bad Request", &m),
        }
    } else {
        return HttpResponse::json_err(
            400,
            "Bad Request",
            "expected `{id, source, ...}` or `{cells: [...]}`",
        );
    }

    let should_run = matches!(json.get("run"), Some(JsonValue::Bool(true)));
    let force = matches!(json.get("force"), Some(JsonValue::Bool(true)));
    let dry_run = matches!(json.get("dry_run"), Some(JsonValue::Bool(true)));
    let ids = match engine.upsert_cells(specs) {
        Ok(ids) => ids,
        Err(e) => return HttpResponse::from_kernel_err(e),
    };

    if should_run {
        rt.cancel_flag.store(false, Ordering::SeqCst);
        rt.running.store(true, Ordering::SeqCst);
        let run_res = engine.run_cells_with_opts(
            Some(&ids),
            force,
            dry_run,
            Some(&rt.cancel_flag),
            |ev, payload| rt.events.emit(ev, payload),
        );
        rt.running.store(false, Ordering::SeqCst);
        let (ran, interrupted) = match run_res {
            Ok(pair) => pair,
            Err(e) => return HttpResponse::from_kernel_err(e),
        };
        return HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("ok", json_bool(true)),
                ("interrupted", json_bool(interrupted)),
                (
                    "upserted",
                    json_arr(ids.into_iter().map(JsonValue::Str).collect()),
                ),
                (
                    "executed",
                    json_arr(ran.into_iter().map(JsonValue::Str).collect()),
                ),
                ("state", engine.state_to_json()),
            ]),
        );
    }

    HttpResponse::json(
        200,
        "OK",
        &json_obj(vec![
            ("ok", json_bool(true)),
            (
                "upserted",
                json_arr(ids.into_iter().map(JsonValue::Str).collect()),
            ),
            ("state", engine.state_to_json()),
        ]),
    )
}

fn parse_cell_spec(item: &JsonValue) -> Result<CellSpec, String> {
    let id = item
        .get("id")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "cell missing string `id`".to_string())?
        .to_string();
    let kind_raw = item
        .get("kind")
        .and_then(JsonValue::as_str)
        .unwrap_or("code");
    let kind = CellKind::parse(kind_raw)?;
    let source = item
        .get("source")
        .and_then(JsonValue::as_str)
        .unwrap_or("")
        .to_string();
    let order = item
        .get("order")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok());
    let db = item
        .get("db")
        .and_then(JsonValue::as_str)
        .map(str::to_string);
    let result_var = item
        .get("result_var")
        .and_then(JsonValue::as_str)
        .map(str::to_string);
    Ok(CellSpec {
        id,
        kind,
        source,
        order,
        db,
        result_var,
    })
}

fn handle_cells_delete(engine: &mut KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(cid) = json
        .get("cell_id")
        .or_else(|| json.get("id"))
        .and_then(JsonValue::as_str)
    else {
        return HttpResponse::json_err(400, "Bad Request", "missing `cell_id`");
    };
    match engine.delete_cell(cid) {
        Ok(()) => HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("ok", json_bool(true)),
                ("state", engine.state_to_json()),
            ]),
        ),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_cells_run(
    engine: &mut KernelEngine,
    rt: &Arc<KernelRuntime>,
    json: &JsonValue,
) -> HttpResponse {
    let run_all = matches!(json.get("all"), Some(JsonValue::Bool(true)));
    let force = !matches!(json.get("dirty_only"), Some(JsonValue::Bool(true)));
    let dry_run = matches!(json.get("dry_run"), Some(JsonValue::Bool(true)));
    let target = if run_all {
        None
    } else {
        json.get("cell_id")
            .or_else(|| json.get("id"))
            .and_then(JsonValue::as_str)
    };
    if !run_all && target.is_none() {
        return HttpResponse::json_err(400, "Bad Request", "provide `cell_id` or `all: true`");
    }

    let targets = target.map(|t| vec![t.to_string()]);
    rt.cancel_flag.store(false, Ordering::SeqCst);
    rt.running.store(true, Ordering::SeqCst);
    let run_res = engine.run_cells_with_opts(
        targets.as_deref(),
        force,
        dry_run,
        Some(&rt.cancel_flag),
        |ev, payload| rt.events.emit(ev, payload),
    );
    rt.running.store(false, Ordering::SeqCst);
    let (wave, interrupted) = match run_res {
        Ok(pair) => pair,
        Err(e) => return HttpResponse::from_kernel_err(e),
    };
    let reveal = engine.reveal_tags();
    let mut producers: std::collections::HashMap<&str, &str> = std::collections::HashMap::new();
    for c in engine.cells.values() {
        for sym in c.defines_vars.iter().chain(c.defines_decls.iter()) {
            producers.insert(sym.as_str(), c.id.as_str());
        }
    }
    let executed_json: Vec<JsonValue> = wave
        .iter()
        .filter_map(|cid| {
            let c = engine.cells.get(cid)?;
            let mut deps: Vec<String> = c
                .reads
                .iter()
                .filter_map(|sym| producers.get(sym.as_str()).copied())
                .filter(|pid| *pid != c.id)
                .map(str::to_string)
                .collect();
            deps.sort();
            deps.dedup();
            Some(engine.cell_summary_json(c, &deps, &reveal))
        })
        .collect();

    HttpResponse::json(
        200,
        "OK",
        &json_obj(vec![
            ("ok", json_bool(true)),
            ("interrupted", json_bool(interrupted)),
            ("dry_run", json_bool(dry_run)),
            (
                "executed_ids",
                json_arr(wave.into_iter().map(JsonValue::Str).collect()),
            ),
            ("cells", json_arr(executed_json)),
        ]),
    )
}

fn handle_cells_rows(engine: &KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(cid) = json
        .get("cell_id")
        .or_else(|| json.get("id"))
        .and_then(JsonValue::as_str)
    else {
        return HttpResponse::json_err(400, "Bad Request", "missing `cell_id`");
    };
    let offset = json
        .get("offset")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0);
    let limit = json
        .get("limit")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(50)
        .clamp(1, MAX_ROWS_LIMIT);
    let sort_by = json
        .get("sort_by")
        .and_then(JsonValue::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_string);
    let sort_desc = matches!(
        json.get("sort_dir").and_then(JsonValue::as_str),
        Some(d) if d.eq_ignore_ascii_case("desc")
    );
    let search = json
        .get("search")
        .and_then(JsonValue::as_str)
        .map(str::to_string);

    let mut filters = Vec::new();
    if let Some(JsonValue::Array(arr)) = json.get("filters") {
        for f in arr {
            let Some(col) = f.get("column").and_then(JsonValue::as_str) else {
                return HttpResponse::json_err(400, "Bad Request", "filter missing `column`");
            };
            let op_raw = f.get("op").and_then(JsonValue::as_str).unwrap_or("eq");
            let op = match FilterOp::parse(op_raw) {
                Ok(o) => o,
                Err(m) => return HttpResponse::json_err(400, "Bad Request", &m),
            };
            let val = f
                .get("value")
                .map(|v| match v {
                    JsonValue::Str(s) => s.clone(),
                    JsonValue::Number(n) => n.clone(),
                    JsonValue::Bool(b) => b.to_string(),
                    JsonValue::Null => String::new(),
                    other => to_json_compact(other),
                })
                .unwrap_or_default();
            filters.push(RowFilter {
                column: col.to_string(),
                op,
                value: val,
            });
        }
    }

    let req = RowsQuery {
        offset,
        limit,
        sort_by,
        sort_desc,
        search,
        filters,
    };
    match engine.cell_rows(cid, &req) {
        Ok(page) => HttpResponse::json(200, "OK", &page.to_json()),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_cells_profile(engine: &KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(cid) = json
        .get("cell_id")
        .or_else(|| json.get("id"))
        .and_then(JsonValue::as_str)
    else {
        return HttpResponse::json_err(400, "Bad Request", "missing `cell_id`");
    };
    match engine.cell_profile(cid) {
        Ok(prof) => HttpResponse::json(200, "OK", &prof),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_explain(engine: &KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(cid) = json
        .get("cell_id")
        .or_else(|| json.get("id"))
        .and_then(JsonValue::as_str)
    else {
        return HttpResponse::json_err(400, "Bad Request", "missing `cell_id`");
    };
    let dialect = match json.get("dialect").and_then(JsonValue::as_str) {
        Some("sqlite") => Some(SqlDialect::Sqlite),
        Some("postgres") => Some(SqlDialect::Postgres),
        Some(other) => {
            return HttpResponse::json_err(
                400,
                "Bad Request",
                &format!("unknown dialect `{other}` (expected `sqlite` or `postgres`)"),
            );
        }
        None => None,
    };
    match engine.explain_cell(cid, dialect) {
        Ok(report) => HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("cell_id", json_str(cid)),
                ("report", json_str(report)),
            ]),
        ),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_sources_attach(engine: &mut KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(id) = json.get("id").and_then(JsonValue::as_str) else {
        return HttpResponse::json_err(400, "Bad Request", "missing `id`");
    };
    let kind = json
        .get("kind")
        .and_then(JsonValue::as_str)
        .unwrap_or("file");
    let Some(target) = json
        .get("path")
        .or_else(|| json.get("uri"))
        .or_else(|| json.get("url"))
        .and_then(JsonValue::as_str)
    else {
        return HttpResponse::json_err(400, "Bad Request", "missing `path`, `uri`, or `url`");
    };
    let format_override = json.get("format").and_then(JsonValue::as_str);
    let sheet = json.get("sheet").and_then(JsonValue::as_str);
    let attachments: Vec<String> = json
        .get("attach")
        .and_then(|v| match v {
            JsonValue::Array(items) => Some(
                items
                    .iter()
                    .filter_map(|i| i.as_str().map(str::to_string))
                    .collect(),
            ),
            JsonValue::Str(s) => Some(vec![s.clone()]),
            _ => None,
        })
        .unwrap_or_default();

    match engine.attach_source(id, kind, target, format_override, sheet, &attachments) {
        Ok(src) => HttpResponse::json(200, "OK", &source_to_json(&src)),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_infer_schema(engine: &KernelEngine, json: &JsonValue) -> HttpResponse {
    let Some(raw_path) = json.get("path").and_then(JsonValue::as_str) else {
        return HttpResponse::json_err(400, "Bad Request", "missing `path`");
    };
    let name = json.get("name").and_then(JsonValue::as_str);
    let fmt = json.get("format").and_then(JsonValue::as_str);
    let sheet = json.get("sheet").and_then(JsonValue::as_str);
    let sample_rows = json
        .get("sample_rows")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(2000);

    match engine.infer_schema(raw_path, name, fmt, sheet, sample_rows) {
        Ok(meta) => HttpResponse::json(200, "OK", &source_table_to_json(&meta)),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn handle_export(engine: &KernelEngine, json: &JsonValue) -> HttpResponse {
    let fmt_raw = json
        .get("format")
        .and_then(JsonValue::as_str)
        .unwrap_or("dana");
    let fmt = match ExportFormat::parse(fmt_raw) {
        Ok(f) => f,
        Err(m) => return HttpResponse::json_err(400, "Bad Request", &m),
    };
    let module_name = json.get("module_name").and_then(JsonValue::as_str);
    let write_path = json.get("write_path").and_then(JsonValue::as_str);

    match export_notebook(engine, fmt, module_name, write_path) {
        Ok(res) => HttpResponse::json(
            200,
            "OK",
            &json_obj(vec![
                ("format", json_str(fmt_raw)),
                ("content", json_str(res.content)),
                (
                    "written_path",
                    res.written_path.map_or(JsonValue::Null, JsonValue::Str),
                ),
                ("checked_ok", json_bool(res.checked_ok)),
            ]),
        ),
        Err(e) => HttpResponse::from_kernel_err(e),
    }
}

fn percent_decode_path_segment(s: &str) -> String {
    let mut out = Vec::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| s.to_string())
}

const fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
