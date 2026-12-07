#![forbid(unsafe_code)]

#[path = "common/test_tls.rs"]
mod test_tls;
mod https_client {
    pub mod adversarial;
    pub mod security;
    pub mod server;
}

use dana::ffi::SecretBuf;
use dana::ffi::zlib::gzip_compress_block;
use dana::formats::StreamSinks;
use dana::formats::parquet::ParquetCompression;
use dana::frontend::check_source;
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::ir::{
    Environment, Input, LinkTarget, Page, PageMeta, Payload, Record, Request, RequestEvent,
    Result as IrResult, ScalarTy, Value, Wire,
};
use dana::net::https::link::parse_link_header;
use dana::net::https::{
    HttpsEndpointOverride, HttpsFetchContext, HttpsFetchStats, HttpsLimits, HttpsRuntimeOptions,
    stream_https_source,
};
use dana::oracle::eval as oracle_eval;
use dana::runtime::dry_run::dry_run_with_config_with_https;
use dana::runtime::{RunConfig, run_with_config_full};
use dana::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
use https_client::server::{LocalTlsServer, ScriptedResponse};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

static TEST_DIR_SEQ: AtomicUsize = AtomicUsize::new(1);

pub type CollectedHttps = (Vec<Vec<Value>>, Vec<Vec<Value>>, HttpsFetchStats);

pub fn temp_test_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("dana-https-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(dir)
}

pub fn write_secret_0600(dir: &Path, name: &str, bytes: &[u8]) -> Result<PathBuf, String> {
    let p = dir.join(name);
    fs::write(&p, bytes).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&p, fs::Permissions::from_mode(0o600)).map_err(|e| e.to_string())?;
    }
    Ok(p)
}

pub fn check_fixture(
    src: &str,
    pol: &str,
    lock: &str,
) -> Result<dana::frontend::CheckedUnit, String> {
    let policy = parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?;
    let schema_lock = parse_lock(lock.as_bytes()).map_err(|e| e.to_string())?;
    check_source(src.as_bytes(), &policy, Some(&schema_lock)).map_err(|d| d.render(Some(src)))
}

pub fn collect_https(
    unit: &dana::frontend::CheckedUnit,
    query_keys: &[String],
    bearer: Option<&SecretBuf>,
    limits: &HttpsLimits,
    server: &LocalTlsServer,
) -> Result<CollectedHttps, String> {
    let mut ok_batches: Vec<ColumnBatch> = Vec::new();
    let mut bad_batches: Vec<ColumnBatch> = Vec::new();
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        ok_batches.push(b);
        Ok(())
    };
    let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
        bad_batches.push(b);
        Ok(())
    };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    let ov = HttpsEndpointOverride {
        connect_addr: server.addr,
        ca_cert_path: Some(server.cert_path.to_string_lossy().into_owned()),
    };
    let ctx = HttpsFetchContext {
        source_idx: 0,
        query_keys,
        bearer_secret: bearer,
        limits,
        endpoint_override: Some(&ov),
        batch_size: DEFAULT_BATCH_SIZE,
    };
    let stats = stream_https_source(&unit.program.1[0], &ctx, &mut sinks)?;
    Ok((
        batches_to_rows(&ok_batches),
        batches_to_rows(&bad_batches),
        stats,
    ))
}

#[test]
fn single_page_unauthenticated_and_gzip_chunked() -> Result<(), String> {
    let src = r#"
schema Row {
  id: Int
  label: Text
  key(.id)
}
source s = https(
  host: "api.example.org",
  path: "/v1/rows",
  paginate: single(items: "rows")
) as Row
sink out = stdout from s.ok
"#;
    let pol = "allow https \"api.example.org\" \"/v1/rows\" none []\n";
    let lock = r#"
https "api.example.org" "/v1/rows" {
  row []
  order []
  id: bigint []
  label: text [trusted]
  key(.id)
}
"#;
    let unit = check_fixture(src, pol, lock)?;
    let json_body = r#"{"rows":[{"id":1,"label":"alpha"},{"id":2,"label":"beta"}]}"#;
    let gz = gzip_compress_block(json_body.as_bytes(), 6).map_err(|e| e.to_string())?;
    let split = gz.len() / 2;
    let c1 = gz[..split].to_vec();
    let c2 = gz[split..].to_vec();
    let server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |req, _| {
            assert_eq!(req.target, "/v1/rows");
            assert!(!req.headers.contains_key("authorization"));
            ScriptedResponse::ok_chunked(
                &[c1.as_slice(), c2.as_slice()],
                &[("Content-Encoding", "gzip")],
            )
        }),
    )?;

    let (ok_rows, bad_rows, stats) =
        collect_https(&unit, &[], None, &HttpsLimits::default(), &server)?;
    assert_eq!(stats.pages_fetched, 1);
    assert_eq!(stats.connections_opened, 1);
    assert_eq!(ok_rows.len(), 2);
    assert!(bad_rows.is_empty());
    assert_eq!(ok_rows[0][0].1, Payload::Int(1));
    assert_eq!(ok_rows[1][1].1, Payload::Text("beta".into()));
    Ok(())
}

#[test]
fn page_number_keepalive_bearer_quarantine_and_lean_oracle_parity() -> Result<(), String> {
    let src = r#"
schema Item {
  id: Int
  email: Text where .email.contains("@")
  key(.id)
}
source s = https(
  host: "api.example.org",
  path: "/v2/items",
  auth: bearer(secret("api_tok")),
  paginate: page_number(param: "page", per_page: 2, items: "items", has_more: "has_more", max_pages: 5)
) as Item
sink good = stdout from s.ok
sink bad = stdout from s.bad
"#;
    let pol = "allow https \"api.example.org\" \"/v2/items\" \"api_tok\" []\n";
    let lock = r#"
https "api.example.org" "/v2/items" {
  row []
  order []
  id: bigint []
  email: text [trusted]
  key(.id)
}
"#;
    let unit = check_fixture(src, pol, lock)?;
    let p1 =
        r#"{"items":[{"id":1,"email":"a@x.org"},{"id":"bad","email":"b@x.org"}],"has_more":true}"#;
    let p2 = r#"{"items":[{"id":2,"email":"nope"},{"id":3}],"has_more":true}"#;
    let p3 = r#"{"items":[{"id":4,"email":"c@x.org"}],"has_more":false}"#;
    let pages_owned = [p1.to_owned(), p2.to_owned(), p3.to_owned()];

    let server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |req, idx| {
            assert_eq!(
                req.headers.get("authorization").map(String::as_str),
                Some("Bearer super-secret-tok-123")
            );
            ScriptedResponse::ok_json(&pages_owned[idx])
        }),
    )?;

    let secret = SecretBuf::new(b"super-secret-tok-123".to_vec());
    let (ok_rows, bad_rows, stats) =
        collect_https(&unit, &[], Some(&secret), &HttpsLimits::default(), &server)?;

    assert_eq!(stats.pages_fetched, 3);
    assert_eq!(stats.connections_opened, 1);
    assert_eq!(ok_rows.len(), 2);
    assert_eq!(bad_rows.len(), 3);
    assert_eq!(bad_rows[0][0].1, Payload::Int(2));
    assert_eq!(bad_rows[0][1].1, Payload::Text("id".into()));
    assert_eq!(bad_rows[0][2].1, Payload::Text("decode".into()));
    assert_eq!(bad_rows[1][0].1, Payload::Int(3));
    assert_eq!(bad_rows[1][1].1, Payload::Text("email".into()));
    assert_eq!(bad_rows[1][2].1, Payload::Text("constraint".into()));
    assert_eq!(bad_rows[2][0].1, Payload::Int(4));
    assert_eq!(bad_rows[2][1].1, Payload::Text(String::new()));
    assert_eq!(bad_rows[2][2].1, Payload::Text("shape".into()));

    let live_pages = vec![
        Page(
            vec![
                Record::Row(vec![
                    Value(ScalarTy(dana::ir::Base::Int, false), Payload::Int(1)),
                    Value(
                        ScalarTy(dana::ir::Base::Text, false),
                        Payload::Text("a@x.org".into()),
                    ),
                ]),
                Record::Invalid("id".into(), "decode".into()),
            ],
            PageMeta::HasMore(true),
        ),
        Page(
            vec![
                Record::Row(vec![
                    Value(ScalarTy(dana::ir::Base::Int, false), Payload::Int(2)),
                    Value(
                        ScalarTy(dana::ir::Base::Text, false),
                        Payload::Text("nope".into()),
                    ),
                ]),
                Record::Invalid(String::new(), "shape".into()),
            ],
            PageMeta::HasMore(true),
        ),
        Page(
            vec![Record::Row(vec![
                Value(ScalarTy(dana::ir::Base::Int, false), Payload::Int(4)),
                Value(
                    ScalarTy(dana::ir::Base::Text, false),
                    Payload::Text("c@x.org".into()),
                ),
            ])],
            PageMeta::HasMore(false),
        ),
    ];
    let env_ir = Environment(vec![Input::PagesInput(0, live_pages)], vec![], vec![]);
    let req_ir = Request(unit.program.clone(), unit.context.clone(), env_ir, vec![]);
    let mut oracle_events_buf = Vec::new();
    let oracle_res = oracle_eval(req_ir.clone(), &mut oracle_events_buf);
    let IrResult::Ok(_, oracle_events, oracle_intents, _) = &oracle_res else {
        return Err(format!("oracle eval failed: {oracle_res:?}"));
    };
    assert_eq!(oracle_events, &stats.events);
    assert_eq!(&oracle_events_buf, &stats.events);
    assert_eq!(oracle_intents[0].1, ok_rows);
    assert_eq!(oracle_intents[1].1, bad_rows);

    let danacore =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build/bin/danacore");
    if danacore.is_file() {
        let dir = temp_test_dir("lean-parity")?;
        let req_path = dir.join("req.eval");
        let wire_in = format!("{}\n", Wire::render(&req_ir));
        fs::write(&req_path, &wire_in).map_err(|e| e.to_string())?;
        let out = Command::new(&danacore)
            .arg("eval")
            .arg(&req_path)
            .output()
            .map_err(|e| format!("failed to run danacore: {e}"))?;
        assert!(
            out.status.success(),
            "danacore failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let lean_out = String::from_utf8(out.stdout).map_err(|e| e.to_string())?;
        assert_eq!(lean_out, format!("{}\n", Wire::render(&oracle_res)));
        let _ = fs::remove_dir_all(&dir);
    }

    let dir = temp_test_dir("live-run")?;
    let dana_file = dir.join("job.dana");
    fs::write(&dana_file, src).map_err(|e| e.to_string())?;
    let sec_file = write_secret_0600(&dir, "api_tok.secret", b"super-secret-tok-123")?;

    let server2 = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |_, idx| {
            let body = match idx % 3 {
                0 => p1,
                1 => p2,
                _ => p3,
            };
            ScriptedResponse::ok_json(body)
        }),
    )?;
    let mut overrides = BTreeMap::new();
    overrides.insert(
        "api.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: server2.addr,
            ca_cert_path: Some(server2.cert_path.to_string_lossy().into_owned()),
        },
    );
    let https_opts = HttpsRuntimeOptions {
        overrides,
        limits: HttpsLimits::default(),
    };
    let mut secret_files = BTreeMap::new();
    secret_files.insert("api_tok".to_owned(), sec_file);
    let cfg = RunConfig {
        file: dana_file,
        policy: parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?,
        lock: Some(parse_lock(lock.as_bytes()).map_err(|e| e.to_string())?),
        root: None,
        db_bindings: BTreeMap::new(),
        secret_files,
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let run_out = run_with_config_full(&cfg, true, &https_opts)?;
    assert!(run_out.contains("a@x.org"));
    assert!(run_out.contains("c@x.org"));
    assert!(run_out.contains("constraint"));
    assert!(!run_out.contains("super-secret-tok-123"));

    let dry_out = dry_run_with_config_with_https(&cfg, &https_opts)?;
    assert!(dry_out.contains("rows: 2"));
    assert!(dry_out.contains("rows: 3"));
    assert!(!dry_out.contains("super-secret-tok-123"));
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn cursor_and_link_header_pagination_and_reconnect() -> Result<(), String> {
    let cursor_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/cursor",
  paginate: cursor(param: "after", items: "rows", next: "next", max_pages: 4)
) as Entry
sink out = stdout from s.ok
"#;
    let cursor_pol = "allow https \"api.example.org\" \"/cursor\" none []\n";
    let cursor_lock = r#"
https "api.example.org" "/cursor" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let unit = check_fixture(cursor_src, cursor_pol, cursor_lock)?;
    let server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|req, idx| match idx {
            0 => {
                assert_eq!(req.target, "/cursor");
                ScriptedResponse::ok_with_headers(
                    br#"{"rows":[{"id":10}],"next":"a+b/c=1&2"}"#,
                    &[],
                    true,
                )
            }
            _ => {
                assert_eq!(req.target, "/cursor?after=a%2Bb%2Fc%3D1%262");
                ScriptedResponse::ok_json(r#"{"rows":[{"id":20}],"next":null}"#)
            }
        }),
    )?;
    let (ok_rows, bad_rows, stats) =
        collect_https(&unit, &[], None, &HttpsLimits::default(), &server)?;
    assert_eq!(stats.pages_fetched, 2);
    assert_eq!(stats.connections_opened, 2);
    assert!(bad_rows.is_empty());
    assert_eq!(ok_rows.len(), 2);
    assert_eq!(
        stats.events[1],
        RequestEvent(
            0,
            "api.example.org".into(),
            "/cursor".into(),
            vec![("after".into(), "a+b/c=1&2".into())]
        )
    );

    let link_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/linked",
  paginate: link_header(items: "rows", max_pages: 4)
) as Entry
sink out = stdout from s.ok
"#;
    let link_pol =
        "allow https \"api.example.org\" \"/linked\" none query_keys [\"cursor\", \"limit\"] []\n";
    let link_lock = r#"
https "api.example.org" "/linked" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let link_unit = check_fixture(link_src, link_pol, link_lock)?;
    let link_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|req, idx| match idx {
            0 => {
                assert_eq!(req.target, "/linked");
                ScriptedResponse::ok_with_headers(
                    br#"{"rows":[{"id":1}]}"#,
                    &[
                        (
                            "Link",
                            "<https://api.example.org/linked?cursor=p0>; rel=\"prev\"",
                        ),
                        (
                            "Link",
                            "<https://api.example.org/linked?cursor=p2&limit=5>; rel=\"next\"",
                        ),
                    ],
                    false,
                )
            }
            _ => {
                assert_eq!(req.target, "/linked?cursor=p2&limit=5");
                ScriptedResponse::ok_with_headers(
                    br#"{"rows":[{"id":2}]}"#,
                    &[(
                        "Link",
                        "<https://api.example.org/linked?cursor=p1>; rel=\"prev\"",
                    )],
                    false,
                )
            }
        }),
    )?;
    let qk = vec!["cursor".to_owned(), "limit".to_owned()];
    let (ok_rows, _, stats) =
        collect_https(&link_unit, &qk, None, &HttpsLimits::default(), &link_server)?;
    assert_eq!(stats.pages_fetched, 2);
    assert_eq!(stats.connections_opened, 1);
    assert_eq!(ok_rows.len(), 2);

    assert_eq!(
        parse_link_header("<https://api.example.org/linked?cursor=p2>; rel=\"next\""),
        PageMeta::Link(Some(LinkTarget(
            "https".into(),
            "api.example.org".into(),
            443,
            "/linked".into(),
            vec![("cursor".into(), "p2".into())]
        )))
    );
    Ok(())
}
