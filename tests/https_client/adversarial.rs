#![forbid(unsafe_code)]

use crate::https_client::server::{LocalTlsServer, ScriptedResponse};
use crate::{check_fixture, collect_https, temp_test_dir, write_secret_0600};
use dana::ffi::SecretBuf;
use dana::formats::parquet::ParquetCompression;
use dana::frontend::run_tests;
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::ir::PageMeta;
use dana::net::https::link::parse_link_header;
use dana::net::https::ssrf::resolve_and_pin;
use dana::net::https::{HttpsEndpointOverride, HttpsLimits, HttpsRuntimeOptions};
use dana::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config_with_https};
use dana::runtime::{RunConfig, run_with_config_full};
use std::collections::BTreeMap;
use std::fs;
use std::sync::Arc;
use std::time::Duration;

fn single_entry_fixture() -> Result<dana::frontend::CheckedUnit, String> {
    let src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/adv",
  paginate: single(items: "rows")
) as Entry
sink out = stdout from s.ok
"#;
    let pol = "allow https \"api.example.org\" \"/adv\" none []\n";
    let lock = r#"
https "api.example.org" "/adv" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    check_fixture(src, pol, lock)
}

#[test]
fn stale_keepalive_reconnects_but_timeout_does_not_retry() -> Result<(), String> {
    let src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/pages",
  paginate: page_number(param: "page", per_page: 1, items: "rows", has_more: "more", max_pages: 3)
) as Entry
sink out = stdout from s.ok
"#;
    let pol = "allow https \"api.example.org\" \"/pages\" none []\n";
    let lock = r#"
https "api.example.org" "/pages" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let unit = check_fixture(src, pol, lock)?;

    let stale_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, idx| {
            match idx {
            0 => ScriptedResponse::raw(
                b"HTTP/1.1 200 OK\r\nContent-Length: 31\r\nConnection: keep-alive\r\n\r\n{\"rows\":[{\"id\":1}],\"more\":true}"
                    .to_vec(),
                true,
            ),
            _ => ScriptedResponse::ok_json(r#"{"rows":[{"id":2}],"more":false}"#),
        }
        }),
    )?;
    let (ok_rows, bad_rows, stats) =
        collect_https(&unit, &[], None, &HttpsLimits::default(), &stale_srv)?;
    assert_eq!(stats.pages_fetched, 2);
    assert_eq!(stats.connections_opened, 2);
    assert_eq!(ok_rows.len(), 2);
    assert!(bad_rows.is_empty());

    let stall_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, idx| match idx {
            0 => ScriptedResponse::ok_json(r#"{"rows":[{"id":1}],"more":true}"#),
            _ => ScriptedResponse::ok_json(r#"{"rows":[{"id":2}],"more":false}"#)
                .with_delay(Duration::from_millis(600)),
        }),
    )?;
    let limits = HttpsLimits {
        io_timeout: Duration::from_millis(120),
        wall_timeout: Duration::from_secs(5),
        ..HttpsLimits::default()
    };
    assert!(collect_https(&unit, &[], None, &limits, &stall_srv).is_err());
    assert_eq!(stall_srv.recorded_requests().len(), 2);
    Ok(())
}

#[test]
fn rejects_smuggling_framing_malformed_links_and_oversized_cursor() -> Result<(), String> {
    let unit = single_entry_fixture()?;

    let bad_wire_responses: [&[u8]; 9] = [
        b"HTTP/1.1 200 OK\r\nContent-Length: 19\r\nConnection: keep-alive\r\n\r\n{\"rows\":[{\"id\":1}]}HTTP/1.1 200 OK\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\n\r\nEXTRA",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n 13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n13 \r\n{\"rows\":[{\"id\":1}]}\r\n0\r\n\r\n",
        b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\nX-Tr: a\rb\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\nnot-a-header\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n13\r\n{\"rows\":[{\"id\":1}]}\r\n0\r\nLink: <https://api.example.org/adv>; rel=\"next\"\r\n\r\n",
        b"HTTP/1.1 200 O\x07K\r\nContent-Length: 19\r\n\r\n{\"rows\":[{\"id\":1}]}",
    ];
    for (idx, wire) in bad_wire_responses.iter().enumerate() {
        let bytes = wire.to_vec();
        let srv = LocalTlsServer::start(
            "api.example.org",
            Arc::new(move |_, _| ScriptedResponse::raw(bytes.clone(), true)),
        )?;
        assert!(
            collect_https(&unit, &[], None, &HttpsLimits::default(), &srv).is_err(),
            "malformed HTTP response case {idx} should have been rejected"
        );
    }

    let cursor_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/cur",
  paginate: cursor(param: "after", items: "rows", next: "next", max_pages: 3)
) as Entry
sink out = stdout from s.ok
"#;
    let cursor_pol = "allow https \"api.example.org\" \"/cur\" none []\n";
    let cursor_lock = r#"
https "api.example.org" "/cur" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let cursor_unit = check_fixture(cursor_src, cursor_pol, cursor_lock)?;
    let huge_cursor = "a".repeat(9000);
    let huge_body = format!(r#"{{"rows":[{{"id":1}}],"next":"{huge_cursor}"}}"#);
    let huge_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |_, _| ScriptedResponse::ok_json(&huge_body)),
    )?;
    assert!(collect_https(&cursor_unit, &[], None, &HttpsLimits::default(), &huge_srv).is_err());

    let malformed_links = [
        "<https://api.example.org:+443/lk?cursor=2>; rel=\"next\"",
        "<https://api.example.org:0443/lk?cursor=2>; rel=\"next\"",
        "<https://api.example.org:0/lk?cursor=2>; rel=\"next\"",
        "<https://api.example.org/lk?=2>; rel=\"next\"",
        "<https://api.example.org/lk?cursor=2>; rel=\"next\\",
        "<https://api.example.org/lk?cursor=é>; rel=\"next\"",
    ];
    for raw in malformed_links {
        assert_eq!(
            parse_link_header(raw),
            PageMeta::MalformedMeta,
            "malformed Link should be rejected: {raw}"
        );
    }

    assert_eq!(
        parse_link_header("<https://api.example.org/lk?cursor=1>; title=\"\\é\"; rel=\"prev\""),
        PageMeta::Link(None)
    );

    let auth_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/longtok",
  auth: bearer(secret("jwt")),
  paginate: single(items: "rows")
) as Entry
sink out = stdout from s.ok
"#;
    let auth_pol = "allow https \"api.example.org\" \"/longtok\" \"jwt\" []\n";
    let auth_lock = r#"
https "api.example.org" "/longtok" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let auth_unit = check_fixture(auth_src, auth_pol, auth_lock)?;
    let long_tok = "J".repeat(1024);
    let expected_hdr = format!("Bearer {long_tok}");
    let tok_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |req, _| {
            assert_eq!(
                req.headers.get("authorization").map(String::as_str),
                Some(expected_hdr.as_str())
            );
            ScriptedResponse::ok_json(r#"{"rows":[{"id":9}]}"#)
        }),
    )?;
    let sec = SecretBuf::new(long_tok.into_bytes());
    let (ok_rows, _, _) = collect_https(
        &auth_unit,
        &[],
        Some(&sec),
        &HttpsLimits::default(),
        &tok_srv,
    )?;
    assert_eq!(ok_rows.len(), 1);
    Ok(())
}

#[test]
fn protected_https_run_dry_run_ssrf_pin_and_offline_bearer_parity() -> Result<(), String> {
    assert!(resolve_and_pin("api.example.org", 8443).is_err());
    assert!(resolve_and_pin("127.0.0.1", 443).is_err());
    assert!(resolve_and_pin("api.internal", 443).is_err());

    let src = r#"
schema SecretRow {
  id: Int
  ssn: Text [pii]
  key(.id)
}
source s = https(
  host: "api.example.org",
  path: "/pii",
  auth: bearer(secret("pii_tok")),
  paginate: single(items: "rows"),
  allows: [pii]
) as SecretRow
sink out = file("out.jsonl", private: true, allows: [pii]) from s.ok
"#;
    let pol = concat!(
        "allow https \"api.example.org\" \"/pii\" \"pii_tok\" [pii]\n",
        "allow write file \"out.jsonl\" [pii]\n",
        "allow export file \"out.jsonl\" [pii]\n",
    );
    let lock = r#"
https "api.example.org" "/pii" {
  row [pii]
  order [pii]
  id: bigint []
  ssn: text [pii, trusted]
  key(.id)
}
"#;
    let dir = temp_test_dir("protected-https")?;
    let root_dir = dir.join("root");
    fs::create_dir_all(&root_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let dana_file = dir.join("pii.dana");
    fs::write(&dana_file, src).map_err(|e| e.to_string())?;
    let sec_file = write_secret_0600(&dir, "pii.sec", b"bearer-pii-secret-token")?;

    let ok_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| ScriptedResponse::ok_json(r#"{"rows":[{"id":1,"ssn":"999-00-1234"}]}"#)),
    )?;
    let mut overrides = BTreeMap::new();
    overrides.insert(
        "api.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: ok_srv.addr,
            ca_cert_path: Some(ok_srv.cert_path.to_string_lossy().into_owned()),
        },
    );
    let https_opts = HttpsRuntimeOptions {
        overrides,
        limits: HttpsLimits::default(),
    };
    let mut secret_files = BTreeMap::new();
    secret_files.insert("pii_tok".to_owned(), sec_file.clone());
    let base_cfg = RunConfig {
        file: dana_file.clone(),
        policy: parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?,
        lock: Some(parse_lock(lock.as_bytes()).map_err(|e| e.to_string())?),
        root: Some(root_dir.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: secret_files.clone(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };

    let denied = run_with_config_full(&base_cfg, true, &https_opts)
        .err()
        .ok_or_else(|| "protected HTTPS run without --allow-export must fail".to_owned())?;
    assert!(denied.contains("export denied"));
    assert!(ok_srv.recorded_requests().is_empty());

    let dry_ok = dry_run_with_config_with_https(&base_cfg, &https_opts)?;
    assert_eq!(dry_ok, PROTECTED_DRY_RUN_ACK);
    assert!(!root_dir.join("out.jsonl").exists());

    let mut export_cfg = base_cfg.clone();
    export_cfg.allow_export = true;
    let run_ok = run_with_config_full(&export_cfg, true, &https_opts)?;
    assert_eq!(run_ok, "ok\n");
    assert!(root_dir.join("out.jsonl").is_file());

    let fail_srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::raw(
                b"HTTP/1.1 500 Internal Server Error\r\nContent-Length: 10\r\n\r\nSECRET_ERR"
                    .to_vec(),
                true,
            )
        }),
    )?;
    let mut fail_overrides = BTreeMap::new();
    fail_overrides.insert(
        "api.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: fail_srv.addr,
            ca_cert_path: Some(fail_srv.cert_path.to_string_lossy().into_owned()),
        },
    );
    let fail_opts = HttpsRuntimeOptions {
        overrides: fail_overrides,
        limits: HttpsLimits::default(),
    };
    let run_err = run_with_config_full(&export_cfg, true, &fail_opts)
        .err()
        .ok_or_else(|| "500 should fail protected run".to_owned())?;
    assert_eq!(run_err, "execution failed (protected transcript withheld)");

    let dry_fail = dry_run_with_config_with_https(&base_cfg, &fail_opts)?;
    assert_eq!(dry_fail, PROTECTED_DRY_RUN_ACK);

    let bad_test_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/auth",
  auth: bearer(secret("tok")),
  paginate: single(items: "rows")
) as Entry
sink out = stdout from s.ok
test "space bearer rejected" {
  fake_secret("tok", "token with space")
  fake_https(s, "{\"rows\":[{\"id\":1}]}")
  assert table(s.ok) == table { | id | | --- | | 1 | }
}
"#;
    let test_pol = parse_policy(b"allow https \"api.example.org\" \"/auth\" \"tok\" []\n")
        .map_err(|e| e.to_string())?;
    let test_lock = parse_lock(
        br#"
https "api.example.org" "/auth" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let err = run_tests(bad_test_src.as_bytes(), &test_pol, Some(&test_lock))
        .err()
        .ok_or_else(|| "fake_secret with space should be rejected".to_owned())?;
    assert_eq!(err.code, "E0301");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
