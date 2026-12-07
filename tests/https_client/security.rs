#![forbid(unsafe_code)]

use crate::https_client::server::{LocalTlsServer, ScriptedResponse, generate_cert_for_host};
use crate::{check_fixture, collect_https, temp_test_dir, write_secret_0600};
use dana::ffi::zlib::gzip_compress_block;
use dana::formats::StreamSinks;
use dana::formats::parquet::ParquetCompression;
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::net::https::ssrf::{
    is_globally_routable_ip, validate_bearer_token, validate_target_host_path,
};
use dana::net::https::{
    HttpsEndpointOverride, HttpsFetchContext, HttpsLimits, HttpsRuntimeOptions, stream_https_source,
};
use dana::runtime::{RunConfig, run_with_config_full};
use dana::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use std::collections::BTreeMap;
use std::fs;
use std::net::IpAddr;
use std::sync::Arc;
use std::time::Duration;

#[test]
fn ssrf_blocks_all_private_and_non_global_ips() -> Result<(), String> {
    let blocked = [
        "0.0.0.0",
        "0.1.2.3",
        "10.0.0.1",
        "10.255.255.254",
        "100.64.0.1",
        "100.127.255.254",
        "127.0.0.1",
        "127.1.2.3",
        "169.254.169.254",
        "172.16.0.1",
        "172.31.255.254",
        "192.0.0.1",
        "192.0.2.1",
        "192.88.99.1",
        "192.168.0.1",
        "198.18.0.1",
        "198.19.255.254",
        "198.51.100.1",
        "203.0.113.5",
        "224.0.0.1",
        "239.255.255.255",
        "240.0.0.1",
        "255.255.255.255",
        "::",
        "::1",
        "::ffff:127.0.0.1",
        "::ffff:169.254.169.254",
        "::ffff:93.184.216.34",
        "fc00::1",
        "fd12:3456::1",
        "fe80::1",
        "fec0::1",
        "ff02::1",
        "2001:db8::1",
        "2001:1::1",
        "2001:2::1",
        "2001:3::1",
        "2001::1",
        "2002:0a00:0001::1",
        "3fff::1",
    ];
    for raw in blocked {
        let ip: IpAddr = raw.parse().map_err(|_| format!("bad test ip {raw}"))?;
        assert!(
            !is_globally_routable_ip(ip),
            "IP {raw} should have been blocked"
        );
    }

    let allowed = [
        "1.1.1.1",
        "8.8.8.8",
        "93.184.216.34",
        "100.63.255.255",
        "100.128.0.1",
        "172.15.255.255",
        "172.32.0.1",
        "2606:2800:220:1:248:1893:25c8:1946",
    ];
    for raw in allowed {
        let ip: IpAddr = raw.parse().map_err(|_| format!("bad test ip {raw}"))?;
        assert!(
            is_globally_routable_ip(ip),
            "public IP {raw} should have been allowed"
        );
    }

    assert!(validate_target_host_path("127.0.0.1", "/items").is_err());
    assert!(validate_target_host_path("api.localhost", "/items").is_err());
    assert!(validate_target_host_path("api.internal", "/items").is_err());
    assert!(validate_target_host_path("api.example.org", "/a/../b").is_err());
    assert!(validate_target_host_path("api.example.org", "/a%2fb").is_err());
    assert!(validate_target_host_path("api.example.org", "/items#frag").is_err());
    assert!(validate_target_host_path("user@api.example.org", "/items").is_err());
    assert!(validate_target_host_path("api.example.org", "/v2/items").is_ok());

    assert!(validate_bearer_token(b"").is_err());
    assert!(validate_bearer_token(b"tok\r\nX-Evil: 1").is_err());
    assert!(validate_bearer_token(b"tok with space").is_err());
    assert!(validate_bearer_token(b"valid_tok-123.abc").is_ok());
    Ok(())
}

#[test]
fn rejects_redirects_non_200_bad_tls_smuggling_and_budgets() -> Result<(), String> {
    let src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/data",
  paginate: single(items: "rows")
) as Entry
sink out = stdout from s.ok
"#;
    let pol = "allow https \"api.example.org\" \"/data\" none []\n";
    let lock = r#"
https "api.example.org" "/data" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let unit = check_fixture(src, pol, lock)?;

    let redir = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::raw(
                b"HTTP/1.1 302 Found\r\nLocation: https://evil.example.net/\r\nContent-Length: 0\r\n\r\n"
                    .to_vec(),
                true,
            )
        }),
    )?;
    let err = collect_https(&unit, &[], None, &HttpsLimits::default(), &redir)
        .err()
        .ok_or_else(|| "redirect should fail".to_owned())?;
    assert!(err.contains("redirect"));

    let err_500 = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::raw(
                b"HTTP/1.1 500 Internal Server Error\r\nContent-Length: 21\r\n\r\nSECRET_INTERNAL_STACK"
                    .to_vec(),
                true,
            )
        }),
    )?;
    let msg = collect_https(&unit, &[], None, &HttpsLimits::default(), &err_500)
        .err()
        .ok_or_else(|| "500 should fail".to_owned())?;
    assert!(msg.contains("500"));
    assert!(!msg.contains("SECRET_INTERNAL_STACK"));

    let smuggle = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::raw(
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n0\r\n\r\n"
                    .to_vec(),
                true,
            )
        }),
    )?;
    assert!(collect_https(&unit, &[], None, &HttpsLimits::default(), &smuggle).is_err());

    let wrong_host_server = LocalTlsServer::start(
        "wrong.example.org",
        Arc::new(|_, _| ScriptedResponse::ok_json(r#"{"rows":[{"id":1}]}"#)),
    )?;
    assert!(
        collect_https(
            &unit,
            &[],
            None,
            &HttpsLimits::default(),
            &wrong_host_server
        )
        .is_err()
    );

    let untrusted_dir = temp_test_dir("untrusted-ca")?;
    let other_ca = untrusted_dir.join("other.crt");
    let other_key = untrusted_dir.join("other.key");
    generate_cert_for_host("api.example.org", &other_ca, &other_key)?;
    let good_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| ScriptedResponse::ok_json(r#"{"rows":[{"id":1}]}"#)),
    )?;
    let mut on_ok = |_: ColumnBatch| Ok(());
    let mut on_bad = |_: ColumnBatch| Ok(());
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    let bad_ca_ov = HttpsEndpointOverride {
        connect_addr: good_server.addr,
        ca_cert_path: Some(other_ca.to_string_lossy().into_owned()),
    };
    let bad_ca_ctx = HttpsFetchContext {
        source_idx: 0,
        query_keys: &[],
        bearer_secret: None,
        limits: &HttpsLimits::default(),
        endpoint_override: Some(&bad_ca_ov),
        batch_size: DEFAULT_BATCH_SIZE,
    };
    assert!(stream_https_source(&unit.program.1[0], &bad_ca_ctx, &mut sinks).is_err());
    let _ = fs::remove_dir_all(&untrusted_dir);

    let tiny_hdr = HttpsLimits {
        max_header_bytes: 32,
        ..HttpsLimits::default()
    };
    assert!(collect_https(&unit, &[], None, &tiny_hdr, &good_server).is_err());

    let tiny_limits = HttpsLimits {
        max_page_bytes: 32,
        ..HttpsLimits::default()
    };
    let big_body = format!(r#"{{"rows":[{{"id":1}}],"pad":"{}"}}"#, "x".repeat(200));
    let big_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |_, _| ScriptedResponse::ok_json(&big_body)),
    )?;
    assert!(collect_https(&unit, &[], None, &tiny_limits, &big_server).is_err());

    let gzip_bomb_plain = format!(r#"{{"rows":[{{"id":1}}],"pad":"{}"}}"#, "a".repeat(8192));
    let gzip_bomb =
        gzip_compress_block(gzip_bomb_plain.as_bytes(), 9).map_err(|e| e.to_string())?;
    let bomb_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(move |_, _| {
            ScriptedResponse::ok_with_headers(&gzip_bomb, &[("Content-Encoding", "gzip")], true)
        }),
    )?;
    let bomb_limits = HttpsLimits {
        max_page_bytes: 512,
        ..HttpsLimits::default()
    };
    assert!(collect_https(&unit, &[], None, &bomb_limits, &bomb_server).is_err());

    let slow_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::ok_json(r#"{"rows":[{"id":1}]}"#)
                .with_delay(Duration::from_millis(600))
        }),
    )?;
    let fast_deadline = HttpsLimits {
        wall_timeout: Duration::from_millis(120),
        io_timeout: Duration::from_millis(120),
        ..HttpsLimits::default()
    };
    assert!(collect_https(&unit, &[], None, &fast_deadline, &slow_server).is_err());
    Ok(())
}

#[test]
fn rejects_pagination_cycles_cap_overflow_unapproved_query_keys_and_bad_secret()
-> Result<(), String> {
    let cursor_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/cycle",
  paginate: cursor(param: "after", items: "rows", next: "next", max_pages: 5)
) as Entry
sink out = stdout from s.ok
"#;
    let cursor_pol = "allow https \"api.example.org\" \"/cycle\" none []\n";
    let cursor_lock = r#"
https "api.example.org" "/cycle" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let cursor_unit = check_fixture(cursor_src, cursor_pol, cursor_lock)?;
    let cycle_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| ScriptedResponse::ok_json(r#"{"rows":[{"id":1}],"next":"loop"}"#)),
    )?;
    assert!(
        collect_https(
            &cursor_unit,
            &[],
            None,
            &HttpsLimits::default(),
            &cycle_server
        )
        .is_err()
    );

    let cap_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/cap",
  paginate: page_number(param: "page", per_page: 1, items: "rows", has_more: "has_more", max_pages: 2)
) as Entry
sink out = stdout from s.ok
"#;
    let cap_pol = "allow https \"api.example.org\" \"/cap\" none []\n";
    let cap_lock = r#"
https "api.example.org" "/cap" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let cap_unit = check_fixture(cap_src, cap_pol, cap_lock)?;
    let cap_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, idx| {
            ScriptedResponse::ok_json(&format!(
                r#"{{"rows":[{{"id":{}}}],"has_more":true}}"#,
                idx + 1
            ))
        }),
    )?;
    assert!(collect_https(&cap_unit, &[], None, &HttpsLimits::default(), &cap_server).is_err());
    assert_eq!(cap_server.recorded_requests().len(), 2);

    let total_budget_limits = HttpsLimits {
        max_total_bytes: 220,
        ..HttpsLimits::default()
    };
    let two_page_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, idx| match idx {
            0 => ScriptedResponse::ok_json(r#"{"rows":[{"id":1}],"has_more":true}"#),
            _ => ScriptedResponse::ok_json(r#"{"rows":[{"id":2}],"has_more":false}"#),
        }),
    )?;
    assert!(collect_https(&cap_unit, &[], None, &total_budget_limits, &two_page_server).is_err());

    let link_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/lk",
  paginate: link_header(items: "rows", max_pages: 3)
) as Entry
sink out = stdout from s.ok
"#;
    let link_pol = "allow https \"api.example.org\" \"/lk\" none query_keys [\"cursor\"] []\n";
    let link_lock = r#"
https "api.example.org" "/lk" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let link_unit = check_fixture(link_src, link_pol, link_lock)?;
    let bad_links = [
        "<https://api.example.org/lk?evil=1>; rel=\"next\"",
        "<https://other.example.org/lk?cursor=2>; rel=\"next\"",
        "<http://api.example.org/lk?cursor=2>; rel=\"next\"",
        "<https://api.example.org:8443/lk?cursor=2>; rel=\"next\"",
        "<https://api.example.org/lk?cursor=2#frag>; rel=\"next\"",
        "<https://api.example.org/lk?cursor=2>; rel=\"next\", <https://api.example.org/lk?cursor=3>; rel=\"next\"",
    ];
    for hdr in bad_links {
        let h_owned = hdr.to_owned();
        let srv = LocalTlsServer::start(
            "api.example.org",
            Arc::new(move |_, _| {
                ScriptedResponse::ok_with_headers(
                    br#"{"rows":[{"id":1}]}"#,
                    &[("Link", h_owned.as_str())],
                    true,
                )
            }),
        )?;
        let qk = vec!["cursor".to_owned()];
        assert!(
            collect_https(&link_unit, &qk, None, &HttpsLimits::default(), &srv).is_err(),
            "bad Link header should have been rejected: {hdr}"
        );
    }

    let dup_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, idx| match idx {
            0 => ScriptedResponse::ok_json(r#"{"rows":[{"id":7}],"has_more":true}"#),
            _ => ScriptedResponse::ok_json(r#"{"rows":[{"id":7}],"has_more":false}"#),
        }),
    )?;
    assert!(collect_https(&cap_unit, &[], None, &HttpsLimits::default(), &dup_server).is_err());

    let dup_json_server = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| {
            ScriptedResponse::ok_json(r#"{"rows":[{"id":1,"id":2}],"has_more":false}"#)
        }),
    )?;
    assert!(
        collect_https(
            &cap_unit,
            &[],
            None,
            &HttpsLimits::default(),
            &dup_json_server
        )
        .is_err()
    );

    let auth_src = r#"
schema Entry { id: Int key(.id) }
source s = https(
  host: "api.example.org",
  path: "/auth",
  auth: bearer(secret("bad_tok")),
  paginate: single(items: "rows")
) as Entry
sink out = stdout from s.ok
"#;
    let auth_pol = "allow https \"api.example.org\" \"/auth\" \"bad_tok\" []\n";
    let auth_lock = r#"
https "api.example.org" "/auth" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#;
    let dir = temp_test_dir("bad-bearer")?;
    let dana_file = dir.join("auth.dana");
    fs::write(&dana_file, auth_src).map_err(|e| e.to_string())?;
    let sec_path = write_secret_0600(&dir, "bad.sec", b"secret-val\r\nX-Injected: 1")?;
    let srv = LocalTlsServer::start(
        "api.example.org",
        Arc::new(|_, _| ScriptedResponse::ok_json(r#"{"rows":[{"id":1}]}"#)),
    )?;
    let mut overrides = BTreeMap::new();
    overrides.insert(
        "api.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: srv.addr,
            ca_cert_path: Some(srv.cert_path.to_string_lossy().into_owned()),
        },
    );
    let mut secret_files = BTreeMap::new();
    secret_files.insert("bad_tok".to_owned(), sec_path);
    let cfg = RunConfig {
        file: dana_file,
        policy: parse_policy(auth_pol.as_bytes()).map_err(|e| e.to_string())?,
        lock: Some(parse_lock(auth_lock.as_bytes()).map_err(|e| e.to_string())?),
        root: None,
        db_bindings: BTreeMap::new(),
        secret_files,
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let res = run_with_config_full(
        &cfg,
        true,
        &HttpsRuntimeOptions {
            overrides,
            limits: HttpsLimits::default(),
        },
    );
    let err = res
        .err()
        .ok_or_else(|| "CRLF bearer secret should fail".to_owned())?;
    assert!(!err.contains("secret-val"));
    assert!(srv.recorded_requests().is_empty());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
