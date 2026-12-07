#![forbid(unsafe_code)]

use crate::common::{EphemeralPostgres, set_mode_0600};
use crate::pilots_wts::helpers::{
    TempDir, assert_mode, assert_no_host_paths, assert_no_sentinels, mcp_call, set_dir_0700,
};
use crate::pilots_wts::tls::{LocalTlsServer, ScriptedResponse};
use dana::db::parse_postgres_uri;
use dana::db::postgres::PostgresClient;
use dana::formats::parquet::ParquetCompression;
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::mcp::McpConfig;
use dana::net::https::{HttpsEndpointOverride, HttpsLimits, HttpsRuntimeOptions};
use dana::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config_with_https};
use dana::runtime::explain::explain_source;
use dana::runtime::{RunConfig, run_with_config_full};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;

fn fetch_students(client: &mut PostgresClient) -> Result<Vec<(i64, String, String)>, String> {
    let mut rows = Vec::new();
    client.query_rows_text(
        "SELECT student_id, email, program FROM students ORDER BY student_id ASC",
        &[],
        |_, cells| {
            let id: i64 = std::str::from_utf8(cells[0].ok_or("null id")?)
                .map_err(|e| e.to_string())?
                .parse()
                .map_err(|e: std::num::ParseIntError| e.to_string())?;
            let email = std::str::from_utf8(cells[1].ok_or("null email")?)
                .map_err(|e| e.to_string())?
                .to_owned();
            let prog = std::str::from_utf8(cells[2].ok_or("null prog")?)
                .map_err(|e| e.to_string())?
                .to_owned();
            rows.push((id, email, prog));
            Ok(())
        },
    )?;
    Ok(rows)
}

#[test]
fn pilot_registrar_sync_live_tls_postgres_quarantine_and_zero_leaks() -> Result<(), String> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let pg_uri_str = pg.uri_verify_full();
    let pg_uri = parse_postgres_uri(&pg_uri_str)?;
    let mut client = PostgresClient::connect(&pg_uri)?;
    client.execute(
        "CREATE TABLE students (student_id BIGINT NOT NULL PRIMARY KEY, email TEXT NOT NULL, program TEXT NOT NULL)",
        &[],
    )?;
    client.execute(
        "INSERT INTO students (student_id, email, program) VALUES (1001, 'alice.existing@wts.edu', 'MDiv')",
        &[],
    )?;

    let bearer_val = "wts-live-populi-token-987654321";
    let expected_auth = format!("Bearer {bearer_val}");
    let sentinels = [
        "alice.existing@wts.edu",
        "bob.secret@wts.edu",
        "BOB.SECRET@WTS.EDU",
        "carol.new@wts.edu",
        "Carol.New@WTS.EDU",
        "bad-email-sentinel",
        "1001",
        "1002",
        "1003",
        "1004",
        "MDiv",
        "ThM",
        "MAR",
        bearer_val,
        pg.password.as_str(),
    ];

    let auth_for_srv = expected_auth.clone();
    let server = LocalTlsServer::start(
        "api.populiweb.com",
        Arc::new(move |req| {
            if req.method != "GET"
                || req.headers.get("host").map(String::as_str) != Some("api.populiweb.com")
                || req.headers.get("authorization").map(String::as_str)
                    != Some(auth_for_srv.as_str())
            {
                return ScriptedResponse::status(401, "Unauthorized", "bad auth or host");
            }
            match req.target.as_str() {
                "/v2/students?page=1&per_page=200" => ScriptedResponse::ok_json(
                    r#"{"items":[{"student_id":1001,"email":"alice.existing@wts.edu","program":"MDiv"},{"student_id":1002,"email":"  BOB.SECRET@WTS.EDU ","program":"  ThM  "}],"has_more":true}"#,
                ),
                "/v2/students?page=2&per_page=200" => ScriptedResponse::ok_json(
                    r#"{"items":[{"student_id":1003,"email":"Carol.New@WTS.EDU","program":"MAR"},{"student_id":1004,"email":"bad-email-sentinel","program":"MDiv"}],"has_more":false}"#,
                ),
                _ => ScriptedResponse::status(400, "Bad Request", "unexpected target"),
            }
        }),
    )?;

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let dir = TempDir::new("registrar")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("private_root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;

    let dana_src =
        fs::read_to_string(repo.join("examples/registrar_sync.dana")).map_err(|e| e.to_string())?;
    let dana_path = ws.join("registrar_sync.dana");
    fs::write(&dana_path, &dana_src).map_err(|e| e.to_string())?;

    let policy =
        parse_policy(&fs::read(repo.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(repo.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let sec_path = dir.path().join("registrar_token.secret");
    fs::write(&sec_path, bearer_val.as_bytes()).map_err(|e| e.to_string())?;
    set_mode_0600(&sec_path)?;

    let host_paths = [
        dir.path(),
        ws.as_path(),
        root.as_path(),
        sec_path.as_path(),
        pg.cert_path.as_path(),
        server.cert_path.as_path(),
    ];

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Seminary".to_owned(), pg_uri_str);
    let mut secret_files = BTreeMap::new();
    secret_files.insert("registrar_token".to_owned(), sec_path.clone());

    let mut overrides = BTreeMap::new();
    overrides.insert(
        "api.populiweb.com".to_owned(),
        HttpsEndpointOverride {
            connect_addr: server.addr,
            ca_cert_path: Some(server.cert_path.to_string_lossy().into_owned()),
        },
    );
    let https_opts = HttpsRuntimeOptions {
        overrides,
        limits: HttpsLimits::default(),
    };

    let cfg_no_export = RunConfig {
        file: dana_path,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: db_bindings.clone(),
        secret_files: secret_files.clone(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let denied = run_with_config_full(&cfg_no_export, true, &https_opts)
        .err()
        .ok_or_else(|| "registrar_sync without --allow-export must fail".to_owned())?;
    assert_no_sentinels("denied-run", &denied, &sentinels);
    assert_no_host_paths("denied-run", &denied, &host_paths);
    assert!(server.recorded_requests().is_empty());
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let explain_out = explain_source(dana_src.as_bytes(), &policy, Some(&lock))?;
    assert_no_sentinels("explain", &explain_out, &sentinels);
    assert_no_host_paths("explain", &explain_out, &host_paths);
    assert!(explain_out.contains("export_gate=required"));
    assert!(
        explain_out.contains(
            r#"https("api.populiweb.com", "/v2/students", auth=secret("registrar_token"))"#
        )
    );
    assert!(explain_out.contains(r#"db_upsert(Seminary, "students", key=[student_id])"#));

    let dry_out = dry_run_with_config_with_https(&cfg_no_export, &https_opts)?;
    assert_eq!(dry_out, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("dry-run", &dry_out, &sentinels);
    assert_no_host_paths("dry-run", &dry_out, &host_paths);
    assert_eq!(server.recorded_requests().len(), 2);
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let mcp_cfg = McpConfig::new(
        ws.clone(),
        policy,
        Some(lock),
        Some(root.clone()),
        db_bindings,
        secret_files,
        https_opts.clone(),
    )?;
    for tool in ["check", "explain", "test", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "registrar_sync.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("mcp-{tool}"), &txt, &sentinels);
        assert_no_host_paths(&format!("mcp-{tool}"), &txt, &host_paths);
        if tool == "dry_run" {
            assert_eq!(txt, PROTECTED_DRY_RUN_ACK);
        }
    }
    assert_eq!(server.recorded_requests().len(), 4);
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let mut cfg_export = cfg_no_export;
    cfg_export.allow_export = true;
    let run_out = run_with_config_full(&cfg_export, true, &https_opts)?;
    assert_eq!(run_out, "ok\n");
    assert_no_sentinels("run-stdout", &run_out, &sentinels);
    assert_no_host_paths("run-stdout", &run_out, &host_paths);
    assert_eq!(server.recorded_requests().len(), 6);

    let expected_rows = vec![
        (1001, "alice.existing@wts.edu".into(), "MDiv".into()),
        (1002, "bob.secret@wts.edu".into(), "ThM".into()),
        (1003, "carol.new@wts.edu".into(), "MAR".into()),
    ];
    assert_eq!(fetch_students(&mut client)?, expected_rows);

    let reports_dir = root.join("reports");
    let quarantine_path = reports_dir.join("rejected.jsonl");
    assert_mode(&reports_dir, 0o700)?;
    assert_mode(&quarantine_path, 0o600)?;
    let q_txt = fs::read_to_string(&quarantine_path).map_err(|e| e.to_string())?;
    assert_eq!(
        q_txt.trim(),
        r#"{"line":4,"column":"email","error_kind":"constraint"}"#
    );
    assert!(!q_txt.contains("bad-email-sentinel"));

    let rerun_out = run_with_config_full(&cfg_export, true, &https_opts)?;
    assert_eq!(rerun_out, "ok\n");
    assert_eq!(fetch_students(&mut client)?, expected_rows);
    assert_eq!(
        fs::read_to_string(&quarantine_path)
            .map_err(|e| e.to_string())?
            .trim(),
        r#"{"line":4,"column":"email","error_kind":"constraint"}"#
    );

    let recorded = server.recorded_requests();
    assert_eq!(recorded.len(), 8);
    for (i, req) in recorded.iter().enumerate() {
        assert_eq!(req.method, "GET");
        assert_eq!(
            req.headers.get("host").map(String::as_str),
            Some("api.populiweb.com")
        );
        assert_eq!(
            req.headers.get("authorization").map(String::as_str),
            Some(expected_auth.as_str())
        );
        let expected_target = if i % 2 == 0 {
            "/v2/students?page=1&per_page=200"
        } else {
            "/v2/students?page=2&per_page=200"
        };
        assert_eq!(req.target, expected_target);
    }

    Ok(())
}
