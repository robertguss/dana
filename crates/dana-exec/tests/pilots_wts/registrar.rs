#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::pilots_wts::helpers::{
    TempDir, assert_mode, assert_no_host_paths, assert_no_sentinels, mcp_call, set_dir_0700,
};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_exec::db::parse_postgres_uri;
use dana_exec::db::postgres::PostgresClient;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::mcp::McpConfig;
use dana_exec::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config};
use dana_exec::runtime::explain::explain_source;
use dana_exec::runtime::{RunConfig, run_with_config};
use std::collections::BTreeMap;
use std::fs;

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
fn pilot_registrar_sync_staged_jsonl_postgres_quarantine_and_zero_leaks() -> Result<(), String> {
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
        pg.password.as_str(),
    ];

    let repo = crate::repo::repo_root();
    let dir = TempDir::new("registrar")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("private_root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;
    let staging = root.join("staging");
    set_dir_0700(&staging)?;
    let staged = staging.join("registrar_students.jsonl");
    fs::write(
        &staged,
        br#"{"student_id":1001,"email":"alice.existing@wts.edu","program":"MDiv"}
{"student_id":1002,"email":"  BOB.SECRET@WTS.EDU ","program":"  ThM  "}
{"student_id":1003,"email":"Carol.New@WTS.EDU","program":"MAR"}
{"student_id":1004,"email":"bad-email-sentinel","program":"MDiv"}
"#,
    )
    .map_err(|e| e.to_string())?;
    crate::common::set_mode_0600(&staged)?;

    let dana_src =
        fs::read_to_string(repo.join("examples/registrar_sync.dana")).map_err(|e| e.to_string())?;
    let dana_path = ws.join("registrar_sync.dana");
    fs::write(&dana_path, &dana_src).map_err(|e| e.to_string())?;

    let policy =
        parse_policy(&fs::read(repo.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(repo.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let host_paths = [
        dir.path(),
        ws.as_path(),
        root.as_path(),
        pg.cert_path.as_path(),
    ];

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Seminary".to_owned(), pg_uri_str);
    let secret_files = BTreeMap::new();
    let cfg_no_export = RunConfig {
        file: dana_path,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: db_bindings.clone(),
        secret_files: secret_files.clone(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let denied = run_with_config(&cfg_no_export)
        .err()
        .ok_or_else(|| "registrar_sync without --allow-export must fail".to_owned())?;
    assert_no_sentinels("denied-run", &denied, &sentinels);
    assert_no_host_paths("denied-run", &denied, &host_paths);
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let explain_out = explain_source(dana_src.as_bytes(), &policy, Some(&lock))?;
    assert_no_sentinels("explain", &explain_out, &sentinels);
    assert_no_host_paths("explain", &explain_out, &host_paths);
    assert!(explain_out.contains("export_gate=required"));
    assert!(explain_out.contains(r#"file("staging/registrar_students.jsonl")"#));
    assert!(explain_out.contains(r#"db_upsert(Seminary, "students", key=[student_id])"#));

    let dry_out = dry_run_with_config(&cfg_no_export)?;
    assert_eq!(dry_out, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("dry-run", &dry_out, &sentinels);
    assert_no_host_paths("dry-run", &dry_out, &host_paths);
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let mcp_cfg = McpConfig::new(ws.clone(), policy, Some(lock))?;
    for tool in ["check", "explain", "test", "column_lineage"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "registrar_sync.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("mcp-{tool}"), &txt, &sentinels);
        assert_no_host_paths(&format!("mcp-{tool}"), &txt, &host_paths);
    }
    let _ = (db_bindings, secret_files);
    assert!(!root.join("reports/rejected.jsonl").exists());
    assert_eq!(
        fetch_students(&mut client)?,
        vec![(1001, "alice.existing@wts.edu".into(), "MDiv".into())]
    );

    let ledger_dir = dir.path().join("reg_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let mut cfg_export = cfg_no_export;
    cfg_export.allow_export = true;
    cfg_export.durability.ledger = Some(ledger_dir.join("dana.ledger"));
    let run_out = run_with_config(&cfg_export)?;
    assert_eq!(run_out, "ok\n");
    assert_no_sentinels("run-stdout", &run_out, &sentinels);
    assert_no_host_paths("run-stdout", &run_out, &host_paths);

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

    let rerun_out = run_with_config(&cfg_export)?;
    assert_eq!(rerun_out, "ok\n");
    assert_eq!(fetch_students(&mut client)?, expected_rows);
    assert_eq!(
        fs::read_to_string(&quarantine_path)
            .map_err(|e| e.to_string())?
            .trim(),
        r#"{"line":4,"column":"email","error_kind":"constraint"}"#
    );

    Ok(())
}
