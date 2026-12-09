#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::pilots_wts::helpers::{
    TempDir, assert_mode, assert_no_host_paths, assert_no_sentinels, mcp_call, set_dir_0700,
};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Adapter, Base, Column, Grain, Label, Payload, Risk, ScalarTy, Source, SourceTy, TableTy, Trust,
    Value, Wire,
};
use dana_exec::db::parse_postgres_uri;
use dana_exec::db::postgres::PostgresClient;
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::{read_parquet_metadata, stream_parquet_source};
use dana_exec::formats::parquet::thrift::CompressionCodec;
use dana_exec::mcp::McpConfig;
use dana_exec::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config};
use dana_exec::runtime::explain::explain_source;
use dana_exec::runtime::{RunConfig, run_with_config};
use dana_exec::vm::batch::{ColumnBatch, batches_to_rows};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::BufReader;

fn enrollment_verify_source() -> Source {
    Source {
        name: "verify".into(),
        ty: SourceTy(
            Adapter::File(
                "reports/enrollment.parquet".into(),
                dana_core::ir::ExtraColumns::Reject,
            ),
            TableTy {
                fields: vec![],
                membership: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                order: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                grain: Grain {
                    keys: vec![],
                    singleton: false,
                },
                outcome: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
            },
            None,
        ),
        columns: vec![
            Column {
                name: "program".into(),
                raw: "program".into(),
                ty: ScalarTy::required(Base::Text),
                label: Label {
                    tags: vec![],
                    trust: Trust::Untrusted,
                },
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "headcount".into(),
                raw: "headcount".into(),
                ty: ScalarTy::required(Base::Int),
                label: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "credits".into(),
                raw: "credits".into(),
                ty: ScalarTy::required(Base::Int),
                label: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "rank".into(),
                raw: "rank".into(),
                ty: ScalarTy::required(Base::Int),
                label: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
        ],
        keys: vec![],
    }
}

#[test]
fn pilot_enrollment_report_e2e_zero_leaks() -> Result<(), String> {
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
        "CREATE TABLE enrollments (enrollment_id BIGINT NOT NULL PRIMARY KEY, student_id BIGINT NOT NULL, credits BIGINT NOT NULL)",
        &[],
    )?;

    let student_rows = [
        (1, "s1.private@wts.edu", "Arts"),
        (2, "s2.private@wts.edu", "Arts"),
        (3, "s3.private@wts.edu", "Arts"),
        (4, "s4.private@wts.edu", "Arts"),
        (5, "s5.private@wts.edu", "Arts"),
        (6, "t1.private@wts.edu", "Theology"),
        (7, "t2.private@wts.edu", "Theology"),
        (8, "t3.private@wts.edu", "Theology"),
        (9, "t4.private@wts.edu", "Theology"),
        (10, "t5.private@wts.edu", "Theology"),
        (11, "d1.private@wts.edu", "Divinity"),
        (12, "d2.private@wts.edu", "Divinity"),
        (13, "d3.private@wts.edu", "Divinity"),
        (14, "d4.private@wts.edu", "Divinity"),
        (15, "d5.private@wts.edu", "Divinity"),
        (16, "tiny.music@wts.edu", "Music"),
        (17, "tiny.hist@wts.edu", "History"),
    ];
    for (id, mail, prog) in student_rows {
        client.execute(
            &format!("INSERT INTO students VALUES ({id}, '{mail}', '{prog}')"),
            &[],
        )?;
    }

    let enrollment_rows = [
        (11, 1, 3),
        (12, 1, 2),
        (13, 2, 3),
        (14, 3, 3),
        (15, 4, 3),
        (16, 5, 3),
        (21, 6, 4),
        (22, 7, 4),
        (23, 8, 4),
        (24, 9, 4),
        (25, 10, 4),
        (31, 11, 5),
        (32, 12, 3),
        (33, 13, 3),
        (34, 14, 3),
        (35, 15, 3),
        (41, 16, 3),
        (42, 17, 3),
    ];
    for (eid, sid, cr) in enrollment_rows {
        client.execute(
            &format!("INSERT INTO enrollments VALUES ({eid}, {sid}, {cr})"),
            &[],
        )?;
    }

    let sentinels = [
        "s1.private@wts.edu",
        "t1.private@wts.edu",
        "d1.private@wts.edu",
        "tiny.music@wts.edu",
        "tiny.hist@wts.edu",
        "Music",
        "History",
        "Theology",
        "Divinity",
        pg.password.as_str(),
    ];

    let repo = crate::repo::repo_root();
    let dir = TempDir::new("enrollment")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;

    let host_paths = [
        dir.path(),
        ws.as_path(),
        root.as_path(),
        pg.cert_path.as_path(),
    ];

    let enr_src = fs::read_to_string(repo.join("examples/enrollment_report.dana"))
        .map_err(|e| e.to_string())?;
    let enr_path = ws.join("enrollment_report.dana");
    fs::write(&enr_path, &enr_src).map_err(|e| e.to_string())?;

    let policy =
        parse_policy(&fs::read(repo.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(repo.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Seminary".to_owned(), pg_uri_str);

    let cfg_enr = RunConfig {
        file: enr_path,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: db_bindings.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let denied = run_with_config(&cfg_enr)
        .err()
        .ok_or_else(|| "enrollment_report without --allow-export must fail".to_owned())?;
    assert_no_sentinels("enr-denied", &denied, &sentinels);
    assert_no_host_paths("enr-denied", &denied, &host_paths);
    assert!(!root.join("reports/enrollment.parquet").exists());

    let explain_enr = explain_source(enr_src.as_bytes(), &policy, Some(&lock))?;
    assert_no_sentinels("enr-explain", &explain_enr, &sentinels);
    assert_no_host_paths("enr-explain", &explain_enr, &host_paths);
    assert!(explain_enr.contains("sql-pushdown(group=p2, db=Seminary, dialect=postgres)"));
    assert!(explain_enr.contains("export_gate=required"));

    let dry = dry_run_with_config(&cfg_enr)?;
    assert_eq!(dry, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("enr-dry-run", &dry, &sentinels);
    assert_no_host_paths("enr-dry-run", &dry, &host_paths);
    assert!(!root.join("reports/enrollment.parquet").exists());

    let mcp_cfg = McpConfig::new(
        ws.clone(),
        policy.clone(),
        Some(lock.clone()),
        Some(root.clone()),
        db_bindings,
        BTreeMap::new(),
    )?;
    for tool in ["check", "explain", "test", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "enrollment_report.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("enr-mcp-{tool}"), &txt, &sentinels);
        assert_no_host_paths(&format!("enr-mcp-{tool}"), &txt, &host_paths);
        if tool == "dry_run" {
            assert_eq!(txt, PROTECTED_DRY_RUN_ACK);
        }
    }
    assert!(!root.join("reports/enrollment.parquet").exists());

    let mut cfg_enr_export = cfg_enr;
    cfg_enr_export.allow_export = true;
    let run_out = run_with_config(&cfg_enr_export)?;
    assert_eq!(run_out, "ok\n");
    assert_no_sentinels("enr-run", &run_out, &sentinels);

    let pq_path = root.join("reports/enrollment.parquet");
    assert_mode(&root.join("reports"), 0o700)?;
    assert_mode(&pq_path, 0o600)?;

    let mut meta_reader = BufReader::new(File::open(&pq_path).map_err(|e| e.to_string())?);
    let pq_info = read_parquet_metadata(&mut meta_reader)?;
    assert_eq!(pq_info.meta.num_rows, 3);
    assert!(!pq_info.meta.row_groups.is_empty());
    for rg in &pq_info.meta.row_groups {
        for col in &rg.columns {
            assert_eq!(
                col.meta_data.as_ref().map(|m| m.codec),
                Some(CompressionCodec::Zstd)
            );
        }
    }

    let pq_source = enrollment_verify_source();
    let mut batches = Vec::new();
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        batches.push(b);
        Ok(())
    };
    let mut on_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: false,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    let mut br = BufReader::new(File::open(&pq_path).map_err(|e| e.to_string())?);
    stream_parquet_source(&mut br, &pq_source, None, &mut sinks)?;
    let pq_rows = batches_to_rows(&batches);
    assert_eq!(pq_rows.len(), 3);
    let actual: Vec<(Payload, Payload, Payload, Payload)> = pq_rows
        .iter()
        .map(|r| {
            (
                r[0].1.clone(),
                r[1].1.clone(),
                r[2].1.clone(),
                r[3].1.clone(),
            )
        })
        .collect();
    assert_eq!(
        actual,
        vec![
            (
                Payload::Text("Theology".into()),
                Payload::Int(5),
                Payload::Int(20),
                Payload::Int(1),
            ),
            (
                Payload::Text("Arts".into()),
                Payload::Int(5),
                Payload::Int(17),
                Payload::Int(2),
            ),
            (
                Payload::Text("Divinity".into()),
                Payload::Int(5),
                Payload::Int(17),
                Payload::Int(2),
            ),
        ]
    );

    Ok(())
}

#[test]
fn pilot_expenses_e2e() -> Result<(), String> {
    let repo = crate::repo::repo_root();
    let dir = TempDir::new("expenses")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;
    let host_paths = [dir.path(), ws.as_path(), root.as_path()];
    let exp_src =
        fs::read_to_string(repo.join("examples/expenses.dana")).map_err(|e| e.to_string())?;
    let exp_path = ws.join("expenses.dana");
    fs::write(&exp_path, &exp_src).map_err(|e| e.to_string())?;
    fs::write(
        root.join("expenses.csv"),
        "Category,Amount\nTravel,0.10\nTravel,0.20\nTravel,-1.00\n",
    )
    .map_err(|e| e.to_string())?;

    let policy =
        parse_policy(&fs::read(repo.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(repo.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;

    let mcp_cfg = McpConfig::new(
        ws.clone(),
        policy.clone(),
        Some(lock.clone()),
        Some(root.clone()),
        BTreeMap::new(),
        BTreeMap::new(),
    )?;
    let explain_exp = explain_source(exp_src.as_bytes(), &policy, Some(&lock))?;
    assert!(explain_exp.contains("(public)"));
    assert!(explain_exp.contains("export_gate=not_required"));

    let cfg_exp = RunConfig {
        file: exp_path,
        policy,
        lock: Some(lock),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let exp_out = run_with_config(&cfg_exp)?;
    assert!(exp_out.contains("Travel,0.3\n"));
    assert!(exp_out.contains("3,amount,constraint\n"));

    for tool in ["check", "explain", "test", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "expenses.dana")?;
        assert!(!is_err, "MCP expenses {tool} failed: {txt}");
        assert_no_host_paths(&format!("exp-mcp-{tool}"), &txt, &host_paths);
        if tool == "dry_run" {
            let expected_total = Value(
                ScalarTy::required(Base::Decimal),
                Payload::Decimal(300_000_000_000_000_000),
            )
            .render();
            assert!(txt.contains("Travel"));
            assert!(txt.contains(&expected_total));
            assert!(txt.contains("constraint"));
        }
    }

    Ok(())
}
