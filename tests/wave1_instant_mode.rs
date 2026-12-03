use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};

use dana::base::SourceMap;
use dana::check::{check_resolved_with_lock, resolve_module_in_dir};
use dana::cli::diff::{
    DiffFormat, compute_psi, diff_datasets, diff_script_sources, render_dataset_diff, two_sample_ks,
};
use dana::cli::peek::run_peek_with_io;
use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::syntax::TagSet;
use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use dana::formats::glob::{
    InstantLoadOpts, expand_glob, extract_hive_partitions, glob_match, load_instant_source,
};
use dana::formats::json::{JsonValue, parse_json};
use dana::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_bytes_with_options,
};
use dana::lower::lower_program;
use dana::mcp::{McpConfig, McpServer};
use dana::repl::{ReplConfig, ReplOutput, ReplSession};
use dana::runtime::{RunConfig, RunResult};
use dana::syntax::{format_module, parse_module};
use dana::vm::{VmConfig, run_exec_program_vm, run_program_tests_vm};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w13_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn check_and_test_graduated_script(path: &Path, dir: &Path) -> TestResult {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    assert!(!src.contains("1 + 1 == 2"), "placeholder test in:\n{src}");
    let mut sm = SourceMap::new();
    let fid = sm.add_file(path.display().to_string(), src.clone());
    let parsed = parse_module(fid, &src).map_err(|d| format!("parse failed: {d:?}\n{src}"))?;
    assert_eq!(
        format_module(&parsed),
        src,
        "ejected/graduated script must be canonically formatted:\n{src}"
    );
    let resolved = resolve_module_in_dir(fid, parsed, Some(dir), None, &mut sm)
        .map_err(|d| format!("resolve failed: {d:?}\n{src}"))?;
    let checked = check_resolved_with_lock(&resolved, &sm, None)
        .map_err(|d| format!("check failed: {d:?}\n{src}"))?;
    let lowered = lower_program(checked).map_err(|d| format!("lower failed: {d:?}"))?;
    let outcomes = run_program_tests_vm(
        &lowered.exec,
        None,
        &RunConfig::default(),
        &VmConfig::default(),
    );
    assert!(
        !outcomes.is_empty() && outcomes.iter().all(|o| o.passed),
        "graduated script tests must pass: {outcomes:?}"
    );
    Ok(())
}

#[test]
fn glob_hive_union_by_name_stdin_and_sqlite_loading() -> TestResult {
    let dir = temp_dir("glob");
    let p1 = dir.join("events/year=2026/month=01");
    let p2 = dir.join("events/year=2026/month=02");
    fs::create_dir_all(&p1).map_err(|e| e.to_string())?;
    fs::create_dir_all(&p2).map_err(|e| e.to_string())?;
    fs::write(
        p1.join("part1.csv"),
        "id,email,amount\n1,alice@example.com,10\n2,bob@example.com,20\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        p2.join("part2.csv"),
        "id,email,amount,region\n3,carol@example.com,30.50,west\n",
    )
    .map_err(|e| e.to_string())?;

    assert!(glob_match(
        "events/**/*.csv",
        "events/year=2026/month=01/part1.csv"
    ));
    let expanded = expand_glob("events/**/*.csv", &dir)?;
    assert_eq!(expanded.len(), 2);
    assert_eq!(
        extract_hive_partitions(&expanded[0]),
        vec![
            ("year".to_string(), "2026".to_string()),
            ("month".to_string(), "01".to_string())
        ]
    );

    let err = load_instant_source("events/**/*.csv", &dir, &InstantLoadOpts::default());
    assert!(
        err.is_err(),
        "mismatched schemas without union_by_name should error"
    );

    let loaded = load_instant_source(
        "events/**/*.csv",
        &dir,
        &InstantLoadOpts {
            union_by_name: true,
            ..InstantLoadOpts::default()
        },
    )?;
    assert_eq!(loaded.table.total_rows(), 3);
    let col_names: Vec<&str> = loaded.table.cols.iter().map(|c| c.name.as_str()).collect();
    assert!(col_names.contains(&"year"));
    assert!(col_names.contains(&"month"));
    assert!(col_names.contains(&"region"));
    let email_col = loaded
        .table
        .cols
        .iter()
        .find(|c| c.name == "email")
        .ok_or("missing email col")?;
    assert!(email_col.tags.contains("pii"));

    let pq_path = dir.join("merged.parquet");
    let pq_bytes = write_parquet_bytes_with_options(
        &loaded.table.to_table_val(),
        ParquetWriteOptions {
            compression: ParquetCompression::Uncompressed,
            ..ParquetWriteOptions::default()
        },
    )?;
    fs::write(&pq_path, pq_bytes).map_err(|e| e.to_string())?;
    let loaded_pq = load_instant_source("merged.parquet", &dir, &InstantLoadOpts::default())?;
    assert_eq!(loaded_pq.table.total_rows(), 3);

    let stdin_loaded = load_instant_source(
        "-",
        &dir,
        &InstantLoadOpts {
            stdin_bytes: Some(
                b"{\"id\":1,\"c1\":\"alice@example.com\"}\n{\"id\":2,\"c1\":\"bob@example.com\"}\n"
                    .to_vec(),
            ),
            ..InstantLoadOpts::default()
        },
    )?;
    assert_eq!(stdin_loaded.table.total_rows(), 2);
    assert!(
        stdin_loaded
            .table
            .cols
            .iter()
            .find(|c| c.name == "c1")
            .is_some_and(|c| c.tags.contains("pii"))
    );

    let db_path = dir.join("local.db");
    let conn = SqliteConn::open(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
        .map_err(|e| e.to_string())?;
    conn.execute_batch(
        "CREATE TABLE customers (id INTEGER NOT NULL, note TEXT NOT NULL, spend INTEGER NOT NULL);
         INSERT INTO customers VALUES (1, 'alice@example.com', 100), (2, 'bob@example.com', 250);",
    )
    .map_err(|e| e.to_string())?;
    drop(conn);

    let db_loaded = load_instant_source("local.db::customers", &dir, &InstantLoadOpts::default())?;
    assert_eq!(db_loaded.table.total_rows(), 2);
    assert!(
        db_loaded
            .table
            .cols
            .iter()
            .find(|c| c.name == "note")
            .is_some_and(|c| c.tags.contains("pii")),
        "SQLite direct load must content-scan and tag PII"
    );

    let open_sqlite_src = format!(
        "module OpenSqliteDemo\n\nschema Customer\n  id: Int\n  note: Text [pii]\n  spend: Int\nend\n\nfn main(files: ReadFiles, console: Console) : Unit\n  db = files.open_sqlite({:?})\n  rows = db.table(Customer, from: \"customers\") |> where(.spend >= 200) |> select(.id, .spend)\n  console.print(\"count=#{{rows.count()}}\")\nend\n",
        db_path
            .file_name()
            .ok_or("missing SQLite filename")?
            .to_string_lossy()
    );
    let mut sm = SourceMap::new();
    let fid = sm.add_file("open_sqlite.dana".to_string(), open_sqlite_src.clone());
    let parsed = parse_module(fid, &open_sqlite_src).map_err(|d| format!("{d:?}"))?;
    let resolved = resolve_module_in_dir(fid, parsed, Some(&dir), None, &mut sm)
        .map_err(|d| format!("{d:?}"))?;
    let checked = check_resolved_with_lock(&resolved, &sm, None).map_err(|d| format!("{d:?}"))?;
    let lowered = lower_program(checked).map_err(|d| format!("{d:?}"))?;
    let res = run_exec_program_vm(
        &lowered.exec,
        &RunConfig {
            work_dir: Some(dir.clone()),
            ..RunConfig::default()
        },
        &VmConfig::default(),
    );
    match res {
        RunResult::Ok { stdout, .. } => assert_eq!(stdout, vec!["count=1".to_string()]),
        other => return Err(format!("files.open_sqlite run failed: {other:?}")),
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn peek_headless_redacts_blocks_pii_sort_and_ejects_compilable_script() -> TestResult {
    let dir = temp_dir("peek");
    let csv = dir.join("sales.csv");
    fs::write(
        &csv,
        "id,email,region,amount\n1,alice@example.com,west,100\n2,bob@example.com,east,250\n3,carol@example.com,west,150\n",
    )
    .map_err(|e| e.to_string())?;
    let loaded = load_instant_source(
        &csv.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;
    let eject_path = dir.join("sales_ejected.dana");

    // Move right to `email` (col 1), try `s` (must be blocked!), move right twice to `amount` (col 3),
    // press `s` (sort asc), press `e` (eject), press `q` (quit).
    let mut keys = Cursor::new(b"lsllseq".to_vec());
    let mut screen = Vec::new();
    let ejected = run_peek_with_io(
        &loaded,
        &TagSet::empty(),
        Some(&eject_path),
        100,
        30,
        &mut keys,
        &mut screen,
    )?;
    assert_eq!(ejected, Some(eject_path.clone()));
    let rendered = String::from_utf8_lossy(&screen);
    assert!(rendered.contains("[REDACTED:pii]"));
    assert!(!rendered.contains("alice@example.com"));
    assert!(!rendered.contains("bob@example.com"));
    assert!(rendered.contains("blocked: cannot sort on redacted sensitive column"));

    check_and_test_graduated_script(&eject_path, &dir)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn dana_q_runs_pipelines_redacts_all_formats_and_graduates() -> TestResult {
    let dir = temp_dir("query");
    let csv = dir.join("orders.csv");
    fs::write(
        &csv,
        "id,email,region,amount\n1,alice@example.com,west,100\n2,bob@example.com,east,250\n3,carol@example.com,west,150\n",
    )
    .map_err(|e| e.to_string())?;
    let grad_path = dir.join("orders_query.dana");

    for fmt in [
        QueryOutputFormat::Table,
        QueryOutputFormat::Csv,
        QueryOutputFormat::Jsonl,
        QueryOutputFormat::Json,
    ] {
        let outcome = execute_query(
            &QueryRequest {
                source_spec: csv.display().to_string(),
                with_sources: Vec::new(),
                pipeline: "where(.amount >= 150) |> sort_desc(.amount)".to_string(),
                format: fmt,
                out_file: None,
                graduate_path: (fmt == QueryOutputFormat::Json).then(|| grad_path.clone()),
                allowed_show: TagSet::empty(),
                load_opts: InstantLoadOpts::default(),
            },
            &dir,
            None,
        )?;
        assert!(outcome.stdout.contains("[REDACTED:pii]"));
        assert!(!outcome.stdout.contains("bob@example.com"));
        assert!(!outcome.stdout.contains("carol@example.com"));
        assert!(outcome.stdout.contains("250"));
    }

    check_and_test_graduated_script(&grad_path, &dir)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn repl_graduate_and_mcp_graduate_script_pass_the_check_and_test_helper() -> TestResult {
    let dir = temp_dir("grad_paths");
    fs::write(
        dir.join("orders.csv"),
        "id,email,region,amount\n1,alice@example.com,west,100\n2,bob@example.com,east,250\n3,carol@example.com,west,150\n",
    )
    .map_err(|e| e.to_string())?;

    let mut session = ReplSession::new(ReplConfig {
        work_dir: dir.clone(),
        ..ReplConfig::default()
    })
    .map_err(|d| format!("{d:?}"))?;
    for line in [
        "orders = untyped.read_csv(\"orders.csv\")",
        "big = orders |> where(.amount >= 150) |> sort_desc(.amount)",
        ":graduate from_repl.dana",
    ] {
        if let ReplOutput::Error(e) = session.eval_input(line) {
            return Err(format!("`{line}`: {e}"));
        }
    }
    let from_repl = dir.join("from_repl.dana");
    check_and_test_graduated_script(&from_repl, &dir)?;
    let repl_script = fs::read_to_string(&from_repl).map_err(|e| e.to_string())?;
    assert!(
        repl_script.contains("files.read_csv(\"orders.csv\", as: Orders)"),
        "{repl_script}"
    );
    assert!(!repl_script.contains("@example.com"), "{repl_script}");

    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });
    let reply = server
        .handle_json_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"graduate_script","arguments":{"source":"orders.csv","pipeline":"where(.amount >= 150)","name":"from_mcp.dana"}}}"#,
        )
        .ok_or("no MCP reply")?;
    let payload = reply
        .get("result")
        .and_then(|r| r.get("content"))
        .and_then(|c| match c {
            JsonValue::Array(items) => items.first(),
            _ => None,
        })
        .and_then(|item| item.get("text"))
        .and_then(JsonValue::as_str)
        .ok_or("MCP reply has no text")?;
    let payload = parse_json(payload).map_err(|e| format!("{e:?}: {payload}"))?;
    let mcp_script = payload
        .get("script")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| format!("no script in {payload:?}"))?;
    assert!(
        mcp_script.contains("files.read_csv(\"orders.csv\", as: Orders)"),
        "{mcp_script}"
    );
    assert!(!mcp_script.contains("@example.com"), "{mcp_script}");
    let from_mcp = dir.join("from_mcp.dana");
    fs::write(&from_mcp, mcp_script).map_err(|e| e.to_string())?;
    check_and_test_graduated_script(&from_mcp, &dir)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn dana_diff_key_rows_ks_psi_drift_and_privacy_regression() -> TestResult {
    let dir = temp_dir("diff");
    let left_csv = dir.join("left.csv");
    let right_csv = dir.join("right.csv");
    fs::write(
        &left_csv,
        "id,email,score\n1,alice@example.com,10\n2,bob@example.com,12\n3,carol@example.com,11\n4,dave@example.com,13\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        &right_csv,
        "id,email,score,ssn\n1,alice_new@example.com,90,123-45-6789\n2,bob@example.com,95,234-56-7890\n3,carol@example.com,92,345-67-8901\n5,eve@example.com,98,456-78-9012\n",
    )
    .map_err(|e| e.to_string())?;

    let left = load_instant_source(
        &left_csv.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;
    let right = load_instant_source(
        &right_csv.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;
    let report = diff_datasets(&left, &right, Some("id"), &TagSet::empty())?;

    let kd = report.key_diff.as_ref().ok_or("missing key diff")?;
    assert_eq!(kd.inserted, 1);
    assert_eq!(kd.deleted, 1);
    assert_eq!(kd.updated, 3);
    assert_eq!(
        kd.sample_changes,
        [
            "~ key=1: email: [REDACTED:pii] -> [REDACTED:pii], score: 10 -> 90",
            "~ key=2: score: 12 -> 95",
            "~ key=3: score: 11 -> 92",
            "- key=4",
            "+ key=5",
        ]
    );

    assert!(two_sample_ks(&[10.0, 11.0, 12.0, 13.0], &[90.0, 92.0, 95.0, 98.0]) > 0.9);
    assert!(compute_psi(&[10.0, 11.0, 12.0, 13.0], &[90.0, 92.0, 95.0, 98.0], 5) > 1.0);
    assert!(
        report
            .drift
            .iter()
            .any(|d| d.column == "score" && d.ks_stat > 0.9)
    );
    assert!(
        report
            .privacy_regressions
            .iter()
            .any(|r| r.contains("ssn") && r.contains("pii"))
    );

    let md = render_dataset_diff(&report, DiffFormat::Markdown);
    assert!(md.contains("| Column | KS | PSI |"));
    assert!(md.contains("Privacy Regressions"));
    let html = render_dataset_diff(&report, DiffFormat::Html);
    assert!(html.contains("<!DOCTYPE html>"));
    let json = render_dataset_diff(&report, DiffFormat::Json);
    assert!(json.contains("\"privacy_regressions\""));
    assert!(
        json.contains(
            r#""drift":[{"column":"id","ks":0.250000,"psi":6.214583,"left_mean":2.500000,"right_mean":2.750000},{"column":"score","ks":1.000000,"psi":27.630993,"left_mean":11.500000,"right_mean":93.750000}]"#
        ),
        "{json}"
    );
    let terminal = render_dataset_diff(&report, DiffFormat::Terminal);
    assert!(
        terminal.contains(
            "  id: KS=0.250 PSI=6.215 mean=2.500->2.750 hist=█▁█▁█▁█▁ -> █▁█▁█▁▁█\n  score: KS=1.000 PSI=27.631 mean=11.500->93.750 hist=█▁▁▁▁▁▁▁ -> ▁▁▁▁▁▁▁█\n"
        ),
        "{terminal}"
    );

    let v1 = "module M\nschema S\n  id: Int\n  email: Text [pii]\n  dept: Text\nend\nfn main(out: WriteFiles(\"out\"), rows: Table(S)) : Unit\n  safe = rows |> drop(.email) |> group_by(.dept) |> summarize(n: count()) |> suppress_small_groups(min: 10)\nend\n";
    let v2 = "module M\nschema S\n  id: Int\n  email: Text\n  dept: Text\nend\nfn main(out: WriteFiles(\"out\", allows: [pii]), rows: Table(S)) : Unit\n  safe = rows |> drop(.email) |> group_by(.dept) |> summarize(n: count()) |> suppress_small_groups(min: 3)\nend\n";
    let sdiff = diff_script_sources("report.dana", "HEAD~1", v1, "HEAD", v2, &dir)?;
    assert!(
        sdiff
            .regressions
            .iter()
            .any(|r| r.contains("lost sensitivity tags [pii]"))
    );
    assert!(
        sdiff
            .regressions
            .iter()
            .any(|r| r.contains("lowered `min:` threshold from 10 to 3"))
    );
    assert!(
        sdiff
            .regressions
            .iter()
            .any(|r| r.contains("newly allows sensitive tags [pii]"))
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn peek_screen(loaded: &dana::formats::glob::LoadedSource, keys: &str) -> Result<String, String> {
    let mut input = Cursor::new(format!("{keys}q").into_bytes());
    let mut screen = Vec::new();
    run_peek_with_io(
        loaded,
        &TagSet::empty(),
        None,
        100,
        15,
        &mut input,
        &mut screen,
    )?;
    String::from_utf8(screen).map_err(|e| e.to_string())
}

#[test]
fn peek_keystroke_screens_for_sort_jump_filter_group_and_profile() -> TestResult {
    let dir = temp_dir("peek_screens");
    fs::write(
        dir.join("people.csv"),
        "id,email,region,amount,score,joined\n\
         1,alice@example.com,west,100,7.5,2024-03-01\n\
         2,bob@example.com,east,250,,2023-12-25\n\
         3,carol@example.com,west,150,9.25,2024-01-15\n\
         4,dave@example.com,north,75,3,2024-02-10\n\
         5,erin@example.com,east,300,8,2023-11-05\n\
         6,frank@example.com,west,125,,2024-04-20\n\
         7,grace@example.com,south,90,6.5,2024-05-01\n\
         8,heidi@example.com,east,410,5,2023-10-31\n",
    )
    .map_err(|e| e.to_string())?;
    let loaded = load_instant_source("people.csv", &dir, &InstantLoadOpts::default())?;
    let head = "dana peek | people.csv | 8 rows x 6 cols | tags:[pii] | keys: j/k h/l /filter s:sort c:group p:profile e:eject q:quit\n";

    for (keys, body) in [
        (
            "lslls",
            "state: sort=.amount asc | blocked: cannot sort on redacted sensitive column\n\
             col [4]: amount (Int) nulls:░░░░░░ 0% spark:█▅▁▁▃▃▁▃\n\
             | id | email          | region |*amount | score | joined     |\n\
             | -- | -------------- | ------ | ------ | ----- | ---------- |\n\
             | 4  | [REDACTED:pii] | north  | 75     | 3.0   | 2024-02-10 |\n\
             | 7  | [REDACTED:pii] | south  | 90     | 6.5   | 2024-05-01 |\n\
             | 1  | [REDACTED:pii] | west   | 100    | 7.5   | 2024-03-01 |\n\
             | 6  | [REDACTED:pii] | west   | 125    | none  | 2024-04-20 |\n\
             | 3  | [REDACTED:pii] | west   | 150    | 9.25  | 2024-01-15 |\n\
             showing 0..5 of 8 matched rows\n",
        ),
        (
            "llllG",
            "col [5]: score (Decimal?) nulls:█░░░░░ 25% spark:█▁█▁████\n\
             | id | email          | region | amount |*score | joined     |\n\
             | -- | -------------- | ------ | ------ | ----- | ---------- |\n\
             | 4  | [REDACTED:pii] | north  | 75     | 3.0   | 2024-02-10 |\n\
             | 5  | [REDACTED:pii] | east   | 300    | 8.0   | 2023-11-05 |\n\
             | 6  | [REDACTED:pii] | west   | 125    | none  | 2024-04-20 |\n\
             | 7  | [REDACTED:pii] | south  | 90     | 6.5   | 2024-05-01 |\n\
             | 8  | [REDACTED:pii] | east   | 410    | 5.0   | 2023-10-31 |\n\
             showing 3..8 of 8 matched rows\n",
        ),
        (
            "/west\n",
            "state: filter=\"west\"\n\
             col [1]: id (Int) nulls:░░░░░░ 0% spark:████████\n\
             |*id | email          | region | amount | score | joined     |\n\
             | -- | -------------- | ------ | ------ | ----- | ---------- |\n\
             | 1  | [REDACTED:pii] | west   | 100    | 7.5   | 2024-03-01 |\n\
             | 3  | [REDACTED:pii] | west   | 150    | 9.25  | 2024-01-15 |\n\
             | 6  | [REDACTED:pii] | west   | 125    | none  | 2024-04-20 |\n\
             showing 0..3 of 3 matched rows\n",
        ),
        (
            "/alice\n",
            "state: filter=\"alice\"\n\
             col [1]: id (Int) nulls:░░░░░░ 0% spark:████████\n\
             |*id | email | region | amount | score | joined |\n\
             | -- | ----- | ------ | ------ | ----- | ------ |\n\
             showing 0..0 of 0 matched rows\n",
        ),
        (
            "llc",
            "state: group_by=.region\n\
             col [3]: region (Text) nulls:░░░░░░ 0%\n\
             | region | count |\n\
             | --- | --- |\n\
             | east | 3 |\n\
             | west | 3 |\n\
             | north | 1 |\n\
             | south | 1 |\n",
        ),
        (
            "lc",
            "state: blocked: cannot group on redacted sensitive column\n\
             col [2]: email (Text) [REDACTED:pii]\n\
             | id |*email          | region | amount | score | joined     |\n\
             | -- | -------------- | ------ | ------ | ----- | ---------- |\n\
             | 1  | [REDACTED:pii] | west   | 100    | 7.5   | 2024-03-01 |\n\
             | 2  | [REDACTED:pii] | east   | 250    | none  | 2023-12-25 |\n\
             | 3  | [REDACTED:pii] | west   | 150    | 9.25  | 2024-01-15 |\n\
             | 4  | [REDACTED:pii] | north  | 75     | 3.0   | 2024-02-10 |\n\
             | 5  | [REDACTED:pii] | east   | 300    | 8.0   | 2023-11-05 |\n\
             showing 0..5 of 8 matched rows\n",
        ),
        (
            "p",
            "Dataset Profile (8 rows, 6 cols)\n\
             | Column | Type     | Null %     | Distinct   | Summary                                                           | Sparkline |\n\
             | ------ | -------- | ---------- | ---------- | ----------------------------------------------------------------- | --------- |\n\
             | id     | Int      | 0.0% (0)   | 8          | mean=4.5 sd=2.449 min=1 p25=2.75 med=4.5 p75=6.25 max=8           | ████████  |\n\
             | email  | Text     | [REDACTED] | [REDACTED] | [REDACTED:pii]                                                    | -         |\n\
             | region | Text     | 0.0% (0)   | 4          | top: \"east\" (3), \"west\" (3), \"north\" (1)                          | -         |\n\
             | amount | Int      | 0.0% (0)   | 8          | mean=187.5 sd=120.238 min=75 p25=97.5 med=137.5 p75=262.5 max=410 | █▆▁▁▃▃▁▃  |\n\
             | score  | Decimal? | 25.0% (2)  | 6          | mean=6.542 sd=2.25 min=3 p25=5.375 med=7 p75=7.875 max=9.25       | █▁█▁████  |\n\
             | joined | Date     | 0.0% (0)   | 8          | top: \"2023-10-31\" (1), \"2023-11-05\" (1), \"2023-12-25\" (1)         | -         |\n",
        ),
    ] {
        let screen = peek_screen(&loaded, keys)?;
        assert!(!screen.contains("@example.com"), "keys {keys:?}: {screen}");
        assert_eq!(
            screen.rsplit("\x1b[2J\x1b[H").next().unwrap_or_default(),
            format!("{head}{body}"),
            "keys {keys:?}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
