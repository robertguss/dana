#![forbid(unsafe_code)]

mod common;
mod pilots_wts {
    pub mod tls;
}

use common::{EphemeralPostgres, set_mode_0600};
use dana::db::parse_postgres_uri;
use dana::db::postgres::PostgresClient;
use dana::formats::StreamSinks;
use dana::formats::parquet::ParquetCompression;
use dana::formats::parquet::reader::stream_parquet_source;
use dana::frontend::check_source;
use dana::frontend::json::{self, Json};
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::ir::{
    Adapter, Base, Column, Grain, Label, Payload, Risk, ScalarTy, Source, SourceTy, TableTy, Trust,
};
use dana::mcp::McpConfig;
use dana::mcp::rpc::serve_stdio;
use dana::net::https::{HttpsEndpointOverride, HttpsLimits, HttpsRuntimeOptions};
use dana::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config_with_https};
use dana::runtime::explain::explain_source;
use dana::runtime::{RunConfig, run_with_config, run_with_config_full};
use dana::vm::batch::{ColumnBatch, batches_to_rows};
use pilots_wts::tls::{LocalTlsServer, ScriptedResponse};
use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File};
use std::io::{BufReader, Cursor};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

static PILOT_SEQ: AtomicUsize = AtomicUsize::new(1);

fn temp_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = PILOT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("dana-pilot-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(dir)
}

fn set_dir_0700(path: &Path) -> Result<(), String> {
    fs::create_dir_all(path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).map_err(|e| e.to_string())?;
    Ok(())
}

fn assert_mode(path: &Path, expected: u32) -> Result<(), String> {
    #[cfg(unix)]
    {
        let mode = fs::metadata(path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(
            mode,
            expected,
            "expected {:04o} on {}, got {:04o}",
            expected,
            path.display(),
            mode
        );
    }
    let _ = (path, expected);
    Ok(())
}

fn mcp_call(cfg: &McpConfig, tool: &str, file: &str) -> Result<(String, bool), String> {
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"{tool}","arguments":{{"file":"{file}"}}}}}}"#
    );
    let mut out = Vec::new();
    serve_stdio(cfg, Cursor::new(format!("{req}\n").as_bytes()), &mut out)?;
    let parsed = json::parse(std::str::from_utf8(&out).map_err(|e| e.to_string())?.trim())?;
    let res = parsed
        .obj_get("result")
        .ok_or_else(|| format!("missing result in {parsed:?}"))?;
    let is_err = matches!(res.obj_get("isError"), Some(Json::Bool(true)));
    let Some(Json::Array(content)) = res.obj_get("content") else {
        return Err("missing content".into());
    };
    let Some(Json::String(txt)) = content.first().and_then(|c| c.obj_get("text")) else {
        return Err("missing text".into());
    };
    Ok((txt.clone(), is_err))
}

fn assert_no_sentinels(channel: &str, output: &str, sentinels: &[&str]) {
    for &s in sentinels {
        assert!(
            !output.contains(s),
            "PRIVACY LEAK on {channel}: found sentinel '{s}' in output: {output}"
        );
    }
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
    let sentinels = [
        "alice.existing@wts.edu",
        "bob.secret@wts.edu",
        "carol.new@wts.edu",
        "bad-email-sentinel",
        bearer_val,
        pg.password.as_str(),
    ];

    let server = LocalTlsServer::start(
        "api.populiweb.com",
        Arc::new(move |req, idx| {
            assert_eq!(
                req.headers.get("authorization").map(String::as_str),
                Some("Bearer wts-live-populi-token-987654321")
            );
            match idx % 2 {
                0 => {
                    assert_eq!(req.target, "/v2/students?page=1&per_page=200");
                    ScriptedResponse::ok_json(
                        r#"{"items":[{"student_id":1001,"email":"alice.existing@wts.edu","program":"MDiv"},{"student_id":1002,"email":"  BOB.SECRET@WTS.EDU ","program":"  ThM  "}],"has_more":true}"#,
                    )
                }
                _ => {
                    assert_eq!(req.target, "/v2/students?page=2&per_page=200");
                    ScriptedResponse::ok_json(
                        r#"{"items":[{"student_id":1003,"email":"Carol.New@WTS.EDU","program":"MAR"},{"student_id":1004,"email":"bad-email-sentinel","program":"MDiv"}],"has_more":false}"#,
                    )
                }
            }
        }),
    )?;

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let dir = temp_dir("registrar")?;
    let ws = dir.join("ws");
    let root = dir.join("private_root");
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
    let sec_path = dir.join("registrar_token.secret");
    fs::write(&sec_path, bearer_val.as_bytes()).map_err(|e| e.to_string())?;
    set_mode_0600(&sec_path)?;

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Seminary".to_owned(), pg_uri_str);
    let mut secret_files = BTreeMap::new();
    secret_files.insert("registrar_token".to_owned(), sec_path);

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
        file: dana_path.clone(),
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
    assert!(!root.join("reports/rejected.jsonl").exists());

    let explain_out = explain_source(dana_src.as_bytes(), &policy, Some(&lock))?;
    assert_no_sentinels("explain", &explain_out, &sentinels);
    assert!(explain_out.contains("export_gate=required"));

    let dry_out = dry_run_with_config_with_https(&cfg_no_export, &https_opts)?;
    assert_eq!(dry_out, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("dry-run", &dry_out, &sentinels);
    assert!(!root.join("reports/rejected.jsonl").exists());

    let mcp_cfg = McpConfig::new(
        ws.clone(),
        policy.clone(),
        Some(lock.clone()),
        Some(root.clone()),
        db_bindings.clone(),
        secret_files.clone(),
        https_opts.clone(),
    )?;
    for tool in ["check", "explain", "test", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "registrar_sync.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("mcp-{tool}"), &txt, &sentinels);
    }

    let mut cfg_export = cfg_no_export;
    cfg_export.allow_export = true;
    let run_out = run_with_config_full(&cfg_export, true, &https_opts)?;
    assert_no_sentinels("run-stdout", &run_out, &sentinels);

    let mut rows: Vec<(i64, String, String)> = Vec::new();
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
    assert_eq!(
        rows,
        vec![
            (1001, "alice.existing@wts.edu".into(), "MDiv".into()),
            (1002, "bob.secret@wts.edu".into(), "ThM".into()),
            (1003, "carol.new@wts.edu".into(), "MAR".into()),
        ]
    );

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

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn pilot_enrollment_report_and_expenses_e2e_zero_leaks() -> Result<(), String> {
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
    for (id, mail, prog) in [
        (1, "s1.private@wts.edu", "Arts"),
        (2, "s2.private@wts.edu", "Arts"),
        (3, "s3.private@wts.edu", "Arts"),
        (4, "s4.private@wts.edu", "Arts"),
        (5, "s5.private@wts.edu", "Arts"),
        (6, "tiny.music@wts.edu", "Music"),
        (7, "tiny.hist@wts.edu", "History"),
    ] {
        client.execute(
            &format!("INSERT INTO students VALUES ({id}, '{mail}', '{prog}')"),
            &[],
        )?;
    }
    for (eid, sid, cr) in [
        (11, 1, 3),
        (12, 1, 2),
        (13, 2, 3),
        (14, 3, 3),
        (15, 4, 3),
        (16, 5, 3),
        (17, 6, 3),
        (18, 7, 3),
    ] {
        client.execute(
            &format!("INSERT INTO enrollments VALUES ({eid}, {sid}, {cr})"),
            &[],
        )?;
    }

    let sentinels = [
        "s1.private@wts.edu",
        "tiny.music@wts.edu",
        "tiny.hist@wts.edu",
        "Music",
        "History",
        pg.password.as_str(),
    ];

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let dir = temp_dir("enrollment")?;
    let ws = dir.join("ws");
    let root = dir.join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;

    let enr_src = fs::read_to_string(repo.join("examples/enrollment_report.dana"))
        .map_err(|e| e.to_string())?;
    let enr_path = ws.join("enrollment_report.dana");
    fs::write(&enr_path, &enr_src).map_err(|e| e.to_string())?;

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

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Seminary".to_owned(), pg_uri_str);

    let cfg_enr = RunConfig {
        file: enr_path,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: db_bindings.clone(),
        secret_files: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    assert!(run_with_config(&cfg_enr).is_err());

    let dry = dry_run_with_config_with_https(&cfg_enr, &HttpsRuntimeOptions::default())?;
    assert_eq!(dry, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("enr-dry-run", &dry, &sentinels);

    let mcp_cfg = McpConfig::new(
        ws.clone(),
        policy.clone(),
        Some(lock.clone()),
        Some(root.clone()),
        db_bindings,
        BTreeMap::new(),
        HttpsRuntimeOptions::default(),
    )?;
    for tool in ["check", "explain", "test", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "enrollment_report.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("enr-mcp-{tool}"), &txt, &sentinels);
    }

    let mut cfg_enr_export = cfg_enr;
    cfg_enr_export.allow_export = true;
    let run_out = run_with_config(&cfg_enr_export)?;
    assert_no_sentinels("enr-run", &run_out, &sentinels);

    let pq_path = root.join("reports/enrollment.parquet");
    assert_mode(&root.join("reports"), 0o700)?;
    assert_mode(&pq_path, 0o600)?;

    let pq_source = Source(
        "verify".into(),
        SourceTy(
            Adapter::File("reports/enrollment.parquet".into()),
            TableTy(
                vec![],
                Label(vec![], Trust::Trusted),
                Label(vec![], Trust::Trusted),
                Grain(vec![], false),
                Label(vec![], Trust::Trusted),
            ),
            None,
        ),
        vec![
            Column(
                "program".into(),
                "program".into(),
                ScalarTy(Base::Text, false),
                Label(vec![], Trust::Untrusted),
                Risk::Current,
                false,
                None,
            ),
            Column(
                "headcount".into(),
                "headcount".into(),
                ScalarTy(Base::Int, false),
                Label(vec![], Trust::Trusted),
                Risk::Current,
                false,
                None,
            ),
            Column(
                "credits".into(),
                "credits".into(),
                ScalarTy(Base::Int, false),
                Label(vec![], Trust::Trusted),
                Risk::Current,
                false,
                None,
            ),
            Column(
                "rank".into(),
                "rank".into(),
                ScalarTy(Base::Int, false),
                Label(vec![], Trust::Trusted),
                Risk::Current,
                false,
                None,
            ),
        ],
        vec![],
    );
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
    stream_parquet_source(&mut br, &pq_source, None, None, &mut sinks)?;
    let pq_rows = batches_to_rows(&batches);
    assert_eq!(pq_rows.len(), 1);
    assert_eq!(pq_rows[0][0].1, Payload::Text("Arts".into()));
    assert_eq!(pq_rows[0][1].1, Payload::Int(5));
    assert_eq!(pq_rows[0][2].1, Payload::Int(17));
    assert_eq!(pq_rows[0][3].1, Payload::Int(1));

    let cfg_exp = RunConfig {
        file: exp_path,
        policy,
        lock: Some(lock),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let exp_out = run_with_config(&cfg_exp)?;
    assert!(exp_out.contains("Travel"));
    assert!(exp_out.contains("0.3"));
    assert!(exp_out.contains("constraint"));
    let (mcp_exp_dry, is_err) = mcp_call(&mcp_cfg, "dry_run", "expenses.dana")?;
    assert!(!is_err);
    assert!(mcp_exp_dry.contains("Travel"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn pilot_regulated_release_cursor_link_header_pseudonymize_shuffle_sanitize() -> Result<(), String>
{
    let dana_src = r#"
schema Aid {
  student_id: Int [pii]
  enrolled_on: Date [ferpa]
  aid: Decimal [financial]
  note: Text [ferpa, untrusted]
  key(.student_id)
}
schema Cohort {
  student_id: Int [pii]
  campus: Text [ferpa, untrusted]
  key(.student_id)
}
source awards = https(
  host: "aid.example.org",
  path: "/v1/awards",
  paginate: cursor(param: "after", items: "rows", next: "next", max_pages: 5),
  allows: [pii, ferpa, financial]
) as Aid
source cohorts = https(
  host: "cohort.example.org",
  path: "/v1/cohorts",
  paginate: link_header(items: "rows", max_pages: 5),
  allows: [pii, ferpa]
) as Cohort

pipeline monthly_release = awards.ok
  |> derive(month: coarsen(.enrolled_on))
  |> group_by(.month)
  |> summarize(people: count_distinct(.student_id), total_aid: sum(.aid))
  |> suppress_small_groups(min: 5, distinct_by: .student_id)
  |> shuffle

pipeline pseudo_notes = awards.ok
  |> join_one(cohorts.ok, on: .student_id)
  |> pseudonymize(.student_id, key: secret("pseudo_key"), version: 1)
  |> select(.student_id, .campus, .note)

sink published = file("public/monthly.csv", private: true, allows: [pii, ferpa, financial]) from monthly_release
sink linked_notes = file("private/notes.csv", private: true, sanitize_formulas: true, allows: [pii, ferpa, financial]) from pseudo_notes
"#;

    let lock_txt = r#"
https "aid.example.org" "/v1/awards" {
  row [ferpa, financial, pii]
  order [ferpa, financial, pii]
  student_id: bigint [pii, person_id]
  enrolled_on: date [ferpa]
  aid: numeric [financial]
  note: text [ferpa, untrusted]
  key(.student_id)
}
https "cohort.example.org" "/v1/cohorts" {
  row [ferpa, pii]
  order [ferpa, pii]
  student_id: bigint [pii, person_id]
  campus: text [ferpa, untrusted]
  key(.student_id)
}
"#;
    let base_policy_txt = "\
min_group_size 5\n\
forbid manual_declassify\n\
allow https \"aid.example.org\" \"/v1/awards\" none [pii, ferpa, financial]\n\
allow https \"cohort.example.org\" \"/v1/cohorts\" none query_keys [\"after\"] [pii, ferpa]\n\
allow secret \"pseudo_key\"\n\
allow write file \"public/monthly.csv\" [pii, ferpa, financial]\n\
allow export file \"public/monthly.csv\" [pii, ferpa, financial]\n\
allow write file \"private/notes.csv\" [pii, ferpa, financial]\n\
allow export file \"private/notes.csv\" [pii, ferpa, financial]\n";

    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let base_policy = parse_policy(base_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let pre_unit = check_source(dana_src.as_bytes(), &base_policy, Some(&lock))
        .map_err(|d| d.render(Some(dana_src)))?;
    let digest = dana::ir::hex(&pre_unit.digest);

    let full_policy_txt = format!(
        "{base_policy_txt}\
allow release \"{digest}\" \"suppression\" coarser [month] [pii, ferpa, financial]\n\
allow release \"{digest}\" \"shuffle\" [pii, ferpa, financial]\n\
allow release \"{digest}\" \"pseudonymize\" [pii]\n"
    );
    let full_policy = parse_policy(full_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let checked = check_source(dana_src.as_bytes(), &full_policy, Some(&lock))
        .map_err(|d| d.render(Some(dana_src)))?;
    assert_eq!(dana::ir::hex(&checked.digest), digest);
    let published_plan = &checked.program.2[checked.program.3[0].2];
    assert!(published_plan.0.1.0.is_empty());
    assert!(published_plan.0.2.0.is_empty());
    assert!(published_plan.0.0.iter().all(|f| f.2.0.is_empty()));
    let pseudo_plan = &checked.program.2[checked.program.3[1].2];
    assert!(!pseudo_plan.0.0[0].2.0.iter().any(|t| t == "pii"));

    let aid_server = LocalTlsServer::start(
        "aid.example.org",
        Arc::new(|_, idx| match idx % 2 {
            0 => ScriptedResponse::ok_json(
                r#"{"rows":[
                    {"student_id":501,"enrolled_on":"2026-01-05","aid":100.00,"note":"=CMD|' /C calc'!A0"},
                    {"student_id":502,"enrolled_on":"2026-01-10","aid":100.00,"note":"ok-note-2"},
                    {"student_id":503,"enrolled_on":"2026-01-12","aid":100.00,"note":"ok-note-3"}
                ],"next":"page2"}"#,
            ),
            _ => ScriptedResponse::ok_json(
                r#"{"rows":[
                    {"student_id":504,"enrolled_on":"2026-01-18","aid":100.00,"note":"ok-note-4"},
                    {"student_id":505,"enrolled_on":"2026-01-20","aid":100.00,"note":"ok-note-5"},
                    {"student_id":506,"enrolled_on":"2026-02-02","aid":999.00,"note":"SMALL_MONTH_SECRET"},
                    {"student_id":507,"enrolled_on":"2026-03-02","aid":888.00,"note":"SMALL_MONTH_TWO"}
                ],"next":null}"#,
            ),
        }),
    )?;

    let cohort_server = LocalTlsServer::start(
        "cohort.example.org",
        Arc::new(|_, idx| match idx % 2 {
            0 => ScriptedResponse::ok_with_headers(
                br#"{"rows":[
                    {"student_id":501,"campus":"Main"},
                    {"student_id":502,"campus":"Main"},
                    {"student_id":503,"campus":"Main"}
                ]}"#,
                &[(
                    "Link",
                    "<https://cohort.example.org/v1/cohorts?after=c2>; rel=\"next\"",
                )],
                false,
            ),
            _ => ScriptedResponse::ok_json(
                r#"{"rows":[
                    {"student_id":504,"campus":"Main"},
                    {"student_id":505,"campus":"Main"},
                    {"student_id":506,"campus":"West"},
                    {"student_id":507,"campus":"East"}
                ]}"#,
            ),
        }),
    )?;

    let dir = temp_dir("release-pilot")?;
    let ws = dir.join("ws");
    let root = dir.join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;
    let dana_path = ws.join("release.dana");
    fs::write(&dana_path, dana_src).map_err(|e| e.to_string())?;

    let pseudo_key = b"0123456789abcdef0123456789abcdef_secret_key";
    let key_path = dir.join("pseudo_key.sec");
    fs::write(&key_path, pseudo_key).map_err(|e| e.to_string())?;
    set_mode_0600(&key_path)?;

    let mut secret_files = BTreeMap::new();
    secret_files.insert("pseudo_key".to_owned(), key_path);
    let mut overrides = BTreeMap::new();
    overrides.insert(
        "aid.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: aid_server.addr,
            ca_cert_path: Some(aid_server.cert_path.to_string_lossy().into_owned()),
        },
    );
    overrides.insert(
        "cohort.example.org".to_owned(),
        HttpsEndpointOverride {
            connect_addr: cohort_server.addr,
            ca_cert_path: Some(cohort_server.cert_path.to_string_lossy().into_owned()),
        },
    );
    let https_opts = HttpsRuntimeOptions {
        overrides,
        limits: HttpsLimits::default(),
    };

    let sentinels = [
        "SMALL_MONTH_SECRET",
        "=CMD|",
        "0123456789abcdef0123456789abcdef_secret_key",
        "999.00",
    ];

    let cfg = RunConfig {
        file: dana_path,
        policy: full_policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: secret_files.clone(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
    };

    let dry_cfg = RunConfig {
        allow_export: false,
        ..cfg.clone()
    };
    let dry_out = dry_run_with_config_with_https(&dry_cfg, &https_opts)?;
    assert_eq!(dry_out, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("release-dry-run", &dry_out, &sentinels);

    let mcp_cfg = McpConfig::new(
        ws,
        full_policy,
        Some(lock),
        Some(root.clone()),
        BTreeMap::new(),
        secret_files,
        https_opts.clone(),
    )?;
    for tool in ["check", "explain", "dry_run"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "release.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("release-mcp-{tool}"), &txt, &sentinels);
    }

    let run_out = run_with_config_full(&cfg, true, &https_opts)?;
    assert_no_sentinels("release-run-stdout", &run_out, &sentinels);

    let monthly_csv =
        fs::read_to_string(root.join("public/monthly.csv")).map_err(|e| e.to_string())?;
    assert!(monthly_csv.contains("2026-01-01,5,500.0"));
    assert!(!monthly_csv.contains("2026-02-01"));
    assert!(!monthly_csv.contains("2026-03-01"));
    assert!(!monthly_csv.contains("999"));
    assert!(!monthly_csv.contains("888"));

    let notes_csv =
        fs::read_to_string(root.join("private/notes.csv")).map_err(|e| e.to_string())?;
    assert!(notes_csv.contains("\"'=CMD|' /C calc'!A0\""));
    assert!(!notes_csv.contains("0123456789abcdef0123456789abcdef_secret_key"));
    let first_data_line = notes_csv
        .lines()
        .nth(1)
        .ok_or_else(|| "missing data line in notes.csv".to_owned())?;
    let pseudo_cell = first_data_line
        .split(',')
        .next()
        .ok_or_else(|| "missing pseudo cell".to_owned())?;
    assert!(
        pseudo_cell.starts_with("1-") && pseudo_cell.len() == 66,
        "expected versioned 64-hex HMAC pseudonym, got {pseudo_cell}"
    );
    assert_mode(&root.join("private/notes.csv"), 0o600)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
