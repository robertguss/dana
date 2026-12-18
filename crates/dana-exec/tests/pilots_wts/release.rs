#![forbid(unsafe_code)]

use crate::common::set_mode_0600;
use crate::pilots_wts::helpers::{
    TempDir, assert_mode, assert_no_host_paths, assert_no_sentinels, mcp_call, set_dir_0700,
};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::sha256::hmac_sha256;
use dana_core::ir::{Base, Payload, ScalarTy, Value, Wire};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::mcp::McpConfig;
use dana_exec::runtime::dry_run::{PROTECTED_DRY_RUN_ACK, dry_run_with_config};
use dana_exec::runtime::explain::explain_source;
use dana_exec::runtime::{RunConfig, run_with_config};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

fn expected_pseudonym(key: &[u8], student_id: i64) -> String {
    let val = Value(ScalarTy::required(Base::Int), Payload::Int(student_id));
    let preimage = format!("(pseudonym 1 \"student_id\" {})\n", val.render());
    let digest = hmac_sha256(key, preimage.as_bytes());
    format!("1-{}", dana_core::ir::hex(&digest))
}

#[test]
fn pilot_regulated_release_staged_files_pseudonymize_shuffle_sanitize() -> Result<(), String> {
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
source awards = file("awards.jsonl") as Aid
source cohorts = file("cohorts.jsonl") as Cohort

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
file "awards.jsonl" {
  row [ferpa, financial, pii]
  order [ferpa, financial, pii]
  student_id: bigint [pii, person_id]
  enrolled_on: date [ferpa]
  aid: numeric [financial]
  note: text [ferpa, untrusted]
  key(.student_id)
}
file "cohorts.jsonl" {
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
allow read file \"awards.jsonl\" [pii, ferpa, financial]\n\
allow read file \"cohorts.jsonl\" [pii, ferpa]\n\
allow secret \"pseudo_key\"\n\
allow write file \"public/monthly.csv\" [pii, ferpa, financial]\n\
allow export file \"public/monthly.csv\" [pii, ferpa, financial]\n\
allow write file \"private/notes.csv\" [pii, ferpa, financial]\n\
allow export file \"private/notes.csv\" [pii, ferpa, financial]\n";

    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let base_policy = parse_policy(base_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let pre_unit = check_source(dana_src.as_bytes(), &base_policy, Some(&lock))
        .map_err(|d| d.render(Some(dana_src)))?;
    let digest = dana_core::ir::hex(&pre_unit.digest);

    let full_policy_txt = format!(
        "{base_policy_txt}\
allow release \"{digest}\" sink published plan 3 \"suppression\" coarser [month] [pii, ferpa, financial]\n\
allow release \"{digest}\" sink published plan 4 \"shuffle\" [pii, ferpa, financial]\n\
allow release \"{digest}\" sink linked_notes plan 7 \"pseudonymize\" [pii]\n"
    );
    let full_policy = parse_policy(full_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let checked = check_source(dana_src.as_bytes(), &full_policy, Some(&lock))
        .map_err(|d| d.render(Some(dana_src)))?;
    assert_eq!(dana_core::ir::hex(&checked.digest), digest);
    let published_plan = &checked.program.plans[checked.program.sinks[0].plan];
    assert!(published_plan.0.membership.tags.is_empty());
    assert!(published_plan.0.order.tags.is_empty());
    assert!(
        published_plan
            .0
            .fields
            .iter()
            .all(|f| f.label.tags.is_empty())
    );
    let pseudo_plan = &checked.program.plans[checked.program.sinks[1].plan];
    assert!(
        !pseudo_plan.0.fields[0]
            .label
            .tags
            .iter()
            .any(|t| t == "pii")
    );

    let dir = TempDir::new("release-pilot")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;
    let awards = root.join("awards.jsonl");
    fs::write(&awards, br#"{"student_id":501001,"enrolled_on":"2026-01-05","aid":100.00,"note":"=CMD|' /C calc'!A0"}
{"student_id":501002,"enrolled_on":"2026-01-10","aid":100.00,"note":"ok-note-2"}
{"student_id":501003,"enrolled_on":"2026-01-12","aid":100.00,"note":"ok-note-3"}
{"student_id":501004,"enrolled_on":"2026-01-18","aid":100.00,"note":"ok-note-4"}
{"student_id":501005,"enrolled_on":"2026-01-20","aid":100.00,"note":"ok-note-5"}
{"student_id":501006,"enrolled_on":"2026-02-02","aid":999.00,"note":"SMALL_MONTH_SECRET"}
{"student_id":501007,"enrolled_on":"2026-03-02","aid":888.00,"note":"SMALL_MONTH_TWO"}
{"student_id":501008,"enrolled_on":"2026-04-01","aid":150.00,"note":"apr-note-1"}
{"student_id":501009,"enrolled_on":"2026-04-03","aid":150.00,"note":"apr-note-2"}
{"student_id":501010,"enrolled_on":"2026-04-05","aid":150.00,"note":"apr-note-3"}
{"student_id":501011,"enrolled_on":"2026-04-07","aid":150.00,"note":"apr-note-4"}
{"student_id":501012,"enrolled_on":"2026-04-09","aid":150.00,"note":"apr-note-5"}
"#).map_err(|e| e.to_string())?;
    set_mode_0600(&awards)?;
    let cohorts = root.join("cohorts.jsonl");
    fs::write(
        &cohorts,
        br#"{"student_id":501001,"campus":"Main"}
{"student_id":501002,"campus":"Main"}
{"student_id":501003,"campus":"Main"}
{"student_id":501004,"campus":"Main"}
{"student_id":501005,"campus":"Main"}
{"student_id":501006,"campus":"West"}
{"student_id":501007,"campus":"East"}
{"student_id":501008,"campus":"North"}
{"student_id":501009,"campus":"North"}
{"student_id":501010,"campus":"North"}
{"student_id":501011,"campus":"North"}
{"student_id":501012,"campus":"North"}
"#,
    )
    .map_err(|e| e.to_string())?;
    set_mode_0600(&cohorts)?;
    let dana_path = ws.join("release.dana");
    fs::write(&dana_path, dana_src).map_err(|e| e.to_string())?;

    let pseudo_key = b"0123456789abcdef0123456789abcdef_secret_key";
    let key_path = dir.path().join("pseudo_key.sec");
    fs::write(&key_path, pseudo_key).map_err(|e| e.to_string())?;
    set_mode_0600(&key_path)?;

    let host_paths = [dir.path(), ws.as_path(), root.as_path(), key_path.as_path()];

    let mut secret_files = BTreeMap::new();
    secret_files.insert("pseudo_key".to_owned(), key_path.clone());
    let sentinels = [
        "SMALL_MONTH_SECRET",
        "SMALL_MONTH_TWO",
        "=CMD|",
        "ok-note-2",
        "apr-note-1",
        "Main",
        "West",
        "East",
        "North",
        "501001",
        "501006",
        "501007",
        "501012",
        "0123456789abcdef0123456789abcdef_secret_key",
        "999.00",
        "888.00",
    ];

    let ledger_dir = dir.path().join("release_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let cfg = RunConfig {
        file: dana_path,
        policy: full_policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: secret_files.clone(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: dana_exec::runtime::DurabilityConfig {
            ledger: Some(ledger_dir.join("dana.ledger")),
            ..Default::default()
        },
    };

    let dry_cfg = RunConfig {
        allow_export: false,
        ..cfg.clone()
    };
    let denied = run_with_config(&dry_cfg)
        .err()
        .ok_or_else(|| "regulated release without --allow-export must fail".to_owned())?;
    assert_no_sentinels("release-denied", &denied, &sentinels);
    assert_no_host_paths("release-denied", &denied, &host_paths);
    assert!(!root.join("public/monthly.csv").exists());
    assert!(!root.join("private/notes.csv").exists());

    let explain_out = explain_source(dana_src.as_bytes(), &full_policy, Some(&lock))?;
    assert_no_sentinels("release-explain", &explain_out, &sentinels);
    assert_no_host_paths("release-explain", &explain_out, &host_paths);
    assert!(explain_out.contains("suppression"));
    assert!(explain_out.contains("coarser=[month]"));
    assert!(explain_out.contains("shuffle"));
    assert!(explain_out.contains("pseudonymize"));
    assert!(explain_out.contains("export_gate=required"));

    let dry_out = dry_run_with_config(&dry_cfg)?;
    assert_eq!(dry_out, PROTECTED_DRY_RUN_ACK);
    assert_no_sentinels("release-dry-run", &dry_out, &sentinels);
    assert_no_host_paths("release-dry-run", &dry_out, &host_paths);
    assert!(!root.join("public/monthly.csv").exists());
    assert!(!root.join("private/notes.csv").exists());

    let mcp_cfg = McpConfig::new(ws.clone(), full_policy, Some(lock))?;
    for tool in ["check", "explain", "column_lineage"] {
        let (txt, is_err) = mcp_call(&mcp_cfg, tool, "release.dana")?;
        assert!(!is_err, "MCP {tool} failed: {txt}");
        assert_no_sentinels(&format!("release-mcp-{tool}"), &txt, &sentinels);
        assert_no_host_paths(&format!("release-mcp-{tool}"), &txt, &host_paths);
    }
    let _ = secret_files;
    assert!(!root.join("public/monthly.csv").exists());
    assert!(!root.join("private/notes.csv").exists());

    let run_out = run_with_config(&cfg)?;
    assert_eq!(run_out, "ok\n");
    assert_no_sentinels("release-run-stdout", &run_out, &sentinels);

    assert_mode(&root.join("public"), 0o700)?;
    assert_mode(&root.join("public/monthly.csv"), 0o600)?;
    let monthly_csv =
        fs::read_to_string(root.join("public/monthly.csv")).map_err(|e| e.to_string())?;
    let monthly_lines: Vec<&str> = monthly_csv.lines().collect();
    assert_eq!(monthly_lines.len(), 2);
    assert_eq!(monthly_lines[0], "month,people,total_aid");
    let monthly_rows: BTreeSet<&str> = monthly_lines[1..].iter().copied().collect();
    let expected_monthly: BTreeSet<&str> = ["2026-04-01,5,750.0"].into_iter().collect();
    assert_eq!(monthly_rows, expected_monthly);
    assert!(!monthly_csv.contains("2026-01-01"));
    assert!(!monthly_csv.contains("2026-02-01"));
    assert!(!monthly_csv.contains("2026-03-01"));
    assert!(!monthly_csv.contains("999"));
    assert!(!monthly_csv.contains("888"));

    assert_mode(&root.join("private"), 0o700)?;
    assert_mode(&root.join("private/notes.csv"), 0o600)?;
    let notes_csv =
        fs::read_to_string(root.join("private/notes.csv")).map_err(|e| e.to_string())?;
    assert!(!notes_csv.contains("0123456789abcdef0123456789abcdef_secret_key"));
    let notes_lines: Vec<&str> = notes_csv.lines().collect();
    assert_eq!(notes_lines.len(), 13);
    assert_eq!(notes_lines[0], "student_id,campus,note");

    let expected_notes = [
        (501001i64, "\"'Main\"", "\"'=CMD|' /C calc'!A0\""),
        (501002, "\"'Main\"", "\"'ok-note-2\""),
        (501003, "\"'Main\"", "\"'ok-note-3\""),
        (501004, "\"'Main\"", "\"'ok-note-4\""),
        (501005, "\"'Main\"", "\"'ok-note-5\""),
        (501006, "\"'West\"", "\"'SMALL_MONTH_SECRET\""),
        (501007, "\"'East\"", "\"'SMALL_MONTH_TWO\""),
        (501008, "\"'North\"", "\"'apr-note-1\""),
        (501009, "\"'North\"", "\"'apr-note-2\""),
        (501010, "\"'North\"", "\"'apr-note-3\""),
        (501011, "\"'North\"", "\"'apr-note-4\""),
        (501012, "\"'North\"", "\"'apr-note-5\""),
    ];
    for (idx, (sid, campus_cell, note_cell)) in expected_notes.iter().enumerate() {
        let pseudo = expected_pseudonym(pseudo_key, *sid);
        assert_eq!(pseudo.len(), 66);
        let expected_line = format!("{pseudo},{campus_cell},{note_cell}");
        assert_eq!(notes_lines[idx + 1], expected_line);
        assert!(!notes_lines[idx + 1].contains(&format!("{sid},")));
    }

    Ok(())
}
