#![forbid(unsafe_code)]

use crate::dana_bin;
use crate::temp::TempDir;
use dana_core::frontend::json::{self, Json};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_exec::runtime::explain::{
    ExplainConstants, explain_source_json_with_constants, explain_source_with_constants,
};
use std::fs;
use std::process::Command;

#[test]
fn explain_masks_validate_pattern_by_default_and_surfaces_all_constants_in_human_mode()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"file "records.csv" {
  row []
  order []
  code: text []
  dept: text [trusted]
  score: bigint []
  amount: numeric []
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "records.csv" []"#)?;
    let src = r#"param cutoff: Decimal = 12.50
schema Record {
  code: Text
  dept: Text
  score: Int where .score >= 10
  amount: Decimal where .amount >= cutoff
}
source records = file("records.csv") as Record
pipeline ranked = records.ok
  |> derive(
    clean_code: validate_pattern(.code, "^[A-Z]{2}-[0-9]{4}$"),
    band: bucket(.score, 25),
    rounded: .amount.round_to(2),
    label: "PREFIX-${.dept}-SUFFIX"
  )
  |> where(.dept != "INTERNAL_FILTER_SECRET" and .dept != "line1\nline2\\\$" )
  |> window(partition_by: [.dept], order_by: [asc(.score)], avg3: rolling_mean(.score, 3))
  |> limit(7)
pipeline stats = records.ok
  |> group_by(.dept)
  |> summarize(p95: percentile(.amount, 0.95))
sink out_ranked = stdout from ranked
sink out_stats = stdout from stats
test "fixtures stay hidden even with show-constants" {
  fake_file(records, table {
    | code | dept | score | amount |
    | --- | --- | --- | --- |
    | "AB-1234" | "FIXTURE_DEPT_SECRET_999" | 20 | 15.00 |
  })
  assert table(stats) == table {
    | dept | p95 |
    | --- | --- |
    | "ASSERT_DEPT_SECRET_888" | 15.00 |
  }
}
"#;

    let masked_text = explain_source_with_constants(
        src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Masked,
    )?;
    let masked_json = explain_source_json_with_constants(
        src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Masked,
    )?;
    let parsed_masked = json::parse(&masked_json)?;
    assert_eq!(
        parsed_masked.obj_get("constants"),
        Some(&Json::String("masked".into()))
    );
    for report in [&masked_text, &masked_json] {
        assert!(
            report.contains("validate_pattern(.code, <Text>)"),
            "{report}"
        );
        assert!(report.contains("bucket(.score, <Int>)"), "{report}");
        assert!(report.contains("round_to(.amount, <Int>)"), "{report}");
        assert!(report.contains("rolling_mean(.score, <Int>)"), "{report}");
        assert!(
            report.contains("percentile(.amount, <Decimal>)"),
            "{report}"
        );
        assert!(report.contains("limit(p"), "{report}");
        assert!(!report.contains("n=7"), "{report}");
        assert!(!report.contains("^[A-Z]{2}-[0-9]{4}$"), "{report}");
        assert!(!report.contains("^[A_Z]"), "{report}");
        assert!(!report.contains("12.5"), "{report}");
        assert!(!report.contains("INTERNAL_FILTER_SECRET"), "{report}");
        assert!(!report.contains("PREFIX-"), "{report}");
        assert!(!report.contains("FIXTURE_DEPT_SECRET_999"), "{report}");
        assert!(!report.contains("ASSERT_DEPT_SECRET_888"), "{report}");
    }

    let concrete_text = explain_source_with_constants(
        src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Concrete,
    )?;
    let concrete_json = explain_source_json_with_constants(
        src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Concrete,
    )?;
    let parsed_concrete = json::parse(&concrete_json)?;
    assert_eq!(
        parsed_concrete.obj_get("constants"),
        Some(&Json::String("concrete".into()))
    );
    assert!(concrete_text.contains("constants: concrete"));
    assert!(
        concrete_text.contains(r#"validate_pattern(.code, "^[A-Z]{2}-[0-9]{4}$")"#),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains("score: (.score >= 10)"),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains("amount: (.amount >= 12.5)"),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains("bucket(.score, 25)"),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains("round_to(.amount, 2)"),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains(r#"label = "PREFIX-${.dept}-SUFFIX""#),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains(r#"(.dept != "INTERNAL_FILTER_SECRET")"#),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains(r#"(.dept != "line1\nline2\\$")"#),
        "{concrete_text}"
    );
    assert!(
        concrete_text.contains("rolling_mean(.score, 3)"),
        "{concrete_text}"
    );
    assert!(concrete_text.contains(", n=7)"), "{concrete_text}");
    assert!(
        concrete_text.contains("percentile(.amount, 0.95)"),
        "{concrete_text}"
    );
    assert!(!concrete_text.contains("FIXTURE_DEPT_SECRET_999"));
    assert!(!concrete_text.contains("ASSERT_DEPT_SECRET_888"));
    assert!(!concrete_json.contains("FIXTURE_DEPT_SECRET_999"));
    assert!(!concrete_json.contains("ASSERT_DEPT_SECRET_888"));

    let dir = TempDir::new("explain-const")?;
    let job_p = dir.join("job.dana");
    let pol_p = dir.join("dana.policy");
    let lock_p = dir.join("schema.lock");
    fs::write(&job_p, src)?;
    fs::write(&pol_p, "allow read file \"records.csv\" []\n")?;
    fs::write(
        &lock_p,
        "file \"records.csv\" {\n  row []\n  order []\n  code: text []\n  dept: text [trusted]\n  score: bigint []\n  amount: numeric []\n}\n",
    )?;

    let cli_ok = Command::new(dana_bin())
        .args([
            "explain",
            "--json",
            "--show-constants",
            job_p.to_str().ok_or("non-utf8")?,
            "--policy",
            pol_p.to_str().ok_or("non-utf8")?,
            "--lock",
            lock_p.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(
        cli_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&cli_ok.stderr)
    );
    let cli_parsed = json::parse(std::str::from_utf8(&cli_ok.stdout)?)?;
    assert_eq!(
        cli_parsed.obj_get("constants"),
        Some(&Json::String("concrete".into()))
    );

    let bad_eq = Command::new(dana_bin())
        .args([
            "explain",
            "--show-constants=true",
            job_p.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(!bad_eq.status.success());

    let misassoc = Command::new(dana_bin())
        .args([
            "explain",
            "--policy",
            "--show-constants",
            pol_p.to_str().ok_or("non-utf8")?,
            job_p.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(!misassoc.status.success());

    let cred_src = r#"schema Record {
  code: Text
  dept: Text
  score: Int
  amount: Decimal
}
source records = file("records.csv") as Record
pipeline p = records.ok
  |> where(.dept != "Authorization: Bearer SUPER_SECRET_BEARER_TOKEN_123456" and .dept != "postgres://admin:TOP_SECRET_PASS_999@db.example.org:5432/app")
sink out = stdout from p
"#;
    let cred_text = explain_source_with_constants(
        cred_src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Concrete,
    )?;
    let cred_json = explain_source_json_with_constants(
        cred_src.as_bytes(),
        &policy,
        Some(&lock),
        ExplainConstants::Concrete,
    )?;
    for report in [&cred_text, &cred_json] {
        assert!(
            !report.contains("SUPER_SECRET_BEARER_TOKEN_123456"),
            "{report}"
        );
        assert!(!report.contains("TOP_SECRET_PASS_999"), "{report}");
        assert!(report.contains("[REDACTED:secret]"), "{report}");
    }
    let _ = json::parse(&cred_json)?;

    let broken_fixture_src = r#"schema Record {
  code: Text
  dept: Text
  score: Int
  amount: Decimal
}
source records = file("records.csv") as Record
sink out = stdout from records.ok
test "broken fixture" {
  fake_secret("k", "FIXTURE_CANARY_NEVER_ECHO_123456")
  assert false == 1
}
"#;
    for mode in [ExplainConstants::Masked, ExplainConstants::Concrete] {
        let err = explain_source_with_constants(
            broken_fixture_src.as_bytes(),
            &policy,
            Some(&lock),
            mode,
        )
        .err()
        .ok_or("expected explain failure")?;
        assert!(err.contains("error[E"), "{err}");
        assert!(!err.contains("FIXTURE_CANARY_NEVER_ECHO_123456"), "{err}");
        let jerr = explain_source_json_with_constants(
            broken_fixture_src.as_bytes(),
            &policy,
            Some(&lock),
            mode,
        )
        .err()
        .ok_or("expected explain json failure")?;
        assert!(jerr.contains("error[E"), "{jerr}");
        assert!(!jerr.contains("FIXTURE_CANARY_NEVER_ECHO_123456"), "{jerr}");
    }

    for forbidden_cmd in [
        "check",
        "run",
        "dry-run",
        "test",
        "format",
        "ledger",
        "schema-sync",
        "infer-schema",
        "mcp",
    ] {
        let res = Command::new(dana_bin())
            .args([forbidden_cmd, "--show-constants"])
            .output()?;
        assert!(
            !res.status.success(),
            "dana {forbidden_cmd} must reject --show-constants"
        );
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(
            stderr.contains("--show-constants"),
            "unexpected stderr for {forbidden_cmd}: {stderr}"
        );
    }

    let declass_src = r#"schema Row {
  email: Text [pii]
}
source rows = file("rows.csv") as Row
pipeline rel = rows.ok |> declassify(.email, reason: "Authorization: Bearer TOK_DECLASS_APPROVE_888")
sink out = stdout from rel
"#;
    let declass_lock = dana_core::host::lock::parse_lock(
        br#"file "rows.csv" {
  row [pii]
  order [pii]
  email: text [pii, trusted]
}
"#,
    )?;
    let base_pol = dana_core::host::policy::parse_policy(br#"allow read file "rows.csv" [pii]"#)?;
    let err_msg = dana_core::frontend::check_bundle(
        &dana_core::frontend::SourceBundle::unnamed(declass_src.as_bytes().to_vec()),
        &std::collections::BTreeMap::new(),
        &base_pol,
        Some(&declass_lock),
    )
    .err()
    .ok_or("expected unapproved declassify error")?
    .render();
    let dig = err_msg
        .split("current plan digest ")
        .nth(1)
        .and_then(|rest| rest.split_whitespace().next())
        .ok_or("missing plan digest in E0201")?;
    let approve_pol_text = format!(
        "allow read file \"rows.csv\" [pii]\nallow release \"{dig}\" sink out plan 1 \"Authorization: Bearer TOK_DECLASS_APPROVE_888\" [pii]\n"
    );
    let declass_job = dir.join("declass.dana");
    let declass_pol_p = dir.join("declass.policy");
    let declass_lock_p = dir.join("declass.lock");
    fs::write(&declass_job, declass_src)?;
    fs::write(&declass_pol_p, &approve_pol_text)?;
    fs::write(
        &declass_lock_p,
        "file \"rows.csv\" {\n  row [pii]\n  order [pii]\n  email: text [pii, trusted]\n}\n",
    )?;
    for extra in [
        vec![],
        vec!["--json"],
        vec!["--show-constants"],
        vec!["--json", "--show-constants"],
    ] {
        let mut args = vec!["explain"];
        args.extend(extra);
        args.extend([
            declass_job.to_str().ok_or("non-utf8")?,
            "--policy",
            declass_pol_p.to_str().ok_or("non-utf8")?,
            "--lock",
            declass_lock_p.to_str().ok_or("non-utf8")?,
        ]);
        let out = Command::new(dana_bin()).args(&args).output()?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout)?;
        assert!(!text.contains("TOK_DECLASS_APPROVE_888"), "{text}");
        assert!(text.contains("[REDACTED:secret]"), "{text}");
    }

    let bad_imp_job = dir.join("bad_imp.dana");
    fs::write(
        &bad_imp_job,
        "import \"missing.dana\" test \"t\" { fake_secret(\"k\", \"CANARY_IMPORT_LINE_777\") assert 1 == 1 }\n",
    )?;
    for extra in [
        vec![],
        vec!["--json"],
        vec!["--show-constants"],
        vec!["--json", "--show-constants"],
    ] {
        let mut args = vec!["explain"];
        args.extend(extra);
        args.extend([bad_imp_job.to_str().ok_or("non-utf8")?]);
        let out = Command::new(dana_bin()).args(&args).output()?;
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!err.contains("CANARY_IMPORT_LINE_777"), "{err}");
    }

    let pg_lim_src = r#"schema Num {
  y: Int
}
source ns = db(App, "nums") as Num
pipeline p = ns |> derive(q: 100 / .y) |> limit(0)
sink out = stdout from p
"#;
    let pg_pol = dana_core::host::policy::parse_policy(br#"allow read db App "nums" []"#)?;
    let pg_lock = dana_core::host::lock::parse_lock(
        br#"database App postgres
table "nums" {
  row []
  order []
  y: bigint []
}
"#,
    )?;
    let pg_masked_text = explain_source_with_constants(
        pg_lim_src.as_bytes(),
        &pg_pol,
        Some(&pg_lock),
        ExplainConstants::Masked,
    )?;
    let pg_masked_json = explain_source_json_with_constants(
        pg_lim_src.as_bytes(),
        &pg_pol,
        Some(&pg_lock),
        ExplainConstants::Masked,
    )?;
    assert!(!pg_masked_text.contains("limit(0)"), "{pg_masked_text}");
    assert!(!pg_masked_json.contains("limit(0)"), "{pg_masked_json}");

    let cr_src = "schema R { note: Text }\nsource s = file(\"records.csv\") as R\npipeline p = s.ok |> where(.note == \"a\\rb\")\nsink out = stdout from p\n";
    let bs_src = "schema R { note: Text }\nsource s = file(\"records.csv\") as R\npipeline p = s.ok |> where(.note == \"a\\\\rb\")\nsink out = stdout from p\n";
    let note_lock = dana_core::host::lock::parse_lock(
        br#"file "records.csv" {
  row []
  order []
  note: text [trusted]
}
"#,
    )?;
    let cr_txt = explain_source_with_constants(
        cr_src.as_bytes(),
        &policy,
        Some(&note_lock),
        ExplainConstants::Concrete,
    )?;
    let bs_txt = explain_source_with_constants(
        bs_src.as_bytes(),
        &policy,
        Some(&note_lock),
        ExplainConstants::Concrete,
    )?;
    assert_ne!(cr_txt, bs_txt);
    assert!(cr_txt.contains(r#"logic: (.note == "a\rb")"#), "{cr_txt}");
    assert!(bs_txt.contains(r#"logic: (.note == "a\\rb")"#), "{bs_txt}");
    let cr_js = explain_source_json_with_constants(
        cr_src.as_bytes(),
        &policy,
        Some(&note_lock),
        ExplainConstants::Concrete,
    )?;
    let bs_js = explain_source_json_with_constants(
        bs_src.as_bytes(),
        &policy,
        Some(&note_lock),
        ExplainConstants::Concrete,
    )?;
    assert_ne!(cr_js, bs_js);
    let _ = json::parse(&cr_js)?;
    let _ = json::parse(&bs_js)?;

    Ok(())
}
