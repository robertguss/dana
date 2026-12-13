#![forbid(unsafe_code)]

use dana_core::frontend::json::{self, Json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode, StepResult};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::{
    PROTECTED_DRY_RUN_ACK, dry_run_with_config, dry_run_with_preview,
};
use dana_exec::runtime::{PreviewMode, RunConfig, run_with_config};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ_1E: AtomicUsize = AtomicUsize::new(1);

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn temp_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = SEQ_1E.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("dana-1e-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    fs::canonicalize(&dir).map_err(|e| e.to_string())
}

fn clean_env(cmd: &mut Command) {
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_LOCK")
        .env_remove("DANA_POLICY");
    for (k, _) in env::vars() {
        if k.starts_with("DANA_DB_") || k.starts_with("DANA_SECRET_") {
            cmd.env_remove(&k);
        }
    }
}

fn extract_tool_text(resp: &Json) -> Result<(&str, bool), String> {
    let result = resp
        .obj_get("result")
        .ok_or_else(|| format!("missing result in {resp:?}"))?;
    let is_err = matches!(result.obj_get("isError"), Some(Json::Bool(true)));
    let Some(Json::Array(content)) = result.obj_get("content") else {
        return Err("missing content array".into());
    };
    let Some(first) = content.first() else {
        return Err("empty content array".into());
    };
    let Some(Json::String(txt)) = first.obj_get("text") else {
        return Err("missing text string".into());
    };
    Ok((txt.as_str(), is_err))
}

#[test]
fn dana_test_synthetic_diffs_bounded_on_protected_and_public_schemas() -> Result<(), String> {
    let dir = temp_dir("test_diffs")?;
    let pol = dir.join("dana.policy");
    let lock = dir.join("schema.lock");
    fs::write(&pol, "allow read file \"patients.csv\" [pii, health]\n")
        .map_err(|e| e.to_string())?;
    fs::write(
        &lock,
        "file \"patients.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  note: text [health]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;

    let mut fake_rows = String::new();
    let mut exp_rows = String::new();
    for i in 1..=15 {
        fake_rows.push_str(&format!("    | {i} | \"actual_{i}\" |\n"));
        exp_rows.push_str(&format!("    | {i} | \"expected_{i}\" |\n"));
    }
    let mismatch_src = format!(
        "schema Patient {{\n  id: Int [pii]\n  note: Text [health]\n  key(.id)\n}}\n\
         source pts = file(\"patients.csv\") as Patient\n\
         pipeline view = pts.ok\n\
         test \"fifteen mismatches\" {{\n\
           fake_file(pts, table {{\n\
             | id | note |\n\
             | --- | --- |\n\
         {fake_rows}  }})\n\
           assert table(view) == table {{\n\
             | id | note |\n\
             | --- | --- |\n\
         {exp_rows}  }}\n\
         }}\n"
    );
    let mismatch_file = dir.join("mismatch.dana");
    fs::write(&mismatch_file, &mismatch_src).map_err(|e| e.to_string())?;

    let mut cmd = Command::new(dana_bin());
    clean_env(&mut cmd);
    let out = cmd
        .args(["test", "--policy"])
        .arg(&pol)
        .arg("--lock")
        .arg(&lock)
        .arg(&mismatch_file)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error[E0301]: mismatch.dana:"), "{stderr}");
    assert!(stderr.contains("fifteen mismatches"), "{stderr}");
    assert!(stderr.contains("headers: | id | note |"), "{stderr}");
    assert!(
        stderr.contains("expected: | 1 | \"expected_1\" |"),
        "{stderr}"
    );
    assert!(
        stderr.contains("actual:   | 1 | \"actual_1\" |"),
        "{stderr}"
    );
    assert!(stderr.contains("row 10:"), "{stderr}");
    assert!(
        !stderr.contains("row 11:"),
        "must bound to first 10 differing rows:\n{stderr}"
    );
    assert!(
        stderr.contains("... (5 more differing row(s) omitted)"),
        "{stderr}"
    );
    assert!(stderr.contains("^^^"), "{stderr}");

    let bool_src =
        "fn double(x: Int) -> Int { x + x }\ntest \"bool fail\" {\n  assert double(2) == 5\n}\n";
    let bool_file = dir.join("bool_fail.dana");
    fs::write(&bool_file, bool_src).map_err(|e| e.to_string())?;
    let mut cmd2 = Command::new(dana_bin());
    clean_env(&mut cmd2);
    let out2 = cmd2
        .args(["test"])
        .arg(&bool_file)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out2.status.success());
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(stderr2.contains("bool_fail.dana:3:"), "{stderr2}");
    assert!(
        stderr2.contains("boolean assertion evaluated to false"),
        "{stderr2}"
    );
    assert!(stderr2.contains("^^^"), "{stderr2}");

    let rt_src = "schema Patient {\n  id: Int [pii]\n  note: Text [health]\n  key(.id)\n}\n\
                  source pts = file(\"patients.csv\") as Patient\n\
                  pipeline p = pts.ok |> derive(bad: 10 / (.id - 1))\n\
                  test \"div zero\" {\n\
                    fake_file(pts, table { | id | note | | --- | --- | | 1 | \"a\" | })\n\
                    assert table(p) == table { | id | note | bad | | --- | --- | --- | | 1 | \"a\" | 0 | }\n\
                  }\n";
    let rt_file = dir.join("rt_fail.dana");
    fs::write(&rt_file, rt_src).map_err(|e| e.to_string())?;
    let mut cmd3 = Command::new(dana_bin());
    clean_env(&mut cmd3);
    let out3 = cmd3
        .args(["test", "--policy"])
        .arg(&pol)
        .arg("--lock")
        .arg(&lock)
        .arg(&rt_file)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out3.status.success());
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(stderr3.contains("pipeline stage"), "{stderr3}");
    assert!(stderr3.contains("arithmetic"), "{stderr3}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn mcp_seven_tools_end_to_end_discovery_quarantine_compiles_and_zero_live_reads()
-> Result<(), String> {
    let dir = temp_dir("mcp_discovery")?;
    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("lib")).map_err(|e| e.to_string())?;

    let lock_path = dir.join("schema.lock");
    fs::write(
        &lock_path,
        "database Store postgres\n\
         table \"hidden_audit\" {\n  row [secret_audit]\n  order [secret_audit]\n  id: bigint [secret_audit]\n  key(.id)\n}\n\
         table \"staging_dst\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  email: text [pii, untrusted]\n  key(.id)\n}\n\
         table \"write_insufficient\" {\n  row [pii, secret_audit]\n  order []\n  id: bigint [pii]\n  key(.id)\n}\n\
         file \"events.csv\" {\n  row []\n  order []\n  ev_id: bigint []\n  id: bigint [pii]\n  key(.ev_id)\n}\n\
         file \"people.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii, person_id]\n  email: text [pii, untrusted]\n  raw_age: text [pii, untrusted]\n  day: date [health]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;

    let pol_path = dir.join("dana.policy");
    fs::write(
        &pol_path,
        "min_group_size 6\n\
         forbid manual_declassify\n\
         allow secret \"hmac_key\"\n\
         allow read file \"people.csv\" [pii, health]\n\
         allow read file \"events.csv\" [pii]\n\
         allow write db Store \"staging_dst\" [pii]\n\
         allow write db Store \"write_insufficient\" [pii]\n\
         allow write file \"out.csv\" [pii, health]\n\
         allow export file \"out.csv\" [pii, health]\n\
         allow write file \"people_quarantine.csv\" [pii, health]\n\
         allow export file \"people_quarantine.csv\" [pii, health]\n",
    )
    .map_err(|e| e.to_string())?;

    fs::write(
        ws.join("lib/schemas.dana"),
        "param min_age: Int = 18\n\
         schema Person {\n\
           id: Int [pii]\n\
           email: Text [pii, untrusted] where .email.contains(\"@\")\n\
           raw_age: Text [pii, untrusted]\n\
           day: Date [health]\n\
           key(.id)\n\
         }\n\
         schema Event {\n\
           ev_id: Int\n\
           id: Int [pii]\n\
           key(.ev_id)\n\
         }\n",
    )
    .map_err(|e| e.to_string())?;

    let job_src = "\
import \"lib/schemas.dana\"
source people = file(\"people.csv\") as Person
source events = file(\"events.csv\") as Event
pipeline enriched = people.ok
  |> derive(age: try_parse_int(.raw_age), month: coarsen(.day))
  |> where((.age ?? 0) >= min_age)
  |> join_many(events.ok, on: .id)
  |> pseudonymize(.id, key: secret(\"hmac_key\"), version: 1)
pipeline enriched_sel = enriched |> select(.ev_id, .age)
sink out = file(\"out.csv\", private: true, sanitize_formulas: true, allows: [pii, health]) from enriched
test \"failing synthetic diff\" {
  fake_file(people, table {
    | id | email | raw_age | day |
    | --- | --- | --- | --- |
    | 1 | \"a@example.test\" | \"25\" | Date(\"2026-01-15\") |
  })
  fake_file(events, table {
    | ev_id | id |
    | --- | --- |
    | 10 | 1 |
  })
  fake_secret(\"hmac_key\", \"0123456789abcdef0123456789abcdef\")
  assert table(enriched_sel) == table {
    | ev_id | age |
    | --- | --- |
    | 10 | 99 |
  }
}
";
    fs::write(ws.join("job.dana"), job_src).map_err(|e| e.to_string())?;

    let mut cli_exp = Command::new(dana_bin());
    clean_env(&mut cli_exp);
    let cli_exp_out = cli_exp
        .args(["explain", "--json", "--policy"])
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg(ws.join("job.dana"))
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        cli_exp_out.status.success(),
        "explain --json stderr: {}",
        String::from_utf8_lossy(&cli_exp_out.stderr)
    );
    let cli_exp_json = json::parse(String::from_utf8_lossy(&cli_exp_out.stdout).trim())?;
    assert!(cli_exp_json.obj_get("digest").is_some());
    assert!(cli_exp_json.obj_get("sinks").is_some());

    let mut child = Command::new(dana_bin());
    clean_env(&mut child);
    let mut proc = child
        .args([
            "mcp",
            "--workspace",
            &ws.to_string_lossy(),
            "--policy",
            &pol_path.to_string_lossy(),
            "--lock",
            &lock_path.to_string_lossy(),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;

    {
        let stdin = proc.stdin.as_mut().ok_or("missing stdin")?;
        for req in [
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"lock_catalog","arguments":{}}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"lock_catalog","arguments":{"kind":"db","database":"Store"}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"explain","arguments":{"file":"job.dana","params":{"min_age":"21"}}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"column_lineage","arguments":{"file":"job.dana","sink":"out","params":{"min_age":"21"}}}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"quarantine_stub","arguments":{"file":"job.dana","source":"people"}}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"test","arguments":{"file":"job.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"dry_run","arguments":{"file":"job.dana"}}}"#,
        ] {
            writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        }
    }

    let output = proc.wait_with_output().map_err(|e| e.to_string())?;
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replies: Vec<Json> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(replies.len(), 7);

    let (cat_txt, cat_err) = extract_tool_text(&replies[0])?;
    assert!(!cat_err, "{cat_txt}");
    assert!(!cat_txt.contains("hidden_audit"), "{cat_txt}");
    assert!(!cat_txt.contains("write_insufficient"), "{cat_txt}");
    assert!(!cat_txt.contains("secret_audit"), "{cat_txt}");
    assert!(cat_txt.contains("\"staging_dst\""), "{cat_txt}");
    assert!(cat_txt.contains("\"people.csv\""), "{cat_txt}");
    assert!(cat_txt.contains("\"hmac_key\""), "{cat_txt}");
    assert!(cat_txt.contains("\"min_group_size\":6"), "{cat_txt}");
    assert!(
        cat_txt.contains("\"forbid_manual_declassify\":true"),
        "{cat_txt}"
    );

    let (db_cat_txt, db_cat_err) = extract_tool_text(&replies[1])?;
    assert!(!db_cat_err, "{db_cat_txt}");
    let db_cat = json::parse(db_cat_txt)?;
    let Some(Json::Array(db_entries)) = db_cat.obj_get("entries") else {
        return Err("missing db entries".into());
    };
    assert_eq!(db_entries.len(), 1);
    assert_eq!(
        db_entries[0].obj_get("name"),
        Some(&Json::String("staging_dst".into()))
    );
    assert_eq!(
        db_entries[0].obj_get("access"),
        Some(&Json::Array(vec![Json::String("write".into())]))
    );

    let (exp_txt, exp_err) = extract_tool_text(&replies[2])?;
    assert!(!exp_err, "{exp_txt}");
    let exp_json = json::parse(exp_txt)?;
    assert_ne!(exp_json.obj_get("digest"), cli_exp_json.obj_get("digest"));

    let (lin_txt, lin_err) = extract_tool_text(&replies[3])?;
    assert!(!lin_err, "{lin_txt}");
    assert!(lin_txt.contains("\"try_parse_int\""), "{lin_txt}");
    assert!(lin_txt.contains("\"coarsen\""), "{lin_txt}");
    assert!(lin_txt.contains("\"pseudonymize\""), "{lin_txt}");
    assert!(lin_txt.contains("\"joined_fan_out\""), "{lin_txt}");
    assert!(lin_txt.contains("\"raw_age\""), "{lin_txt}");

    let (stub_txt, stub_err) = extract_tool_text(&replies[4])?;
    assert!(!stub_err, "{stub_txt}");
    let stub_json = json::parse(stub_txt)?;
    let Some(Json::Array(stub_sources)) = stub_json.obj_get("sources") else {
        return Err("missing stub sources".into());
    };
    assert_eq!(stub_sources.len(), 1);
    let Some(Json::String(handler)) = stub_sources[0].obj_get("quarantine_handler_dana") else {
        return Err("missing handler".into());
    };
    let Some(Json::String(fixture)) = stub_sources[0].obj_get("fixture_dana") else {
        return Err("missing fixture".into());
    };
    let Some(Json::String(bad_assert)) = stub_sources[0].obj_get("expected_bad_assert_dana") else {
        return Err("missing bad_assert".into());
    };
    assert!(handler.contains("private: true"), "{handler}");
    assert!(handler.contains("sanitize_formulas: true"), "{handler}");

    let stub_compile_src = format!(
        "import \"lib/schemas.dana\"\n\
         source people = file(\"people.csv\") as Person\n\
         {handler}\n\
         test \"generated quarantine works\" {{\n\
           {fixture}\n\
           {bad_assert}\n\
         }}\n"
    );
    let stub_file = ws.join("stub_check.dana");
    fs::write(&stub_file, stub_compile_src).map_err(|e| e.to_string())?;
    let mut tst_cmd = Command::new(dana_bin());
    clean_env(&mut tst_cmd);
    let tst_out = tst_cmd
        .args(["test", "--policy"])
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg(&stub_file)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        tst_out.status.success(),
        "generated quarantine_stub failed dana test: {}",
        String::from_utf8_lossy(&tst_out.stderr)
    );

    let (test_txt, test_is_err) = extract_tool_text(&replies[5])?;
    assert!(test_is_err, "expected synthetic test mismatch diff");
    assert!(test_txt.contains("expected: | 10 | 99 |"), "{test_txt}");
    assert!(test_txt.contains("actual:   | 10 | 25 |"), "{test_txt}");

    assert!(
        replies[6].obj_get("error").is_some(),
        "dry_run must be rejected"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn dry_run_allow_preview_vs_strict_and_flag_restrictions() -> Result<(), String> {
    let dir = temp_dir("allow_preview")?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    let sq_path = dir.join("store.sqlite");
    let conn = SqliteConn::open_nofollow(
        sq_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )
    .map_err(|e| e.to_string())?;
    conn.execute_batch(
        "CREATE TABLE incoming (id INTEGER PRIMARY KEY NOT NULL, email TEXT NOT NULL, sec TEXT NOT NULL);\
         CREATE TABLE target (id INTEGER PRIMARY KEY NOT NULL, email TEXT NOT NULL, sec TEXT NOT NULL);\
         INSERT INTO incoming VALUES (1, 'same@example.org', 's1'), (2, 'new_mail@example.org', 's2'), (3, 'added@example.org', 's3');\
         INSERT INTO target VALUES (1, 'same@example.org', 's1'), (2, 'old_mail@example.org', 's2');",
    )
    .map_err(|e| e.to_string())?;

    let dana_src = "\
schema Row {
  id: Int [pii]
  email: Text [pii, untrusted]
  sec: Text [secret, untrusted]
  key(.id)
}
source inc = db(Store, \"incoming\") as Row
sink up = db_upsert(Store, \"target\", key: .id, allows: [pii, secret]) from inc
sink f = file(\"never_written.csv\", private: true, sanitize_formulas: true, allows: [pii, secret]) from inc
";
    let src_path = dir.join("job.dana");
    fs::write(&src_path, dana_src).map_err(|e| e.to_string())?;

    let lock_txt = "\
database Store sqlite\n\
table \"incoming\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  email: text [pii, untrusted]\n  sec: text [secret, untrusted]\n  key(.id)\n}\n\
table \"target\" {\n  row [pii, secret]\n  order [pii, secret]\n  id: bigint [pii]\n  email: text [pii, untrusted]\n  sec: text [secret, untrusted]\n  key(.id)\n}\n";
    let pol_txt = "\
allow read db Store \"incoming\" [pii, secret]\n\
allow read db Store \"target\" [pii, secret]\n\
allow write db Store \"target\" [pii, secret]\n\
allow export db Store \"target\" [pii, secret]\n\
allow write file \"never_written.csv\" [pii, secret]\n\
allow export file \"never_written.csv\" [pii, secret]\n";

    let no_sec_src = "\
schema Row {
  id: Int [pii]
  code: Text [pii]
  email: Text [pii, untrusted]
  key(.id)
}
source inc = db(Store, \"incoming2\") as Row
sink up = db_upsert(Store, \"target2\", key: .id, allows: [pii]) from inc
sink f = file(\"never_written.csv\", private: true, sanitize_formulas: true, allows: [pii]) from inc
";
    conn.execute_batch(
        "CREATE TABLE incoming2 (id INTEGER PRIMARY KEY NOT NULL, code TEXT NOT NULL, email TEXT NOT NULL);\
         CREATE TABLE target2 (id INTEGER PRIMARY KEY NOT NULL, code TEXT NOT NULL, email TEXT NOT NULL);\
         INSERT INTO incoming2 VALUES (1, 'c1', 'same@example.org'), (2, 'c2_new', 'new_mail@example.org'), (3, 'c3', 'added@example.org');\
         INSERT INTO target2 VALUES (1, 'c1', 'same@example.org'), (2, 'c2_old', 'old_mail@example.org');",
    )
    .map_err(|e| e.to_string())?;

    let lock2_txt = "\
database Store sqlite\n\
table \"incoming2\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  code: text [pii, trusted]\n  email: text [pii, untrusted]\n  key(.id)\n}\n\
table \"target2\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  code: text [pii, trusted]\n  email: text [pii, untrusted]\n  key(.id)\n}\n";
    let pol2_txt = "\
allow read db Store \"incoming2\" [pii]\n\
allow read db Store \"target2\" [pii]\n\
allow write db Store \"target2\" [pii]\n\
allow export db Store \"target2\" [pii]\n\
allow write file \"never_written.csv\" [pii]\n\
allow export file \"never_written.csv\" [pii]\n";

    let src2_path = dir.join("job2.dana");
    let lock2_path = dir.join("l2.lock");
    let pol2_path = dir.join("p2.policy");
    fs::write(&src2_path, no_sec_src).map_err(|e| e.to_string())?;
    fs::write(&lock2_path, lock2_txt).map_err(|e| e.to_string())?;
    fs::write(&pol2_path, pol2_txt).map_err(|e| e.to_string())?;

    let mut strict_cmd = Command::new(dana_bin());
    clean_env(&mut strict_cmd);
    let strict_out = strict_cmd
        .args(["dry-run", "--policy"])
        .arg(&pol2_path)
        .arg("--lock")
        .arg(&lock2_path)
        .arg("--root")
        .arg(&root)
        .arg("--db")
        .arg(format!("Store={}", sq_path.display()))
        .arg(&src2_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(strict_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&strict_out.stdout),
        PROTECTED_DRY_RUN_ACK
    );

    let mut preview_cmd = Command::new(dana_bin());
    clean_env(&mut preview_cmd);
    let preview_out = preview_cmd
        .args(["dry-run", "--allow-preview", "--policy"])
        .arg(&pol2_path)
        .arg("--lock")
        .arg(&lock2_path)
        .arg("--root")
        .arg(&root)
        .arg("--db")
        .arg(format!("Store={}", sq_path.display()))
        .arg(&src2_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        preview_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&preview_out.stderr)
    );
    let preview_txt = String::from_utf8_lossy(&preview_out.stdout);
    assert!(
        preview_txt.contains("diff: inserts=1 updates=1 unchanged=1"),
        "{preview_txt}"
    );
    let h_add = dana_core::oracle::observer::untrusted_handle(b"added@example.org");
    let h_old = dana_core::oracle::observer::untrusted_handle(b"old_mail@example.org");
    let h_new = dana_core::oracle::observer::untrusted_handle(b"new_mail@example.org");
    assert!(
        preview_txt.contains(&format!("+ insert: | 3 | \"c3\" | {h_add} |")),
        "{preview_txt}"
    );
    assert!(
        preview_txt.contains(&format!(
            "~ update: | 2 | \"c2_old\" -> \"c2_new\" | {h_old} -> {h_new} |"
        )),
        "{preview_txt}"
    );
    assert!(!preview_txt.contains("added@example.org"), "{preview_txt}");
    assert!(
        !preview_txt.contains("old_mail@example.org"),
        "{preview_txt}"
    );
    assert!(
        !preview_txt.contains("new_mail@example.org"),
        "{preview_txt}"
    );
    assert!(!root.join("never_written.csv").exists());

    let mut cnt = conn
        .prepare("SELECT COUNT(*) FROM target2")
        .map_err(|e| e.to_string())?;
    assert_eq!(cnt.step().map_err(|e| e.to_string())?, StepResult::Row);
    assert_eq!(
        cnt.column_int64(0),
        2,
        "dry-run --allow-preview must perform zero DB writes"
    );

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Store".into(), sq_path.to_string_lossy().into_owned());
    let sec_cfg = RunConfig {
        file: src_path,
        policy: parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?,
        lock: Some(parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?),
        root: Some(root.clone()),
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    assert_eq!(dry_run_with_config(&sec_cfg)?, PROTECTED_DRY_RUN_ACK);
    let sec_preview = dry_run_with_preview(&sec_cfg, PreviewMode::AllowPreview)?;
    assert!(sec_preview.contains("[REDACTED:secret]"), "{sec_preview}");
    assert!(!sec_preview.contains("\"s1\""), "{sec_preview}");
    assert!(sec_preview.contains("diff: [WITHHELD]"), "{sec_preview}");

    for forbidden_cmd in [
        "check",
        "explain",
        "test",
        "run",
        "schema-sync",
        "infer-schema",
        "mcp",
    ] {
        let mut c = Command::new(dana_bin());
        clean_env(&mut c);
        let res = c
            .args([forbidden_cmd, "--allow-preview"])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            !res.status.success(),
            "dana {forbidden_cmd} must reject --allow-preview"
        );
        assert!(
            String::from_utf8_lossy(&res.stderr).contains("--allow-preview"),
            "stderr={}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn run_allow_export_returns_redacted_structured_operator_errors_vs_unapproved_fail_closed()
-> Result<(), String> {
    let dir = temp_dir("operator_errors")?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    let pg_src = "\
schema S { id: Int [pii] key(.id) }
source s = db(Store, \"t\") as S
sink out = stdout from s
";
    let pg_file = dir.join("pg.dana");
    fs::write(&pg_file, pg_src).map_err(|e| e.to_string())?;
    let pg_lock = parse_lock(
        b"database Store postgres\ntable \"t\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let pg_pol = parse_policy(b"allow read db Store \"t\" [pii]\n").map_err(|e| e.to_string())?;

    let mut dbs = BTreeMap::new();
    dbs.insert(
        "Store".into(),
        "postgres://admin:SuperSecretPgPass123@127.0.0.1:1/prod?sslmode=disable".into(),
    );
    let base_cfg = RunConfig {
        file: pg_file,
        policy: pg_pol,
        lock: Some(pg_lock),
        root: None,
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };

    let unapproved_err = run_with_config(&base_cfg)
        .err()
        .ok_or("expected unapproved denial")?;
    assert!(unapproved_err.contains("export denied"), "{unapproved_err}");
    assert!(!unapproved_err.contains("SuperSecretPgPass123"));

    let mut approved_cfg = base_cfg;
    approved_cfg.allow_export = true;
    let op_err = run_with_config(&approved_cfg)
        .err()
        .ok_or("expected operator connect failure")?;
    assert!(op_err.contains("stage=exec"), "{op_err}");
    assert!(
        !op_err.contains("SuperSecretPgPass123"),
        "credential leaked: {op_err}"
    );
    assert!(
        !op_err.contains("protected transcript withheld"),
        "operator error should not be swallowed: {op_err}"
    );

    let mut bad_uri_cfg = approved_cfg;
    bad_uri_cfg.db_bindings.insert(
        "Store".into(),
        "postgres://admin:SuperSecretPgPass123@127.0.0.1:5432/prod?badparam=1".into(),
    );
    let preflight_err = run_with_config(&bad_uri_cfg)
        .err()
        .ok_or("expected preflight URI failure")?;
    assert!(preflight_err.contains("stage=preflight"), "{preflight_err}");
    assert!(
        !preflight_err.contains("SuperSecretPgPass123"),
        "credential leaked: {preflight_err}"
    );

    let div_src = "\
schema S {
  id: Int [pii]
  secret_note: Text [pii]
}
source s = file(\"in.csv\") as S
pipeline p = s.ok |> derive(q: 100 / .id)
sink out = file(\"out.csv\", private: true, sanitize_formulas: true, allows: [pii]) from p
";
    let div_file = dir.join("div.dana");
    fs::write(&div_file, div_src).map_err(|e| e.to_string())?;
    fs::write(
        root.join("in.csv"),
        "id,secret_note\n0,RAW_CELL_VALUE_XYZ\n",
    )
    .map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).map_err(|e| e.to_string())?;
    }
    let div_lock = parse_lock(
        b"file \"in.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  secret_note: text [pii, trusted]\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let div_pol = parse_policy(
        b"allow read file \"in.csv\" [pii]\nallow write file \"out.csv\" [pii]\nallow export file \"out.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let div_cfg = RunConfig {
        file: div_file,
        policy: div_pol,
        lock: Some(div_lock),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
    };
    let exec_err = run_with_config(&div_cfg)
        .err()
        .ok_or("expected division by zero error")?;
    assert!(
        exec_err.contains("stage=exec") && exec_err.contains("code=arithmetic"),
        "{exec_err}"
    );
    assert!(
        !exec_err.contains("RAW_CELL_VALUE_XYZ"),
        "raw cell value leaked: {exec_err}"
    );
    assert!(Path::new(&dir).exists());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
