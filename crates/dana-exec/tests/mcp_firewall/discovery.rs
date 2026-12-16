#![forbid(unsafe_code)]

use crate::{extract_tool_text, temp_dir};
use dana_core::frontend::check_source;
use dana_core::frontend::json::{self, Json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use std::env;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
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

fn must_err<T, E>(res: Result<T, E>, msg: &str) -> Result<E, String> {
    match res {
        Ok(_) => Err(msg.to_owned()),
        Err(e) => Ok(e),
    }
}

#[test]
fn mcp_six_tools_end_to_end_discovery_and_zero_live_reads() -> Result<(), String> {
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

    assert!(
        replies[4].obj_get("error").is_some(),
        "quarantine_stub must be rejected"
    );

    let (test_txt, test_is_err) = extract_tool_text(&replies[5])?;
    assert!(test_is_err, "expected synthetic test mismatch diff");
    assert!(test_txt.contains("expected: | 10 | 99 |"), "{test_txt}");
    assert!(test_txt.contains("actual:   | 10 | 25 |"), "{test_txt}");

    assert!(
        replies[6].obj_get("error").is_some(),
        "dry_run must be rejected"
    );
    for absent in ["people.csv", "events.csv", "out.csv"] {
        assert!(!ws.join(absent).exists(), "unexpected file in ws: {absent}");
        assert!(
            !dir.join(absent).exists(),
            "unexpected file in dir: {absent}"
        );
    }
    Ok(())
}

#[test]
fn c2_partial_grants_reveal_zero_hidden_tags_columns_types_or_keys_in_mcp_and_check()
-> Result<(), String> {
    let dir = temp_dir("c2_oracle")?;
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;

    let lock_txt = "\
database Store sqlite
table \"dst_secret\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  secret_note: text [secret_hr]
  key(.id)
}
table \"hr_secret\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  salary: bigint [secret_hr]
  ssn: text [pii, secret_hr]
  key(.id)
}
table \"pub_src\" {
  row []
  order []
  id: bigint []
  key(.id)
}
file \"hr_file.csv\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  badge: text [secret_hr]
  key(.id)
}
";
    let pol_txt = "\
allow read db Store \"pub_src\" []
allow read db Store \"hr_secret\" [pii]
allow read file \"hr_file.csv\" [pii]
allow write db Store \"dst_secret\" [pii]
allow export db Store \"dst_secret\" [pii]
";
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let policy = parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?;

    let read_probes = [
        (
            "r_match.dana",
            "schema S {\n  id: Int [pii]\n  key(.id)\n}\nsource s = db(Store, \"hr_secret\") as S\nsink o = stdout from s\n",
        ),
        (
            "r_missing_col.dana",
            "schema S {\n  nonexistent: Int [pii]\n  key(.nonexistent)\n}\nsource s = db(Store, \"hr_secret\") as S\nsink o = stdout from s\n",
        ),
        (
            "r_wrong_type.dana",
            "schema S {\n  id: Text [pii]\n  key(.id)\n}\nsource s = db(Store, \"hr_secret\") as S\nsink o = stdout from s\n",
        ),
        (
            "r_wrong_key.dana",
            "schema S {\n  salary: Int [pii]\n  key(.salary)\n}\nsource s = db(Store, \"hr_secret\") as S\nsink o = stdout from s\n",
        ),
    ];
    let mut read_msgs = Vec::new();
    for (name, src) in read_probes {
        fs::write(ws.join(name), src).map_err(|e| e.to_string())?;
        let diag = must_err(
            check_source(src.as_bytes(), &policy, Some(&lock)),
            "partial read grant must reject",
        )?;
        assert_eq!(diag.code, "E0203");
        for forbidden in [
            "secret_hr",
            "salary",
            "ssn",
            "nonexistent",
            "key",
            "type",
            "undeclared",
        ] {
            assert!(
                !diag.message.to_ascii_lowercase().contains(forbidden),
                "leaked '{forbidden}' in: {}",
                diag.message
            );
        }
        read_msgs.push(diag.message);
    }
    assert!(
        read_msgs.windows(2).all(|w| w[0] == w[1]),
        "read probes differed: {read_msgs:?}"
    );

    let file_probes = [
        (
            "f_match.dana",
            "schema F {\n  id: Int [pii]\n  key(.id)\n}\nsource f = file(\"hr_file.csv\") as F\nsink o = stdout from f.ok\n",
        ),
        (
            "f_wrong.dana",
            "schema F {\n  nope: Text [pii]\n  key(.nope)\n}\nsource f = file(\"hr_file.csv\") as F\nsink o = stdout from f.ok\n",
        ),
    ];
    let mut file_msgs = Vec::new();
    for (name, src) in file_probes {
        fs::write(ws.join(name), src).map_err(|e| e.to_string())?;
        let diag = must_err(
            check_source(src.as_bytes(), &policy, Some(&lock)),
            "partial file read grant must reject",
        )?;
        assert_eq!(diag.code, "E0203");
        for forbidden in ["secret_hr", "badge", "nope", "key", "type", "undeclared"] {
            assert!(
                !diag.message.to_ascii_lowercase().contains(forbidden),
                "leaked '{forbidden}' in: {}",
                diag.message
            );
        }
        file_msgs.push(diag.message);
    }
    assert_eq!(file_msgs[0], file_msgs[1]);

    let write_probes = [
        (
            "w_missing_col.dana",
            "schema P {\n  id: Int\n  key(.id)\n}\nsource s = db(Store, \"pub_src\") as P\nsink up = db_upsert(Store, \"dst_secret\", key: .id, allows: []) from s\n",
        ),
        (
            "w_wrong_key.dana",
            "schema P {\n  id: Int\n  key(.id)\n}\nsource s = db(Store, \"pub_src\") as P\npipeline p = s |> derive(other: .id) |> dedupe_by(.other)\nsink up = db_upsert(Store, \"dst_secret\", key: .other, allows: []) from p\n",
        ),
        (
            "w_wrong_type.dana",
            "schema P {\n  id: Int\n  key(.id)\n}\nsource s = db(Store, \"pub_src\") as P\npipeline p = s |> derive(secret_note: 1)\nsink up = db_upsert(Store, \"dst_secret\", key: .id, allows: []) from p\n",
        ),
    ];
    let mut write_msgs = Vec::new();
    for (name, src) in write_probes {
        fs::write(ws.join(name), src).map_err(|e| e.to_string())?;
        let diag = must_err(
            check_source(src.as_bytes(), &policy, Some(&lock)),
            "partial write grant must reject",
        )?;
        assert_eq!(diag.code, "E0203");
        for forbidden in [
            "secret_hr",
            "secret_note",
            "key",
            "type",
            "missing required",
            "column",
        ] {
            assert!(
                !diag.message.to_ascii_lowercase().contains(forbidden),
                "leaked '{forbidden}' in: {}",
                diag.message
            );
        }
        write_msgs.push(diag.message);
    }
    assert!(
        write_msgs.windows(2).all(|w| w[0] == w[1]),
        "write probes differed: {write_msgs:?}"
    );

    let pol_path = dir.join("dana.policy");
    let lock_path = dir.join("schema.lock");
    fs::write(&pol_path, pol_txt).map_err(|e| e.to_string())?;
    fs::write(&lock_path, lock_txt).map_err(|e| e.to_string())?;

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
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"check","arguments":{"file":"r_match.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"check","arguments":{"file":"r_wrong_type.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"explain","arguments":{"file":"r_wrong_key.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"test","arguments":{"file":"f_match.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"column_lineage","arguments":{"file":"w_missing_col.dana","sink":"up"}}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"check","arguments":{"file":"f_wrong.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"check","arguments":{"file":"w_wrong_key.dana"}}}"#,
        ] {
            writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        }
    }
    let output = proc.wait_with_output().map_err(|e| e.to_string())?;
    assert!(output.status.success());
    let replies: Vec<Json> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(replies.len(), 7);

    for reply in &replies {
        let (txt, is_err) = extract_tool_text(reply)?;
        assert!(is_err, "expected MCP tool error, got ok: {txt}");
        for secret in ["secret_hr", "salary", "ssn", "badge", "secret_note"] {
            assert!(!txt.contains(secret), "MCP leaked '{secret}' in: {txt}");
        }
    }
    Ok(())
}
