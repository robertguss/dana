#![forbid(unsafe_code)]

use dana_core::frontend::json::{self, Json};
use dana_core::frontend::{check_source, check_source_with_export};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{Code, check};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::explain::{explain_source, explain_source_json};
use dana_exec::runtime::{RunConfig, run_with_config};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ_R1: AtomicUsize = AtomicUsize::new(1);

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn temp_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = SEQ_R1.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("dana-r1-{tag}-{}-{seq}", std::process::id()));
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

fn must_err<T, E>(res: Result<T, E>, msg: &str) -> Result<E, String> {
    match res {
        Ok(_) => Err(msg.to_owned()),
        Err(e) => Ok(e),
    }
}

fn extract_digest(msg: &str) -> Result<String, String> {
    msg.split_whitespace()
        .find(|tok| tok.len() == 64 && tok.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(str::to_owned)
        .ok_or_else(|| format!("no 64-hex digest found in: {msg}"))
}

#[test]
fn c1_cross_pipeline_and_dead_plan_release_never_unlocks_unrelated_sinks_or_stdout()
-> Result<(), String> {
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"a\" {\n  row []\n  order []\n  id: bigint []\n  val: bigint [pii]\n  key(.id)\n}\n\
          table \"b\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n\
          file \"pub_dst.csv\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;

    let src_two_files = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink out_a = file(\"out_a.csv\", allows: []) from pa
sink out_b = file(\"out_b.csv\", allows: []) from pb
";
    let base_pol = parse_policy(
        b"allow read db Store \"a\" [pii]\n\
          allow read db Store \"b\" []\n\
          allow write file \"out_a.csv\" [pii]\n\
          allow export file \"out_a.csv\" [pii]\n\
          allow write file \"out_b.csv\" [pii]\n\
          allow export file \"out_b.csv\" [pii]\n\
          allow write file \"pub_dst.csv\" [pii]\n\
          allow export file \"pub_dst.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let dig = extract_digest(
        &must_err(
            check_source(src_two_files.as_bytes(), &base_pol, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let approved_pol = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow write file \"out_a.csv\" [pii]\n\
             allow export file \"out_a.csv\" [pii]\n\
             allow write file \"out_b.csv\" [pii]\n\
             allow export file \"out_b.csv\" [pii]\n\
             allow write file \"pub_dst.csv\" [pii]\n\
             allow export file \"pub_dst.csv\" [pii]\n\
             allow release \"{dig}\" \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let err_pub_b = must_err(
        check_source(src_two_files.as_bytes(), &approved_pol, Some(&lock)),
        "Pipeline A approval must not unlock unrelated Pipeline B public file",
    )?;
    assert_eq!(err_pub_b.code, "E0201", "{}", err_pub_b.message);
    assert!(err_pub_b.message.contains("out_b"), "{}", err_pub_b.message);

    let src_locked_dst = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink out_a = file(\"out_a.csv\", allows: []) from pa
sink out_b = file(\"pub_dst.csv\", private: true, allows: [pii]) from pb
";
    let dig_lock = extract_digest(
        &must_err(
            check_source(src_locked_dst.as_bytes(), &base_pol, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let pol_lock = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow write file \"out_a.csv\" [pii]\n\
             allow export file \"out_a.csv\" [pii]\n\
             allow write file \"pub_dst.csv\" [pii]\n\
             allow export file \"pub_dst.csv\" [pii]\n\
             allow release \"{dig_lock}\" \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let err_lock_b = must_err(
        check_source(src_locked_dst.as_bytes(), &pol_lock, Some(&lock)),
        "unrelated Pipeline A approval must not clear destination floor on Pipeline B",
    )?;
    assert_eq!(err_lock_b.code, "E0203", "{}", err_lock_b.message);
    assert!(
        err_lock_b.message.contains("pub_dst.csv"),
        "{}",
        err_lock_b.message
    );

    let src_stdout = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink std_a = stdout from pa
sink std_b = stdout from pb
";
    let pol_std_base = parse_policy(
        b"allow read db Store \"a\" [pii]\n\
          allow read db Store \"b\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let std_dig = extract_digest(
        &must_err(
            check_source(src_stdout.as_bytes(), &pol_std_base, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let pol_std = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow release \"{std_dig}\" \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let exp_json = explain_source_json(src_stdout.as_bytes(), &pol_std, Some(&lock))?;
    let parsed_exp = json::parse(&exp_json)?;
    assert_eq!(
        parsed_exp
            .obj_get("residual_outcome")
            .and_then(|o| o.obj_get("stdout_visibility")),
        Some(&Json::String("partial".into())),
        "{exp_json}"
    );
    let Some(Json::Array(sinks)) = parsed_exp.obj_get("sinks") else {
        return Err("missing sinks".into());
    };
    assert_eq!(
        sinks[0].obj_get("stdout_visibility"),
        Some(&Json::String("visible".into()))
    );
    assert_eq!(
        sinks[1].obj_get("stdout_visibility"),
        Some(&Json::String("withheld".into()))
    );

    let dir = temp_dir("c1_stdout")?;
    let db_path = dir.join("store.sqlite");
    {
        let c = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )
        .map_err(|e| e.to_string())?;
        c.execute_batch(
            "CREATE TABLE a (id INTEGER PRIMARY KEY NOT NULL, val INTEGER NOT NULL);\
             CREATE TABLE b (id INTEGER PRIMARY KEY NOT NULL);\
             INSERT INTO a VALUES (1, 101);\
             INSERT INTO b VALUES (202);",
        )
        .map_err(|e| e.to_string())?;
    }
    let mut dbs = BTreeMap::new();
    dbs.insert("Store".to_owned(), db_path.to_string_lossy().into_owned());
    let std_file = dir.join("std.dana");
    fs::write(&std_file, src_stdout).map_err(|e| e.to_string())?;
    let cfg = RunConfig {
        file: std_file,
        policy: pol_std,
        lock: Some(lock.clone()),
        root: Some(dir.clone()),
        db_bindings: dbs.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
    };
    let out = run_with_config(&cfg)?;
    assert!(out.contains("101"), "released sink A missing: {out}");
    assert!(!out.contains("202"), "unrelated sink B leaked: {out}");

    let src_dead_stdout = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline dead = sa |> declassify(.val, reason: \"release_dead\")
pipeline pb = sb
sink std_b = stdout from pb
test \"touches dead\" {
  fake_db(sa, table {
    | id | val |
    | --- | --- |
    | 1 | 101 |
  })
  assert table(dead) == table {
    | id | val |
    | --- | --- |
    | 1 | 101 |
  }
}
";
    let dead_dig = extract_digest(
        &must_err(
            check_source(src_dead_stdout.as_bytes(), &pol_std_base, Some(&lock)),
            "unapproved dead declassify must report digest",
        )?
        .message,
    )?;
    let pol_dead = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow release \"{dead_dig}\" \"release_dead\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let exp_dead = explain_source(src_dead_stdout.as_bytes(), &pol_dead, Some(&lock))?;
    assert!(exp_dead.contains("withheld"), "{exp_dead}");
    let dead_file = dir.join("dead.dana");
    fs::write(&dead_file, src_dead_stdout).map_err(|e| e.to_string())?;
    let dead_cfg = RunConfig {
        file: dead_file,
        policy: pol_dead,
        lock: Some(lock),
        root: Some(dir.clone()),
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
    };
    let out_dead = run_with_config(&dead_cfg)?;
    assert_eq!(out_dead, "ok\n");
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn h1_regulated_stdout_requires_export_enabled_and_preserves_fail_closed_check_source()
-> Result<(), String> {
    let lock = parse_lock(
        b"file \"a.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n\
          file \"pub.csv\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let policy = parse_policy(
        b"allow read file \"a.csv\" [pii]\n\
          allow read file \"pub.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;

    let reg_src = "\
schema A {
  id: Int [pii]
  key(.id)
}
source sa = file(\"a.csv\") as A
sink out = stdout from sa.ok
";
    let err = must_err(
        check_source_with_export(reg_src.as_bytes(), &policy, Some(&lock), false),
        "regulated stdout with allow_export=false must fail",
    )?;
    assert_eq!(err.code, "E0203");
    assert!(err.message.contains("export denied"), "{}", err.message);

    let unit = check_source(reg_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(reg_src)))?;
    assert!(!unit.context.export_enabled);
    assert_eq!(
        check::check(&unit.program, Some(&unit.context)),
        Err(Code::Denied)
    );

    let pub_src = "\
schema P {
  id: Int
  key(.id)
}
source sp = file(\"pub.csv\") as P
sink out = stdout from sp.ok
";
    check_source_with_export(pub_src.as_bytes(), &policy, Some(&lock), false)
        .map_err(|d| d.render(Some(pub_src)))?;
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
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"quarantine_stub","arguments":{"file":"f_wrong.dana","source":"f"}}}"#,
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
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn h2_try_parse_nullable_preserves_untrusted_while_non_null_discharges() -> Result<(), String> {
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"raw\" {\n  row []\n  order []\n  id: bigint []\n  raw_req: text [untrusted]\n  raw_opt: text? [untrusted]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let policy = parse_policy(
        b"allow read db Store \"raw\" []\n\
          allow write file \"out.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;

    let req_ok_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_req)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", allows: []) from p
";
    check_source(req_ok_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(req_ok_src)))?;

    let opt_unsanitized_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_opt)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", allows: []) from p
";
    let err = must_err(
        check_source(opt_unsanitized_src.as_bytes(), &policy, Some(&lock)),
        "nullable Text? try_parse_int must not discharge Untrusted",
    )?;
    assert_eq!(err.code, "E0202", "{}", err.message);

    let opt_sanitized_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_opt)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", sanitize_formulas: true, allows: []) from p
";
    check_source(opt_sanitized_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(opt_sanitized_src)))?;
    Ok(())
}

#[test]
fn operator_error_scrubs_loaded_literal_secrets_from_secret_file_and_env() -> Result<(), String> {
    let dir = temp_dir("op_secret_scrub")?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    let file_secret = "SuperSecretFileVal99XYZ";
    let env_secret = "EnvSecretLiteral8899ABC";
    let secret_path = dir.join("hmac.key");
    fs::write(&secret_path, file_secret).map_err(|e| e.to_string())?;
    fs::set_permissions(&secret_path, fs::Permissions::from_mode(0o600))
        .map_err(|e| e.to_string())?;

    let missing_file = format!("missing_{file_secret}_{env_secret}.csv");
    let dana_src = format!(
        "schema S {{\n  id: Int [pii]\n  key(.id)\n}}\n\
         source s = file(\"{missing_file}\") as S\n\
         sink out = stdout from s.ok\n"
    );
    let lock_txt = format!(
        "file \"{missing_file}\" {{\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}}\n"
    );
    let pol_txt = format!("allow read file \"{missing_file}\" [pii]\n");

    let src_path = dir.join("job.dana");
    let lock_path = dir.join("schema.lock");
    let pol_path = dir.join("dana.policy");
    fs::write(&src_path, &dana_src).map_err(|e| e.to_string())?;
    fs::write(&lock_path, &lock_txt).map_err(|e| e.to_string())?;
    fs::write(&pol_path, &pol_txt).map_err(|e| e.to_string())?;

    let mut cmd = Command::new(dana_bin());
    clean_env(&mut cmd);
    cmd.env("DANA_SECRET_EXTRA", env_secret);
    let out = cmd
        .args(["run", "--allow-export", "--policy"])
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg("--root")
        .arg(&root)
        .arg("--secret-file")
        .arg(format!("hmac_key={}", secret_path.display()))
        .arg(&src_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains(file_secret),
        "secret-file literal leaked in operator error: {stderr}"
    );
    assert!(
        !stderr.contains(env_secret),
        "DANA_SECRET_* literal leaked in operator error: {stderr}"
    );
    assert!(
        stderr.contains("[REDACTED:secret]"),
        "expected [REDACTED:secret] in operator error: {stderr}"
    );

    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let policy = parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?;
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(lock),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files,
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
    };
    let err_msg = must_err(run_with_config(&cfg), "missing source file must fail")?;
    assert!(!err_msg.contains(file_secret), "{err_msg}");
    assert!(err_msg.contains("[REDACTED:secret]"), "{err_msg}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
