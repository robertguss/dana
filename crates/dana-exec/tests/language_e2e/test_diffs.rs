#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::vm::fixtures::run_tests;
use std::env;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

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

#[test]
fn dana_test_synthetic_diffs_bounded_on_protected_and_public_schemas() -> Result<(), String> {
    let dir = TempDir::new("test_diffs").map_err(|e| e.to_string())?;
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
    Ok(())
}

#[test]
fn m3_diff_cell_escapes_backslashes_and_caps_huge_cells() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "in.csv" {
  row []
  order []
  s: text [trusted]
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "in.csv" []"#)?;
    let slash_src = r#"schema Row { s: Text }
source src = file("in.csv") as Row
pipeline p = src.ok
test "backslash vs newline" {
  fake_file(src, table {
    | s |
    | --- |
    | "\n" |
  })
  assert table(p) == table {
    | s |
    | --- |
    | "\\n" |
  }
}
"#;
    let diag = run_tests(slash_src.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("newline vs backslash-n must fail")?;
    let rendered = diag.render(Some(slash_src));
    assert!(
        rendered.contains("expected: | \"\\\\n\" |"),
        "expected literal backslash-n escaped distinctly: {rendered}"
    );
    assert!(
        rendered.contains("actual:   | \"\\n\" |"),
        "actual newline escaped distinctly: {rendered}"
    );

    let big_src = r#"schema Row { s: Text }
source src = file("in.csv") as Row
pipeline p = src.ok
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
test "huge cell capped" {
  fake_file(src, table {
    | s |
    | --- |
    | "x" |
  })
  assert table(p) == table {
    | s |
    | --- |
    | "small" |
  }
}
"#;
    let big_diag = run_tests(big_src.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("huge replace mismatch must fail")?;
    let detail = big_diag.detail.as_deref().map_or("", String::as_str);
    assert!(
        detail.contains("...\""),
        "huge cell must truncate with ellipsis: {detail}"
    );
    assert!(
        detail.len() <= 32 * 1024,
        "diff output exceeded 32 KiB: {} bytes",
        detail.len()
    );
    Ok(())
}
