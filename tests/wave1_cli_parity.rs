use std::fs;
use std::path::PathBuf;
use std::process::Command;

use dana::base::{DiagCode, Diagnostic, SourceMap, Span, render_diagnostics_json};
use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w17_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn diagnostics_json_includes_primary_message_and_secondary_labels() {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("demo.dana".to_string(), "x = 1\ny = x\n".to_string());
    let d = Diagnostic::error(DiagCode::TypeError, "mismatch")
        .with_primary(Span::new(fid, 6, 11), "primary detail")
        .with_secondary(Span::new(fid, 0, 5), "defined here");
    let json = render_diagnostics_json(&[d], &sm);
    assert!(json.contains("\"primary_message\":\"primary detail\""));
    assert!(json.contains("\"secondary\":[{\"file\":\"demo.dana\""));
    assert!(json.contains("\"message\":\"defined here\""));
}

#[test]
fn cli_live_check_db_recursive_test_junit_json_format_and_vendor() -> TestResult {
    let dir = temp_dir("cli");
    let db_path = dir.join("live.db");
    let conn = SqliteConn::open(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)
        .map_err(|e| e.to_string())?;
    conn.execute_batch("CREATE TABLE items (id INTEGER NOT NULL, label TEXT NOT NULL);")
        .map_err(|e| e.to_string())?;
    drop(conn);

    let ok_script = dir.join("ok_db.dana");
    fs::write(
        &ok_script,
        "module OkDb\nschema Item\n  id: Int\n  label: Text\nend\nfn main(db: ReadDB(Live), console: Console) : Unit\n  rows = db.table(Item, from: \"items\")\n  console.print(\"#{rows.count()}\")\nend\n",
    )
    .map_err(|e| e.to_string())?;

    let bad_script = dir.join("bad_db.dana");
    fs::write(
        &bad_script,
        "module BadDb\nschema Item\n  id: Int\n  nonexistent_col: Text\nend\nfn main(db: ReadDB(Live), console: Console) : Unit\n  rows = db.table(Item, from: \"items\")\n  console.print(\"#{rows.count()}\")\nend\n",
    )
    .map_err(|e| e.to_string())?;

    let db_arg = format!("Live=sqlite://{}?mode=ro", db_path.display());
    let ok_out = Command::new(dana_bin())
        .args([
            "check",
            "--db",
            &db_arg,
            "--json",
            &ok_script.display().to_string(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        ok_out.status.success(),
        "live check --db should pass on matching schema: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    let bad_out = Command::new(dana_bin())
        .args([
            "check",
            "--db",
            &db_arg,
            "--json",
            &bad_script.display().to_string(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        !bad_out.status.success(),
        "live check --db must catch missing column in live SQLite table"
    );
    assert!(String::from_utf8_lossy(&bad_out.stdout).contains("nonexistent_col"));

    // Recursive directory discovery + test --json and --junit collecting all failures
    let sub = dir.join("nested/sub");
    fs::create_dir_all(&sub).map_err(|e| e.to_string())?;
    fs::write(
        sub.join("a_pass.dana"),
        "module APass\ntest \"passes\"\n  assert 1 + 1 == 2\nend\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        sub.join("b_fail.dana"),
        "module BFail\ntest \"fails\"\n  assert 1 == 2\nend\n",
    )
    .map_err(|e| e.to_string())?;

    let t_json = Command::new(dana_bin())
        .args(["test", "--json", &dir.join("nested").display().to_string()])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!t_json.status.success());
    let tj = String::from_utf8_lossy(&t_json.stdout);
    assert!(
        tj.contains("\"total\":2") && tj.contains("\"passed\":1") && tj.contains("\"failed\":1")
    );

    let t_junit = Command::new(dana_bin())
        .args(["test", "--junit", &dir.join("nested").display().to_string()])
        .output()
        .map_err(|e| e.to_string())?;
    let tx = String::from_utf8_lossy(&t_junit.stdout);
    assert!(tx.contains("<testsuite name=\"dana\" tests=\"2\" failures=\"1\">"));
    assert!(tx.contains("<failure message="));

    // format --stdout and --check --json
    let fmt_out = Command::new(dana_bin())
        .args([
            "format",
            "--stdout",
            &sub.join("a_pass.dana").display().to_string(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(fmt_out.status.success());
    assert!(String::from_utf8_lossy(&fmt_out.stdout).contains("module APass"));

    // infer-schema --json
    let csv = dir.join("sample.csv");
    fs::write(&csv, "id,email\n1,a@example.com\n").map_err(|e| e.to_string())?;
    let inf_out = Command::new(dana_bin())
        .args(["infer-schema", "--json", &csv.display().to_string()])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(inf_out.status.success());
    let ij = String::from_utf8_lossy(&inf_out.stdout);
    assert!(ij.contains("\"ok\":true") && ij.contains("\"tags\":[\"pii\"]"));

    // explain --json
    let exp_out = Command::new(dana_bin())
        .args([
            "explain",
            "--json",
            &sub.join("a_pass.dana").display().to_string(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(exp_out.status.success());
    assert!(String::from_utf8_lossy(&exp_out.stdout).contains("\"explain\":"));

    // vendor add / list / status --json
    let vdir = dir.join("vmod");
    let lib_src = dir.join("helper.dana");
    fs::write(
        &lib_src,
        "module Helper\nexpose add_one\nfn add_one(x: Int) : Int\n  x + 1\nend\n",
    )
    .map_err(|e| e.to_string())?;
    let v_add = Command::new(dana_bin())
        .args([
            "vendor",
            "add",
            "--dir",
            &vdir.display().to_string(),
            "--json",
            &lib_src.display().to_string(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        v_add.status.success(),
        "vendor add failed: {}",
        String::from_utf8_lossy(&v_add.stderr)
    );
    let v_list = Command::new(dana_bin())
        .args([
            "vendor",
            "list",
            "--dir",
            &vdir.display().to_string(),
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(String::from_utf8_lossy(&v_list.stdout).contains("helper.dana"));
    let v_status = Command::new(dana_bin())
        .args([
            "vendor",
            "status",
            "--dir",
            &vdir.display().to_string(),
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(v_status.status.success());
    assert!(String::from_utf8_lossy(&v_status.stdout).contains("\"verified_count\":1"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
