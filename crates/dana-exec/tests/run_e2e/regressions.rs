#![forbid(unsafe_code)]

use crate::{TempDir, assert_err, assert_ok, run_cmd};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use std::error::Error;
use std::fs;

#[test]
fn protected_stdout_requires_allow_export_before_source_access() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("prot_stdout_gate")?;
    let pol = tmp.path.join("p.policy");
    let lock = tmp.path.join("p.lock");
    let src = tmp.path.join("p.dana");

    fs::write(&pol, "allow read file \"sec.csv\" [pii]\n")?;
    fs::write(
        &lock,
        "file \"sec.csv\" {\n  row [pii]\n  order []\n  d: bigint [pii]\n}\n",
    )?;
    fs::write(
        &src,
        "schema S { d: Int [pii] }\nsource s = file(\"sec.csv\") as S\npipeline p = s.ok |> derive(q: 100 / .d)\nsink out = stdout from p\n",
    )?;

    fs::write(tmp.path.join("sec.csv"), "d\n0\n")?;
    let no_exp_zero = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let err_zero = assert_err(
        &no_exp_zero,
        "protected stdout without --allow-export (d=0)",
    )?;
    assert!(err_zero.contains("--allow-export"), "err={err_zero}");

    fs::write(tmp.path.join("sec.csv"), "d\n2\n")?;
    let no_exp_two = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let err_two = assert_err(&no_exp_two, "protected stdout without --allow-export (d=2)")?;
    assert_eq!(err_zero, err_two);
    assert_eq!(no_exp_zero.stdout, no_exp_two.stdout);

    let with_exp = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let ok_stdout = assert_ok(&with_exp, "protected stdout with --allow-export")?;
    assert_eq!(ok_stdout, "ok\n");
    Ok(())
}

#[test]
fn root_env_binding_conflict_and_fail_closed_file_io() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("root_contracts")?;
    let other = TempDir::new("root_other")?;
    let pol = tmp.path.join("r.policy");
    let lock = tmp.path.join("r.lock");
    let src = tmp.path.join("r.dana");

    fs::write(&pol, "allow read file \"in.csv\" []\n")?;
    fs::write(
        &lock,
        "file \"in.csv\" {\n  row []\n  order []\n  x: bigint []\n}\n",
    )?;
    fs::write(
        &src,
        "schema R { x: Int }\nsource s = file(\"in.csv\") as R\npipeline p = s.ok\nsink o = stdout from p\n",
    )?;
    fs::write(tmp.path.join("in.csv"), "x\n42\n")?;

    let missing_root = run_cmd(
        &[
            "run",
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let mr_err = assert_err(&missing_root, "missing --root and DANA_ROOT")?;
    assert!(mr_err.contains("DANA_ROOT"), "err={mr_err}");

    let env_root_ok = run_cmd(
        &[
            "run",
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &other.path,
        &[("DANA_ROOT", tmp.path.to_str().ok_or("utf8")?)],
    )?;
    let env_stdout = assert_ok(&env_root_ok, "DANA_ROOT honored")?;
    assert!(env_stdout.contains("42\n"), "stdout={env_stdout}");

    let conflict_root = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[("DANA_ROOT", other.path.to_str().ok_or("utf8")?)],
    )?;
    let cf_err = assert_err(&conflict_root, "conflicting --root and DANA_ROOT")?;
    assert!(cf_err.contains("conflicting --root"), "err={cf_err}");

    let db_path = tmp.path.join("pure.sqlite");
    {
        let conn = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL); INSERT INTO t VALUES (7);",
        )?;
    }
    let db_pol = tmp.path.join("db.policy");
    let db_lock = tmp.path.join("db.lock");
    let db_src = tmp.path.join("db.dana");
    fs::write(&db_pol, "allow read db D \"t\" []\n")?;
    fs::write(
        &db_lock,
        "database D sqlite\ntable \"t\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )?;
    fs::write(
        &db_src,
        "schema R { id: Int key(.id) }\nsource s = db(D, \"t\") as R\npipeline p = s\nsink o = stdout from p\n",
    )?;
    let db_no_root = run_cmd(
        &[
            "run",
            "--policy",
            db_pol.to_str().ok_or("utf8")?,
            "--lock",
            db_lock.to_str().ok_or("utf8")?,
            "--db",
            &format!("D={}", db_path.display()),
            db_src.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let db_stdout = assert_ok(&db_no_root, "db-only job without --root")?;
    assert!(db_stdout.contains("7\n"), "stdout={db_stdout}");
    Ok(())
}

#[test]
fn parquet_rename_union_and_scrubbed_duplicate_json_key_e2e() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("parq_reg")?;
    let pol = tmp.path.join("q.policy");
    let lock = tmp.path.join("q.lock");
    let ingest = tmp.path.join("ingest.dana");
    let query = tmp.path.join("query.dana");

    fs::write(
        &pol,
        "allow read file \"seed.csv\" []\nallow write file \"data.parquet\" []\nallow read file \"data.parquet\" []\nallow read file \"bad.jsonl\" []\n",
    )?;
    fs::write(
        &lock,
        "file \"bad.jsonl\" {\n  row []\n  order []\n  id: bigint []\n}\nfile \"data.parquet\" {\n  row []\n  order []\n  id: bigint []\n  amt: bigint []\n  note: text [trusted]\n}\nfile \"seed.csv\" {\n  row []\n  order []\n  id: bigint []\n  amt: bigint []\n  note: text [trusted]\n}\n",
    )?;
    fs::write(
        tmp.path.join("seed.csv"),
        "id,amt,note\n1,10,a\n2,20,b\n3,30,c\n",
    )?;
    fs::write(
        &ingest,
        "schema S { id: Int amt: Int note: Text }\nsource s = file(\"seed.csv\") as S\npipeline p = s.ok\nsink o = file(\"data.parquet\") from p\n",
    )?;
    let ing_out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            ingest.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let _ = assert_ok(&ing_out, "parquet seed ingest")?;

    fs::write(
        &query,
        "schema S { id: Int amt: Int note: Text }\nsource s = file(\"data.parquet\") as S\npipeline base = s.ok\npipeline left_b = base |> where(.id == 1) |> rename(val: .amt) |> select(.id, .val)\npipeline right_b = base |> where(.id == 3) |> rename(val: .amt) |> select(.id, .val)\npipeline u = left_b |> union(right_b) |> sort(asc(.id))\nsink o = stdout from u\n",
    )?;
    let q_out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            query.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let q_stdout = assert_ok(&q_out, "parquet rename + multi-branch union")?;
    assert!(q_stdout.contains("1,10\n"), "stdout={q_stdout}");
    assert!(q_stdout.contains("3,30\n"), "stdout={q_stdout}");

    fs::write(
        tmp.path.join("bad.jsonl"),
        "{\"id\":1,\"TOP_SECRET_DUP_KEY\":2,\"TOP_SECRET_DUP_KEY\":3}\n",
    )?;
    let bad_dana = tmp.path.join("bad_jsonl.dana");
    fs::write(
        &bad_dana,
        "schema B { id: Int }\nsource s = file(\"bad.jsonl\") as B\npipeline p = s.ok\nsink o = stdout from p\n",
    )?;
    let bad_out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("utf8")?,
            "--policy",
            pol.to_str().ok_or("utf8")?,
            "--lock",
            lock.to_str().ok_or("utf8")?,
            bad_dana.to_str().ok_or("utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let bad_err = assert_err(&bad_out, "duplicate jsonl key")?;
    assert!(!bad_err.contains("TOP_SECRET_DUP_KEY"), "err={bad_err}");
    Ok(())
}

#[test]
fn run_and_preview_ignore_test_only_sources() -> Result<(), Box<dyn std::error::Error>> {
    let dir = super::TempDir::new("test_only_source")?;
    std::fs::write(
        dir.path.join("job.dana"),
        br#"
schema Item { amount: Int }
source live = file("live.csv") as Item
source fixture_only = file("fixture_only.jsonl") as Item
pipeline fixture_rows = fixture_only.ok |> derive(amount: .amount + 1)
sink output = stdout from live.ok
test "fixture only" {
  fake_file(fixture_only, table { | amount | | --- | | 2 | })
  assert table(fixture_rows) == table { | amount | | --- | | 3 | }
}
"#,
    )?;
    std::fs::write(dir.path.join("live.csv"), "amount\n1\n")?;
    std::fs::write(
        dir.path.join("dana.policy"),
        "allow read file \"live.csv\" []\nallow read file \"fixture_only.jsonl\" []\n",
    )?;
    std::fs::write(
        dir.path.join("schema.lock"),
        "file \"fixture_only.jsonl\" {\n  row []\n  order []\n  amount: bigint []\n}\nfile \"live.csv\" {\n  row []\n  order []\n  amount: bigint []\n}\n",
    )?;

    let run = super::run_cmd(
        &[
            "run",
            "--root",
            ".",
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert_eq!(
        super::assert_ok(&run, "live job")?,
        "== output ==\namount\n1\n"
    );
    let preview = super::run_cmd(
        &[
            "dry-run",
            "--root",
            ".",
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &dir.path,
        &[],
    )?;
    let preview = super::assert_ok(&preview, "preview of live job")?;
    assert!(preview.contains("1"), "{preview}");
    let offline = super::run_cmd(
        &[
            "test",
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert_eq!(
        super::assert_ok(&offline, "offline fixture")?,
        "ok (1 passed)\n"
    );
    Ok(())
}
