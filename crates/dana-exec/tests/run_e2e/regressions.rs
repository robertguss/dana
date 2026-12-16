#![forbid(unsafe_code)]

use crate::{TempDir, assert_err, assert_ok, run_cmd};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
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

    let ledger_dir = tmp.path.join("reg_ledger");
    fs::create_dir_all(&ledger_dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))?;
    }
    let ledger_path = ledger_dir.join("dana.ledger");
    let with_exp = run_cmd(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_path.to_str().ok_or("utf8")?,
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

#[test]
fn adversarial_r1_source_aliasing_before_trust_and_cli_redaction()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = super::TempDir::new("adv_r1")?;

    #[cfg(unix)]
    {
        let root = dir.path.join("alias_root");
        std::fs::create_dir_all(&root)?;
        let a_csv = root.join("a.csv");
        let b_csv = root.join("b.csv");
        std::fs::write(&a_csv, "id\n1\n")?;
        std::fs::hard_link(&a_csv, &b_csv)?;
        std::fs::write(
            dir.path.join("alias.policy"),
            "allow read file \"a.csv\" []\nallow read file \"b.csv\" []\n",
        )?;
        std::fs::write(
            dir.path.join("alias.lock"),
            "file \"a.csv\" {\n  row []\n  order []\n  id: bigint []\n}\nfile \"b.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
        )?;
        std::fs::write(
            dir.path.join("alias.dana"),
            br#"
schema R { id: Int }
source a = file("a.csv") as R
source b = file("b.csv") as R
pipeline ca = a.ok |> summarize(n: count())
pipeline cb = b.ok |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
        )?;
        let out = super::run_cmd(
            &[
                "run",
                "--root",
                "alias_root",
                "--policy",
                "alias.policy",
                "--lock",
                "alias.lock",
                "alias.dana",
            ],
            &dir.path,
            &[],
        )?;
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("multiple file sources alias the same file"),
            "stderr={err}"
        );
    }

    let db_path = dir.path.join("before_trust.db");
    {
        let conn = dana_exec::db::sqlite::SqliteConn::open_nofollow(
            db_path.to_str().ok_or("utf8")?,
            dana_exec::db::sqlite::SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, bio TEXT NOT NULL);
             INSERT INTO dst (id, bio) VALUES (1, 'EXISTING_UNTRUSTED_INJECTION');
             CREATE TABLE sec_tbl (id INTEGER PRIMARY KEY NOT NULL, secret_col TEXT NOT NULL);
             INSERT INTO sec_tbl (id, secret_col) VALUES (0, 'TOP_SECRET_VALUE');",
        )?;
    }
    let root2 = dir.path.join("r2");
    std::fs::create_dir_all(&root2)?;
    std::fs::write(root2.join("in.csv"), "id,bio\n1,CLEAN_TRUSTED_UPDATE\n")?;
    std::fs::write(
        dir.path.join("bt.policy"),
        "allow read file \"in.csv\" [pii]\nallow read db Store \"dst\" [pii]\nallow write db Store \"dst\" [pii]\nallow export db Store \"dst\" [pii]\nallow read db Store \"sec_tbl\" [secret]\n",
    )?;
    std::fs::write(
        dir.path.join("bt.lock"),
        "database Store sqlite\ntable \"dst\" {\n  row [pii, untrusted]\n  order [pii, untrusted]\n  id: bigint []\n  bio: text [pii, untrusted]\n  key(.id)\n}\ntable \"sec_tbl\" {\n  row []\n  order []\n  id: bigint []\n  secret_col: text [secret]\n  key(.id)\n}\nfile \"in.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint []\n  bio: text [pii, trusted]\n  key(.id)\n}\n",
    )?;
    std::fs::write(
        dir.path.join("bt.dana"),
        br#"
schema R { id: Int bio: Text [pii] key(.id) }
source s = file("in.csv") as R
sink out = db_upsert(Store, "dst", key: .id, allows: [pii]) from s.ok
"#,
    )?;
    let preview = super::run_cmd(
        &[
            "dry-run",
            "--allow-preview",
            "--root",
            "r2",
            "--policy",
            "bt.policy",
            "--lock",
            "bt.lock",
            "--db",
            &format!("Store={}", db_path.display()),
            "bt.dana",
        ],
        &dir.path,
        &[],
    )?;
    let preview_out = super::assert_ok(&preview, "dry-run before_trust")?;
    assert!(
        !preview_out.contains("EXISTING_UNTRUSTED_INJECTION"),
        "raw untrusted before value leaked: {preview_out}"
    );
    assert!(
        preview_out.contains("[UNTRUSTED_TEXT:sha256:"),
        "expected untrusted handle for before value: {preview_out}"
    );
    assert!(
        preview_out.contains("-> \"CLEAN_TRUSTED_UPDATE\""),
        "expected trusted after value: {preview_out}"
    );

    std::fs::write(
        dir.path.join("sec_proj.dana"),
        br#"
schema IdOnly { id: Int key(.id) }
source s = db(Store, "sec_tbl") as IdOnly
pipeline p = s |> derive(boom: 1 / .id)
sink out = stdout from p
"#,
    )?;
    let sec_err = super::run_cmd(
        &[
            "dry-run",
            "--allow-preview",
            "--policy",
            "bt.policy",
            "--lock",
            "bt.lock",
            "--db",
            &format!("Store={}", db_path.display()),
            "sec_proj.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!sec_err.status.success());
    let sec_stderr = String::from_utf8_lossy(&sec_err.stderr);
    assert!(
        sec_stderr.contains("dry-run failed [stage=exec") && sec_stderr.contains("code=arithmetic"),
        "unprojected secret column must trigger secret error masking: {sec_stderr}"
    );

    let typo = super::run_cmd(
        &[
            "dry-run",
            "--db=Store=postgres://u:SUPER_SECRET_TYPO_PW@db.local:5432/prod",
            "bt.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!typo.status.success());
    let typo_err = String::from_utf8_lossy(&typo.stderr);
    assert!(
        !typo_err.contains("SUPER_SECRET_TYPO_PW"),
        "typo flag leaked URI password: {typo_err}"
    );
    assert!(
        typo_err.contains("[REDACTED:secret]"),
        "expected redacted marker in typo flag error: {typo_err}"
    );

    let missing_pol = super::run_cmd(
        &[
            "dry-run",
            "--policy",
            "/tmp/hidden_host_dir_999/nope.policy",
            "bt.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!missing_pol.status.success());
    let mp_err = String::from_utf8_lossy(&missing_pol.stderr);
    assert!(
        !mp_err.contains("hidden_host_dir_999"),
        "missing policy error leaked host path: {mp_err}"
    );

    let bad_codec = super::run_cmd(
        &[
            "run",
            "--parquet-compression",
            "postgres://test:REDACTION_FIXTURE@localhost/example",
            "bt.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!bad_codec.status.success());
    let bc_err = String::from_utf8_lossy(&bad_codec.stderr);
    assert!(
        !bc_err.to_ascii_lowercase().contains("redaction_fixture"),
        "parquet compression error leaked URI credentials: {bc_err}"
    );
    assert!(
        bc_err.contains("[REDACTED:secret]"),
        "expected redacted marker in parquet compression error: {bc_err}"
    );

    let uri_fixture = "postgres://test:REDACTION_FIXTURE@localhost/example";
    for args in [
        vec![
            "infer-schema",
            "--policy",
            "bt.policy",
            "--lock",
            "bt.lock",
            "file",
            uri_fixture,
        ],
        vec![
            "check",
            "--param",
            "postgres://test:REDACTION_FIXTURE@localhost/example=a",
            "--param",
            "postgres://test:REDACTION_FIXTURE@localhost/example=b",
            "bt.dana",
        ],
        vec!["explain", uri_fixture],
    ] {
        let out = super::run_cmd(&args, &dir.path, &[])?;
        assert!(!out.status.success(), "args={args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !err.to_ascii_lowercase().contains("redaction_fixture"),
            "CLI leaked URI credentials for args={args:?}: {err}"
        );
        assert!(
            err.contains("[REDACTED:secret]"),
            "expected redacted marker for args={args:?}: {err}"
        );
    }

    let extra_uk_db = dir.path.join("extra_uk.db");
    {
        let conn = dana_exec::db::sqlite::SqliteConn::open_nofollow(
            extra_uk_db.to_str().ok_or("utf8")?,
            dana_exec::db::sqlite::SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "CREATE TABLE src (id INTEGER PRIMARY KEY NOT NULL, note TEXT NOT NULL);
             INSERT INTO src (id, note) VALUES (1, 'a');
             CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, note TEXT NOT NULL UNIQUE);",
        )?;
    }
    std::fs::write(
        dir.path.join("uk.policy"),
        "allow read db Store \"src\" []\nallow write db Store \"dst\" []\n",
    )?;
    std::fs::write(
        dir.path.join("uk.lock"),
        "database Store sqlite\ntable \"dst\" {\n  row []\n  order []\n  id: bigint []\n  note: text [untrusted]\n  key(.id)\n}\ntable \"src\" {\n  row []\n  order []\n  id: bigint []\n  note: text [untrusted]\n  key(.id)\n}\n",
    )?;
    std::fs::write(
        dir.path.join("uk.dana"),
        br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
sink out = db_upsert(Store, "dst", key: .id, allows: []) from s
"#,
    )?;
    let uk_run = super::run_cmd(
        &[
            "run",
            "--policy",
            "uk.policy",
            "--lock",
            "uk.lock",
            "--db",
            &format!("Store={}", extra_uk_db.display()),
            "uk.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!uk_run.status.success());
    let uk_err = String::from_utf8_lossy(&uk_run.stderr);
    assert!(
        uk_err.contains("unique constraint (note) absent from schema.lock"),
        "extra live SQLite UNIQUE constraint must fail upsert lock verification: {uk_err}"
    );

    let view_alias_db = dir.path.join("view_alias.db");
    {
        let conn = dana_exec::db::sqlite::SqliteConn::open_nofollow(
            view_alias_db.to_str().ok_or("utf8")?,
            dana_exec::db::sqlite::SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL);
             INSERT INTO t (id) VALUES (1);
             CREATE VIEW v AS SELECT id FROM t;
             CREATE TABLE t2 (id INTEGER PRIMARY KEY NOT NULL);
             INSERT INTO t2 (id) VALUES (2);
             CREATE VIEW v2 AS SELECT id FROM t2;",
        )?;
    }
    std::fs::write(
        dir.path.join("va.policy"),
        "allow read db Store \"t\" []\nallow read db Store \"t2\" []\nallow read db Store \"v\" []\nallow read db Store \"v2\" []\n",
    )?;
    std::fs::write(
        dir.path.join("va.lock"),
        "database Store sqlite\ntable \"t\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\ntable \"t2\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\ntable \"v\" {\n  row []\n  order []\n  id: bigint? []\n}\ntable \"v2\" {\n  row []\n  order []\n  id: bigint? []\n}\n",
    )?;
    std::fs::write(
        dir.path.join("va_bad.dana"),
        br#"
schema R { id: Int }
schema V { id: Int? }
source a = db(Store, "t") as R
source b = db(Store, "v") as V
pipeline ca = a |> summarize(n: count())
pipeline cb = b |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
    )?;
    let va_bad = super::run_cmd(
        &[
            "run",
            "--policy",
            "va.policy",
            "--lock",
            "va.lock",
            "--db",
            &format!("Store={}", view_alias_db.display()),
            "va_bad.dana",
        ],
        &dir.path,
        &[],
    )?;
    assert!(!va_bad.status.success());
    let va_err = String::from_utf8_lossy(&va_bad.stderr);
    assert!(
        va_err.contains("alias the same SQLite table"),
        "SQLite view + base table overlap must fail: {va_err}"
    );

    std::fs::write(
        dir.path.join("va_ok.dana"),
        br#"
schema R { id: Int }
schema V { id: Int? }
source a = db(Store, "t") as R
source b = db(Store, "v2") as V
pipeline ca = a |> summarize(n: count())
pipeline cb = b |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
    )?;
    let va_ok = super::run_cmd(
        &[
            "run",
            "--policy",
            "va.policy",
            "--lock",
            "va.lock",
            "--db",
            &format!("Store={}", view_alias_db.display()),
            "va_ok.dana",
        ],
        &dir.path,
        &[],
    )?;
    let va_out = super::assert_ok(&va_ok, "disjoint SQLite table + view")?;
    assert!(va_out.contains("2"), "expected tot=2, got: {va_out}");
    Ok(())
}
