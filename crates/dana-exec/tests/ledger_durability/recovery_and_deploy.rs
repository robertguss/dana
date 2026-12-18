#![forbid(unsafe_code)]

use crate::temp::TempDir;
use crate::{dana_bin, mk_private_dir, repo_root, run_dana, setup_basic_regulated_job};
use dana_core::frontend::json::{Json, parse as parse_json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{hex, sha256::sha256};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{DurabilityConfig, RunConfig, run_with_config};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;

#[test]
fn multi_sink_mid_commit_failure_status_and_resume_recovery() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_resume")?;
    let root = tmp.path.join("root");
    mk_private_dir(&root)?;
    let csv_path = root.join("in.csv");
    fs::write(&csv_path, "id,parent_id\n1,100\n2,100\n")?;

    let db_path = tmp.path.join("sink.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE parent (id BIGINT PRIMARY KEY NOT NULL);\
         CREATE TABLE child (\
           id BIGINT PRIMARY KEY NOT NULL,\
           parent_id BIGINT NOT NULL REFERENCES parent(id) DEFERRABLE INITIALLY DEFERRED\
         );",
    )?;
    drop(conn);

    let lock_txt = "\
database OutDb sqlite
table \"child\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  parent_id: bigint [pii]
  key(.id)
}
file \"in.csv\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  parent_id: bigint [pii]
  key(.id)
}
";
    let pol_txt = "\
allow read file \"in.csv\" [pii]
allow write file \"out/first.csv\" [pii]
allow export file \"out/first.csv\" [pii]
allow write db OutDb \"child\" [pii]
allow export db OutDb \"child\" [pii]
release_budget file \"out/first.csv\" 1
";
    let src_txt = "\
schema Row {
  id: Int [pii]
  parent_id: Int [pii]
  key(.id)
}
source s = file(\"in.csv\") as Row
sink s_file = file(\"out/first.csv\", private: true, sanitize_formulas: true, allows: [pii]) from s.ok
sink s_db = db_upsert(OutDb, \"child\", key: .id, allows: [pii]) from s.ok
";
    fs::write(tmp.path.join("schema.lock"), lock_txt)?;
    fs::write(tmp.path.join("dana.policy"), pol_txt)?;
    fs::write(tmp.path.join("job.dana"), src_txt)?;

    let ldir = tmp.path.join("ledger");
    mk_private_dir(&ldir)?;
    let ledger = ldir.join("dana.ledger");
    let ledger_str = ledger.to_str().ok_or("utf8")?;
    let db_binding = format!("OutDb={}", db_path.display());

    let run1 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!run1.status.success());
    let err1 = String::from_utf8_lossy(&run1.stderr);
    assert!(err1.contains("stage=commit sink=s_db"), "err1={err1}");
    assert!(root.join("out/first.csv").exists());

    let status_out = run_dana(
        &["ledger", "status", "--ledger", ledger_str, "--json"],
        &tmp.path,
        &[],
    )?;
    assert!(
        status_out.status.success(),
        "ledger status failed: {}",
        String::from_utf8_lossy(&status_out.stderr)
    );
    let status_json = parse_json(&String::from_utf8_lossy(&status_out.stdout))?;
    assert_eq!(
        status_json.obj_get("total_runs"),
        Some(&Json::Number("1".into()))
    );
    assert_eq!(
        status_json.obj_get("committed_runs"),
        Some(&Json::Number("0".into()))
    );
    assert_eq!(
        status_json.obj_get("failed_runs"),
        Some(&Json::Number("1".into()))
    );
    let Some(Json::Array(inc)) = status_json.obj_get("incomplete_runs") else {
        return Err("missing incomplete_runs array".into());
    };
    assert_eq!(inc.len(), 1);
    let Some(Json::String(run_id)) = inc[0].obj_get("run_id") else {
        return Err("missing run_id in status".into());
    };
    assert_eq!(
        inc[0].obj_get("committed_sinks"),
        Some(&Json::Array(vec![Json::String("s_file".into())]))
    );
    assert_eq!(
        inc[0].obj_get("pending_sinks"),
        Some(&Json::Array(vec![Json::String("s_db".into())]))
    );

    let fresh_retry = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!fresh_retry.status.success());
    assert!(
        String::from_utf8_lossy(&fresh_retry.stderr).contains("release budget exhausted"),
        "post-Prepared failed run must still consume budget: {}",
        String::from_utf8_lossy(&fresh_retry.stderr)
    );

    fs::write(&csv_path, "id,parent_id\n1,100\n2,999\n")?;
    let drifted_input = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--resume",
            run_id,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!drifted_input.status.success());
    assert!(
        String::from_utf8_lossy(&drifted_input.stderr).contains("input versions drifted"),
        "{}",
        String::from_utf8_lossy(&drifted_input.stderr)
    );
    fs::write(&csv_path, "id,parent_id\n1,100\n2,100\n")?;

    fs::write(
        tmp.path.join("dana.policy"),
        format!("{pol_txt}min_group_size 7\n"),
    )?;
    let drifted_pol = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--resume",
            run_id,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!drifted_pol.status.success());
    assert!(
        String::from_utf8_lossy(&drifted_pol.stderr).contains("policy SHA-256 drifted"),
        "{}",
        String::from_utf8_lossy(&drifted_pol.stderr)
    );
    fs::write(tmp.path.join("dana.policy"), pol_txt)?;

    {
        let fix_conn =
            SqliteConn::open_nofollow(db_path.to_str().ok_or("utf8")?, SqliteOpenMode::ReadWrite)?;
        fix_conn.execute_batch("INSERT INTO parent VALUES (100);")?;
    }
    fs::write(root.join("out/first.csv"), "SENTINEL_SKIPPED\n")?;

    let resumed = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--resume",
            run_id,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        resumed.status.success(),
        "resume failed: {}",
        String::from_utf8_lossy(&resumed.stderr)
    );
    assert_eq!(
        fs::read_to_string(root.join("out/first.csv"))?,
        "SENTINEL_SKIPPED\n"
    );

    let check_conn =
        SqliteConn::open_nofollow(db_path.to_str().ok_or("utf8")?, SqliteOpenMode::ReadOnly)?;
    let mut stmt = check_conn.prepare("SELECT COUNT(*) FROM child")?;
    let mut rows = stmt.query();
    let count = rows.next_row()?.ok_or("missing count")?.column_int64(0);
    assert_eq!(count, 2);

    let status_after = run_dana(
        &["ledger", "status", "--ledger", ledger_str, "--json"],
        &tmp.path,
        &[],
    )?;
    assert!(status_after.status.success());
    let after_json = parse_json(&String::from_utf8_lossy(&status_after.stdout))?;
    assert_eq!(
        after_json.obj_get("committed_runs"),
        Some(&Json::Number("1".into()))
    );
    assert_eq!(
        after_json.obj_get("failed_runs"),
        Some(&Json::Number("0".into()))
    );

    let resume_again = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--resume",
            run_id,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "--db",
            &db_binding,
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!resume_again.status.success());
    assert!(
        String::from_utf8_lossy(&resume_again.stderr).contains("already committed"),
        "{}",
        String::from_utf8_lossy(&resume_again.stderr)
    );
    Ok(())
}

#[test]
fn idempotency_key_deduplicates_and_rejects_mismatched_reuse() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_idem")?;
    let root = setup_basic_regulated_job(&tmp.path, "release_budget file \"out/pub.csv\" 1\n")?;
    let ldir = tmp.path.join("ledger");
    mk_private_dir(&ldir)?;
    let ledger = ldir.join("dana.ledger");
    let ledger_str = ledger.to_str().ok_or("utf8")?;

    let r1 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--idempotency-key",
            "batch-2026-q1",
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        r1.status.success(),
        "r1 failed: {}",
        String::from_utf8_lossy(&r1.stderr)
    );

    fs::write(root.join("out/pub.csv"), "UNTOUCHED\n")?;
    let r2 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--idempotency-key",
            "batch-2026-q1",
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        r2.status.success(),
        "idempotent replay failed: {}",
        String::from_utf8_lossy(&r2.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&r2.stdout), "ok\n");
    assert_eq!(fs::read_to_string(root.join("out/pub.csv"))?, "UNTOUCHED\n");

    fs::write(root.join("in.csv"), "id,val\n1,99\n2,20\n")?;
    let r3 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--idempotency-key",
            "batch-2026-q1",
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!r3.status.success());
    assert!(
        String::from_utf8_lossy(&r3.stderr).contains("different program, policy, lock, or inputs"),
        "{}",
        String::from_utf8_lossy(&r3.stderr)
    );
    Ok(())
}

#[test]
fn expected_digests_input_manifest_and_mcp_ledger_isolation() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_pins")?;
    let root = setup_basic_regulated_job(&tmp.path, "")?;
    let ldir = tmp.path.join("ledger");
    mk_private_dir(&ldir)?;
    let ledger = ldir.join("dana.ledger");
    let ledger_str = ledger.to_str().ok_or("utf8")?;

    let pol_hash = hex(&sha256(&fs::read(tmp.path.join("dana.policy"))?));
    let lock_hash = hex(&sha256(&fs::read(tmp.path.join("schema.lock"))?));
    let in_hash = hex(&sha256(&fs::read(root.join("in.csv"))?));
    let manifest_path = tmp.path.join("inputs.sha256");
    fs::write(&manifest_path, format!("{in_hash}  in.csv\n"))?;

    let ok = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--expected-policy-sha256",
            &pol_hash,
            "--expected-lock-sha256",
            &lock_hash,
            "--input-manifest",
            manifest_path.to_str().ok_or("utf8")?,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        ok.status.success(),
        "pinned run failed: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    let wrong_hash = "0".repeat(64);
    let bad_pol = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--expected-policy-sha256",
            &wrong_hash,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!bad_pol.status.success());
    assert!(String::from_utf8_lossy(&bad_pol.stderr).contains("policy SHA-256 mismatch"));

    let bad_lock = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--expected-lock-sha256",
            &wrong_hash,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!bad_lock.status.success());
    assert!(String::from_utf8_lossy(&bad_lock.stderr).contains("lock SHA-256 mismatch"));

    fs::write(&manifest_path, format!("{wrong_hash}  in.csv\n"))?;
    let bad_manifest = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--input-manifest",
            manifest_path.to_str().ok_or("utf8")?,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!bad_manifest.status.success());
    assert!(
        String::from_utf8_lossy(&bad_manifest.stderr).contains("input manifest SHA-256 mismatch")
    );

    let ws = tmp.path.join("ws");
    fs::create_dir_all(&ws)?;
    for flag in [
        "--ledger",
        "--resume",
        "--idempotency-key",
        "--expected-policy-sha256",
        "--expected-lock-sha256",
        "--input-manifest",
    ] {
        let mcp_out = run_dana(
            &["mcp", "--workspace", ws.to_str().ok_or("utf8")?, flag, "x"],
            &tmp.path,
            &[],
        )?;
        assert!(!mcp_out.status.success());
        assert!(
            String::from_utf8_lossy(&mcp_out.stderr).contains("forbidden on 'dana mcp'"),
            "flag={flag} stderr={}",
            String::from_utf8_lossy(&mcp_out.stderr)
        );
    }
    let mcp_env = run_dana(
        &["mcp", "--workspace", ws.to_str().ok_or("utf8")?],
        &tmp.path,
        &[("DANA_LEDGER", ledger_str)],
    )?;
    assert!(!mcp_env.status.success());
    assert!(String::from_utf8_lossy(&mcp_env.stderr).contains("DANA_LEDGER"));
    Ok(())
}

#[test]
fn deploy_reference_host_units_and_wrapper_validate() -> Result<(), Box<dyn Error>> {
    let root = repo_root();
    let mcp_socket = fs::read_to_string(root.join("deploy/systemd/dana-mcp.socket"))?;
    for req in [
        "ListenStream=/run/dana/mcp.sock",
        "Accept=yes",
        "SocketUser=dana-agent",
        "SocketMode=0660",
    ] {
        assert!(mcp_socket.contains(req), "dana-mcp.socket missing {req}");
    }

    let mcp_unit = fs::read_to_string(root.join("deploy/systemd/dana-mcp@.service"))?;
    for req in [
        "User=dana-agent",
        "StandardInput=socket",
        "StandardOutput=socket",
        "PrivateNetwork=yes",
        "ProtectSystem=strict",
        "NoNewPrivileges=yes",
        "InaccessiblePaths=/var/lib/dana",
    ] {
        assert!(mcp_unit.contains(req), "dana-mcp@.service missing {req}");
    }

    let run_unit = fs::read_to_string(root.join("deploy/systemd/dana-run@.service"))?;
    for req in [
        "User=dana-host",
        "SupplementaryGroups=dana-agent",
        "UMask=0077",
        "ProtectSystem=strict",
        "NoNewPrivileges=yes",
        "host-run.sh %i",
    ] {
        assert!(run_unit.contains(req), "dana-run@.service missing {req}");
    }

    let wrapper = root.join("deploy/host-run.sh");
    let bash_chk = Command::new("bash").args(["-n"]).arg(&wrapper).output()?;
    assert!(
        bash_chk.status.success(),
        "bash -n failed: {}",
        String::from_utf8_lossy(&bash_chk.stderr)
    );

    let tmp = TempDir::new("deploy_wrapper")?;
    let data_root = setup_basic_regulated_job(&tmp.path, "")?;
    let jobs_dir = tmp.path.join("jobs");
    mk_private_dir(&jobs_dir)?;
    let ldir = tmp.path.join("ledger");
    mk_private_dir(&ldir)?;
    let ledger = ldir.join("dana.ledger");
    let pol_hash = hex(&sha256(&fs::read(tmp.path.join("dana.policy"))?));
    let lock_hash = hex(&sha256(&fs::read(tmp.path.join("schema.lock"))?));
    let env_txt = format!(
        "DANA_JOB_FILE={}\n\
         DANA_POLICY_PATH={}\n\
         DANA_EXPECTED_POLICY_SHA256={pol_hash}\n\
         DANA_LOCK_PATH={}\n\
         DANA_EXPECTED_LOCK_SHA256={lock_hash}\n\
         DANA_LEDGER={}\n\
         DANA_ROOT={}\n\
         DANA_IDEMPOTENCY_KEY=deploy-smoke-key\n",
        tmp.path.join("job.dana").display(),
        tmp.path.join("dana.policy").display(),
        tmp.path.join("schema.lock").display(),
        ledger.display(),
        data_root.display(),
    );
    fs::write(jobs_dir.join("smoke.env"), env_txt)?;
    let out = Command::new("bash")
        .arg(&wrapper)
        .arg("smoke")
        .env("DANA_BIN", dana_bin())
        .env("DANA_JOBS_DIR", &jobs_dir)
        .output()?;
    assert!(
        out.status.success(),
        "host-run.sh failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "ok\n");
    assert!(data_root.join("out/pub.csv").exists());

    let fake_id = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let resume_out = Command::new("bash")
        .arg(&wrapper)
        .args(["smoke", "--resume", fake_id])
        .env("DANA_BIN", dana_bin())
        .env("DANA_JOBS_DIR", &jobs_dir)
        .output()?;
    assert!(!resume_out.status.success());
    let resume_err = String::from_utf8_lossy(&resume_out.stderr);
    assert!(
        resume_err.contains("cannot resume unknown run_id"),
        "wrapper must omit DANA_IDEMPOTENCY_KEY when --resume is passed; got: {resume_err}"
    );
    Ok(())
}

#[test]
fn slice3a_parameterized_paths_live_run_and_wildcard_release_budget() -> Result<(), Box<dyn Error>>
{
    let dir = TempDir::new("param-paths-e2e")?;
    let root = dir.path.join("root");
    let ledger_dir = dir.path.join("ledger");
    mk_private_dir(&root)?;
    mk_private_dir(&ledger_dir)?;
    fs::create_dir_all(root.join("in/east"))?;

    fs::write(root.join("in/east/2026-01-15.csv"), "id\n10\n20\n")?;
    fs::write(root.join("in/east/2026-01-16.csv"), "id\n30\n40\n")?;

    let job_path = dir.path.join("batch.dana");
    fs::write(
        &job_path,
        r#"
param region: Text = "east"
param batch_date: Date
schema Row {
  id: Int [pii]
  key(.id)
}
source raw = file("in/${region}/${batch_date}.csv") as Row
sink out = file("out/report_${batch_date}.parquet", private: true, allows: [pii]) from raw.ok
"#,
    )?;
    let policy = parse_policy(
        br#"
allow read file "in/*/*.csv" [pii]
allow write file "out/report_*.parquet" [pii]
allow export file "out/report_*.parquet" [pii]
release_budget file "out/report_*.parquet" 1
"#,
    )?;
    let lock = parse_lock(
        br#"
file "in/*/*.csv" {
  row [pii]
  order []
  id: bigint [pii]
  key(.id)
}
"#,
    )?;

    let mut cfg1 = RunConfig {
        file: job_path.clone(),
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::from([("batch_date".to_owned(), "2026-01-15".to_owned())]),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger_dir.join("dana.ledger")),
            ..Default::default()
        },
    };
    let out1 = run_with_config(&cfg1)?;
    assert_eq!(out1, "ok\n");
    assert!(root.join("out/report_2026-01-15.parquet").exists());

    cfg1.params
        .insert("batch_date".to_owned(), "2026-01-16".to_owned());
    let err2 = run_with_config(&cfg1)
        .err()
        .ok_or("second dated run must exhaust wildcard release_budget")?;
    assert!(
        err2.contains("release budget exhausted"),
        "expected wildcard release budget exhaustion, got: {err2}"
    );
    assert!(!root.join("out/report_2026-01-16.parquet").exists());
    Ok(())
}
