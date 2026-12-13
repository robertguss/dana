#![forbid(unsafe_code)]

mod common;
#[path = "phase1_workflows/interop_pg.rs"]
mod interop_pg;

use dana_core::frontend::json::{self, Json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use dana_exec::vm::fixtures::run_tests;
use std::collections::BTreeMap;
use std::env;
use std::error::Error;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ_P1: AtomicUsize = AtomicUsize::new(1);

pub(crate) struct TempDir(pub(crate) PathBuf);

impl TempDir {
    pub(crate) fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ_P1.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("dana_p1_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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

fn extract_digest_hex(msg: &str) -> Result<String, Box<dyn Error>> {
    msg.split_whitespace()
        .find(|tok| tok.len() == 64 && tok.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(str::to_owned)
        .ok_or_else(|| format!("missing 64-hex digest in: {msg}").into())
}

#[test]
fn tpch_q1_pricing_summary_matches_exact_fixtures() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("tpch_q1")?;
    let csv_path = dir.0.join("lineitem.csv");
    fs::write(
        &csv_path,
        "id,returnflag,linestatus,qty,price,discount,tax,shipdate\n\
         1,A,F,10,100.00,0.05,0.08,1998-08-15\n\
         2,A,F,20,50.50,0.10,0.04,1998-09-02\n\
         3,N,O,5,200.00,0.00,0.05,1998-07-01\n\
         4,N,O,15,80.00,0.02,0.06,1998-08-01\n\
         5,R,F,8,25.25,0.04,0.02,1998-06-15\n\
         6,A,F,100,999.00,0.50,0.10,1998-09-03\n",
    )?;

    let lock = parse_lock(
        br#"file "lineitem.csv" {
  row []
  order []
  id: bigint []
  returnflag: text [trusted]
  linestatus: text [trusted]
  qty: bigint []
  price: numeric []
  discount: numeric []
  tax: numeric []
  shipdate: date []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(b"allow read file \"lineitem.csv\" []\n")?;

    let q1_src = r#"schema Lineitem {
  id: Int
  returnflag: Text
  linestatus: Text
  qty: Int
  price: Decimal
  discount: Decimal
  tax: Decimal
  shipdate: Date
  key(.id)
}
source lineitem = file("lineitem.csv") as Lineitem
pipeline q1 = lineitem.ok
  |> where(.shipdate <= Date("1998-09-02"))
  |> group_by(.returnflag, .linestatus)
  |> summarize(
    sum_qty: sum(.qty),
    sum_base_price: sum(.price),
    sum_disc_price: sum(to_decimal(.qty) * .price * (1.00 - .discount)),
    sum_charge: sum(to_decimal(.qty) * .price * (1.00 - .discount) * (1.00 + .tax)),
    avg_qty: mean(.qty),
    avg_price: mean(.price),
    avg_disc: mean(.discount),
    count_order: count()
  )
  |> sort(asc(.returnflag), asc(.linestatus))
sink out = stdout from q1
test "tpch q1 pricing summary" {
  fake_file(lineitem, table {
    | id | returnflag | linestatus | qty | price | discount | tax | shipdate |
    | --- | --- | --- | --- | --- | --- | --- | --- |
    | 1 | "A" | "F" | 10 | 100.00 | 0.05 | 0.08 | Date("1998-08-15") |
    | 2 | "A" | "F" | 20 | 50.50 | 0.10 | 0.04 | Date("1998-09-02") |
    | 3 | "N" | "O" | 5 | 200.00 | 0.00 | 0.05 | Date("1998-07-01") |
    | 4 | "N" | "O" | 15 | 80.00 | 0.02 | 0.06 | Date("1998-08-01") |
    | 5 | "R" | "F" | 8 | 25.25 | 0.04 | 0.02 | Date("1998-06-15") |
    | 6 | "A" | "F" | 100 | 999.00 | 0.50 | 0.10 | Date("1998-09-03") |
  })
  assert table(q1) == table {
    | returnflag | linestatus | sum_qty | sum_base_price | sum_disc_price | sum_charge | avg_qty | avg_price | avg_disc | count_order |
    | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
    | "A" | "F" | 30 | 150.5 | 1859.0 | 1971.36 | 15.0 | 75.25 | 0.075 | 2 |
    | "N" | "O" | 20 | 280.0 | 2176.0 | 2296.56 | 10.0 | 140.0 | 0.01 | 2 |
    | "R" | "F" | 8 | 25.25 | 193.92 | 197.7984 | 8.0 | 25.25 | 0.04 | 1 |
  }
}
"#;
    let summary =
        run_tests(q1_src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(q1_src)))?;
    assert_eq!(summary.passed, 1);

    let job_file = dir.0.join("tpch_q1.dana");
    fs::write(&job_file, q1_src)?;
    let cfg = RunConfig {
        file: job_file,
        policy: policy.clone(),
        lock: Some(lock),
        root: Some(dir.0.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let csv_out = run_with_config(&cfg)?;
    assert!(
        csv_out.contains("A,F,30,150.5,1859.0,1971.36,15.0,75.25,0.075,2"),
        "{csv_out}"
    );
    assert!(
        csv_out.contains("N,O,20,280.0,2176.0,2296.56,10.0,140.0,0.01,2"),
        "{csv_out}"
    );
    assert!(
        csv_out.contains("R,F,8,25.25,193.92,197.7984,8.0,25.25,0.04,1"),
        "{csv_out}"
    );

    let db_path = dir.0.join("tpch.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE lineitem (\
            id BIGINT PRIMARY KEY NOT NULL,\
            returnflag TEXT NOT NULL,\
            linestatus TEXT NOT NULL,\
            qty BIGINT NOT NULL,\
            price TEXT NOT NULL,\
            discount TEXT NOT NULL,\
            tax TEXT NOT NULL,\
            shipdate TEXT NOT NULL\
         );\
         INSERT INTO lineitem VALUES\
            (1,'A','F',10,'100.00','0.05','0.08','1998-08-15'),\
            (2,'A','F',20,'50.50','0.10','0.04','1998-09-02'),\
            (3,'N','O',5,'200.00','0.00','0.05','1998-07-01'),\
            (4,'N','O',15,'80.00','0.02','0.06','1998-08-01'),\
            (5,'R','F',8,'25.25','0.04','0.02','1998-06-15'),\
            (6,'A','F',100,'999.00','0.50','0.10','1998-09-03');",
    )?;
    let db_lock = parse_lock(
        br#"database Warehouse sqlite
table "lineitem" {
  row []
  order []
  id: bigint []
  returnflag: text [trusted]
  linestatus: text [trusted]
  qty: bigint []
  price: numeric []
  discount: numeric []
  tax: numeric []
  shipdate: date []
  key(.id)
}
"#,
    )?;
    let db_pol = parse_policy(b"allow read db Warehouse \"lineitem\" []\n")?;
    let db_job = dir.0.join("tpch_q1_db.dana");
    fs::write(
        &db_job,
        r#"schema Lineitem {
  id: Int
  returnflag: Text
  linestatus: Text
  qty: Int
  price: Decimal
  discount: Decimal
  tax: Decimal
  shipdate: Date
  key(.id)
}
source lineitem = db(Warehouse, "lineitem") as Lineitem
pipeline q1 = lineitem
  |> where(.shipdate <= Date("1998-09-02"))
  |> group_by(.returnflag, .linestatus)
  |> summarize(
    sum_qty: sum(.qty),
    sum_base_price: sum(.price),
    sum_disc_price: sum(to_decimal(.qty) * .price * (1.00 - .discount)),
    sum_charge: sum(to_decimal(.qty) * .price * (1.00 - .discount) * (1.00 + .tax)),
    avg_qty: mean(.qty),
    avg_price: mean(.price),
    avg_disc: mean(.discount),
    count_order: count()
  )
  |> sort(asc(.returnflag), asc(.linestatus))
sink out = stdout from q1
"#,
    )?;
    let db_cfg = RunConfig {
        file: db_job,
        policy: db_pol,
        lock: Some(db_lock),
        root: None,
        db_bindings: BTreeMap::from([("Warehouse".into(), db_path.to_string_lossy().into_owned())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let pushed = run_with_config_opts(&db_cfg, true)?;
    let vm_only = run_with_config_opts(&db_cfg, false)?;
    assert_eq!(pushed, vm_only);
    assert_eq!(pushed, csv_out);
    Ok(())
}

#[test]
fn workflow_c_combined_1b_1c_1d_1e_pipeline_with_public_release() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("workflow_c")?;
    let ws = dir.0.join("ws");
    fs::create_dir_all(ws.join("lib"))?;
    let root = dir.0.join("data");
    fs::create_dir_all(&root)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700))?;
    }

    let enroll_csv = root.join("enrollments.csv");
    fs::write(
        &enroll_csv,
        "pid,dept,raw_score,day,ts\n\
         1,  Bio  ,95,2025-02-10,2025-02-10T10:00:00Z\n\
         2,bio,82,2025-02-14,2025-02-14T11:30:00Z\n\
         3,BIO,74,2025-02-19,2025-02-19T12:00:00Z\n\
         4,Bio,91,2025-02-20,2025-02-20T14:00:00Z\n\
         5,bio,65,2025-02-22,2025-02-22T16:00:00Z\n\
         6,Bio,bad_int,2025-02-25,2025-02-25T17:00:00Z\n\
         7,Bio,88,2024-11-01,2024-11-01T08:00:00Z\n\
         8,Chem,90,2025-02-05,2025-02-05T09:00:00Z\n\
         9,Bio,85,not-a-date,2025-02-26T09:00:00Z\n",
    )?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&enroll_csv, fs::Permissions::from_mode(0o600))?;
    }

    let lock_txt = r#"file "enrollments.csv" {
  row [pii]
  order [pii]
  pid: bigint [pii, person_id]
  dept: text [trusted]
  raw_score: text [pii, untrusted]
  day: date [pii]
  ts: timestamptz [pii]
  key(.pid)
}
file "public_bands.csv" {
  row [untrusted]
  order [untrusted]
  month: date [untrusted]
  n: bigint [untrusted]
  total_pts: bigint [untrusted]
  avg_pts: numeric ? [non_additive, untrusted]
}
"#;
    let lock_path = dir.0.join("schema.lock");
    fs::write(&lock_path, lock_txt)?;

    fs::write(
        ws.join("lib/scoring.dana"),
        r#"param cutoff_year: Int = 2020
schema Enrollment {
  pid: Int [pii]
  dept: Text
  raw_score: Text [pii, untrusted]
  day: Date [pii]
  ts: Timestamp [pii]
  key(.pid)
}
fn score_band(s: Int) -> Text {
  let clamped = if s < 0 { 0 } else if s > 100 { 100 } else { s } in
  if clamped >= 90 {
    "high"
  } else if clamped >= 75 {
    "mid"
  } else {
    "base"
  }
}
"#,
    )?;

    let job_src = r#"import "lib/scoring.dana"
source enroll = file("enrollments.csv") as Enrollment
pipeline scored = enroll.ok
  |> where(.ts.date.year >= cutoff_year)
  |> derive(
    dept_norm: .dept.trim.lower,
    month: coarsen(.day),
    parsed: try_parse_int(.raw_score)
  )
  |> where(.parsed != none)
  |> derive(
    pts: let v = .parsed ?? 0 in v,
    band: score_band(.parsed ?? 0)
  )
  |> where(.dept_norm.starts_with("b") and .band != "none")
pipeline summary = scored
  |> group_by(.month)
  |> summarize(
    n: count(),
    total_pts: sum(.pts),
    avg_pts: mean(.pts)
  )
  |> suppress_small_groups(min: 5, distinct_by: .pid)
  |> shuffle
sink pub_file = file("public_bands.csv", private: false, sanitize_formulas: true, allows: []) from summary
sink pub_stdout = stdout from summary
sink bad_rows = file("enroll_bad.csv", private: true, sanitize_formulas: true, allows: [pii]) from enroll.bad
"#;
    let job_path = ws.join("workflow_c.dana");
    fs::write(&job_path, job_src)?;

    let pre_pol_path = dir.0.join("pre.policy");
    fs::write(
        &pre_pol_path,
        "allow read file \"enrollments.csv\" [pii]\n\
         allow write file \"public_bands.csv\" []\n\
         allow export file \"public_bands.csv\" []\n\
         allow write file \"enroll_bad.csv\" [pii]\n\
         allow export file \"enroll_bad.csv\" [pii]\n",
    )?;
    let mut pre_chk = Command::new(dana_bin());
    clean_env(&mut pre_chk);
    let pre_out = pre_chk
        .args([
            "check",
            "--policy",
            &pre_pol_path.to_string_lossy(),
            "--lock",
            &lock_path.to_string_lossy(),
            "--param",
            "cutoff_year=2025",
            &job_path.to_string_lossy(),
        ])
        .output()?;
    assert!(!pre_out.status.success());
    let digest = extract_digest_hex(&String::from_utf8_lossy(&pre_out.stderr))?;

    let pol_path = dir.0.join("dana.policy");
    fs::write(
        &pol_path,
        format!(
            "allow read file \"enrollments.csv\" [pii]\n\
             allow write file \"public_bands.csv\" []\n\
             allow export file \"public_bands.csv\" []\n\
             allow write file \"enroll_bad.csv\" [pii]\n\
             allow export file \"enroll_bad.csv\" [pii]\n\
             allow release \"{digest}\" \"suppression\" coarser [month] [pii]\n\
             allow release \"{digest}\" \"shuffle\" [pii]\n"
        ),
    )?;

    let mut no_exp = Command::new(dana_bin());
    clean_env(&mut no_exp);
    let no_exp_out = no_exp
        .args([
            "run",
            "--policy",
            &pol_path.to_string_lossy(),
            "--lock",
            &lock_path.to_string_lossy(),
            "--root",
            &root.to_string_lossy(),
            "--param",
            "cutoff_year=2025",
            &job_path.to_string_lossy(),
        ])
        .output()?;
    assert!(
        !no_exp_out.status.success(),
        "public release must fail without --allow-export"
    );

    let mut ok_cmd = Command::new(dana_bin());
    clean_env(&mut ok_cmd);
    let ok_out = ok_cmd
        .args([
            "run",
            "--allow-export",
            "--policy",
            &pol_path.to_string_lossy(),
            "--lock",
            &lock_path.to_string_lossy(),
            "--root",
            &root.to_string_lossy(),
            "--param",
            "cutoff_year=2025",
            &job_path.to_string_lossy(),
        ])
        .output()?;
    assert!(
        ok_out.status.success(),
        "workflow_c failed: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&ok_out.stdout);
    assert!(stdout.contains("2025-02-01,5,407,81.4"), "{stdout}");
    let pub_csv = fs::read_to_string(root.join("public_bands.csv"))?;
    assert!(pub_csv.contains("2025-02-01,5,407,81.4"), "{pub_csv}");
    let bad_csv = fs::read_to_string(root.join("enroll_bad.csv"))?;
    assert!(bad_csv.contains("9,\"'day\",\"'decode\""), "{bad_csv}");
    assert!(!bad_csv.contains("not-a-date"), "{bad_csv}");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let bad_mode = fs::metadata(root.join("enroll_bad.csv"))?
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(bad_mode, 0o600);
        let pub_mode = fs::metadata(root.join("public_bands.csv"))?
            .permissions()
            .mode()
            & 0o777;
        assert_ne!(pub_mode, 0o600);
    }
    Ok(())
}

fn assert_mcp_rejects_flag(
    ws: &Path,
    pol: &Path,
    lock: &Path,
    extra: &[&str],
) -> Result<(), Box<dyn Error>> {
    let mut cmd = Command::new(dana_bin());
    clean_env(&mut cmd);
    let out = cmd
        .args([
            "mcp",
            "--workspace",
            &ws.to_string_lossy(),
            "--policy",
            &pol.to_string_lossy(),
            "--lock",
            &lock.to_string_lossy(),
        ])
        .args(extra)
        .output()?;
    assert!(
        !out.status.success(),
        "dana mcp unexpectedly accepted {extra:?}"
    );
    Ok(())
}

#[test]
fn mcp_seven_tools_zero_live_data_discovery_proof() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("mcp_7tools")?;
    let ws = dir.0.join("ws");
    fs::create_dir_all(&ws)?;

    let lock_path = dir.0.join("schema.lock");
    fs::write(
        &lock_path,
        "database Inst postgres\n\
         table \"restricted_hr\" {\n  row [secret_hr]\n  order [secret_hr]\n  id: bigint [secret_hr]\n  key(.id)\n}\n\
         file \"never_exists_patients.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii, person_id]\n  email: text [pii, untrusted]\n  raw_age: text [pii, untrusted]\n  key(.id)\n}\n",
    )?;
    let pol_path = dir.0.join("dana.policy");
    fs::write(
        &pol_path,
        "min_group_size 6\n\
         allow read file \"never_exists_patients.csv\" [pii]\n\
         allow write file \"never_written_out.csv\" [pii]\n\
         allow export file \"never_written_out.csv\" [pii]\n",
    )?;
    fs::write(
        ws.join("clinical.dana"),
        r#"schema Patient {
  id: Int [pii]
  email: Text [pii, untrusted] where .email.contains("@")
  raw_age: Text [pii, untrusted]
  key(.id)
}
source pts = file("never_exists_patients.csv") as Patient
pipeline clean = pts.ok
  |> derive(age: try_parse_int(.raw_age))
  |> select(.id, .age)
sink out = file("never_written_out.csv", private: true, sanitize_formulas: true, allows: [pii]) from clean
test "synthetic diff proof" {
  fake_file(pts, table {
    | id | email | raw_age |
    | --- | --- | --- |
    | 1 | "a@inst.org" | "34" |
  })
  assert table(clean) == table {
    | id | age |
    | --- | --- |
    | 1 | 99 |
  }
}
"#,
    )?;

    assert_mcp_rejects_flag(&ws, &pol_path, &lock_path, &["--root", "/tmp"])?;
    assert_mcp_rejects_flag(
        &ws,
        &pol_path,
        &lock_path,
        &["--db", "Inst=postgres://localhost/x"],
    )?;
    assert_mcp_rejects_flag(
        &ws,
        &pol_path,
        &lock_path,
        &["--secret-file", "k=/etc/hostname"],
    )?;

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
        .spawn()?;
    {
        let stdin = proc.stdin.as_mut().ok_or("missing stdin")?;
        for req in [
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/list","params":{}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"lock_catalog","arguments":{}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"column_lineage","arguments":{"file":"clinical.dana","sink":"out"}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"explain","arguments":{"file":"clinical.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"quarantine_stub","arguments":{"file":"clinical.dana","source":"pts"}}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"test","arguments":{"file":"clinical.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"check","arguments":{"file":"clinical.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"guide","arguments":{}}}"#,
        ] {
            writeln!(stdin, "{req}")?;
        }
    }
    let out = proc.wait_with_output()?;
    assert!(
        out.status.success(),
        "mcp stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let replies: Vec<Json> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(replies.len(), 8);

    let Some(Json::Array(tools)) = replies[0]
        .obj_get("result")
        .and_then(|r| r.obj_get("tools"))
    else {
        return Err("missing tools list".into());
    };
    let mut tool_names: Vec<&str> = tools
        .iter()
        .filter_map(|t| match t.obj_get("name") {
            Some(Json::String(s)) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    tool_names.sort_unstable();
    assert_eq!(
        tool_names,
        vec![
            "check",
            "column_lineage",
            "explain",
            "guide",
            "lock_catalog",
            "quarantine_stub",
            "test",
        ]
    );

    let (cat, err) = extract_tool_text(&replies[1])?;
    assert!(!err, "{cat}");
    assert!(cat.contains("never_exists_patients.csv"), "{cat}");
    assert!(!cat.contains("restricted_hr"), "{cat}");

    let (lin, err) = extract_tool_text(&replies[2])?;
    assert!(!err, "{lin}");
    assert!(lin.contains("try_parse_int"), "{lin}");

    let (exp, err) = extract_tool_text(&replies[3])?;
    assert!(!err, "{exp}");
    let exp_json = json::parse(exp)?;
    assert!(exp_json.obj_get("digest").is_some());
    assert!(exp_json.obj_get("sinks").is_some());

    let (stub, err) = extract_tool_text(&replies[4])?;
    assert!(!err, "{stub}");
    assert!(stub.contains("quarantine_handler_dana"), "{stub}");

    let (tst, is_err) = extract_tool_text(&replies[5])?;
    assert!(is_err, "synthetic mismatch must fail test tool");
    assert!(tst.contains("expected: | 1 | 99 |"), "{tst}");
    assert!(tst.contains("actual:   | 1 | 34 |"), "{tst}");

    let (chk, err) = extract_tool_text(&replies[6])?;
    assert!(!err, "{chk}");
    assert!(chk.contains("digest"), "{chk}");

    let (guide, err) = extract_tool_text(&replies[7])?;
    assert!(!err, "{guide}");
    assert!(guide.contains("Dana"), "{guide}");

    assert!(!ws.join("never_exists_patients.csv").exists());
    assert!(!ws.join("never_written_out.csv").exists());
    Ok(())
}
