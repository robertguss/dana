#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use dana_exec::vm::fixtures::run_tests;
use std::collections::BTreeMap;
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

fn extract_digest_hex(msg: &str) -> Result<String, Box<dyn Error>> {
    msg.split_whitespace()
        .find(|tok| tok.len() == 64 && tok.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(str::to_owned)
        .ok_or_else(|| format!("missing 64-hex digest in: {msg}").into())
}

#[test]
fn tpch_q1_pricing_summary_matches_exact_fixtures() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("tpch_q1")?;
    let csv_path = dir.join("lineitem.csv");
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

    let job_file = dir.join("tpch_q1.dana");
    fs::write(&job_file, q1_src)?;
    let cfg = RunConfig {
        file: job_file,
        policy: policy.clone(),
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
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

    let db_path = dir.join("tpch.sqlite");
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
    let db_job = dir.join("tpch_q1_db.dana");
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
        max_memory_bytes: None,
        durability: Default::default(),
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
    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("lib"))?;
    let root = dir.join("data");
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
    let lock_path = dir.join("schema.lock");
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

    let pre_pol_path = dir.join("pre.policy");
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

    let pol_path = dir.join("dana.policy");
    fs::write(
        &pol_path,
        format!(
            "allow read file \"enrollments.csv\" [pii]\n\
             allow write file \"public_bands.csv\" []\n\
             allow export file \"public_bands.csv\" []\n\
             allow write file \"enroll_bad.csv\" [pii]\n\
             allow export file \"enroll_bad.csv\" [pii]\n\
             allow release \"{digest}\" sink pub_file plan 7 \"suppression\" coarser [month] [pii]\n\
             allow release \"{digest}\" sink pub_stdout plan 7 \"suppression\" coarser [month] [pii]\n\
             allow release \"{digest}\" sink pub_file plan 8 \"shuffle\" [pii]\n\
             allow release \"{digest}\" sink pub_stdout plan 8 \"shuffle\" [pii]\n"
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

    let ledger_dir = dir.path.join("wf_c_ledger");
    fs::create_dir_all(&ledger_dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))?;
    }
    let ledger_path = ledger_dir.join("dana.ledger");
    let mut ok_cmd = Command::new(dana_bin());
    clean_env(&mut ok_cmd);
    let ok_out = ok_cmd
        .args([
            "run",
            "--allow-export",
            "--ledger",
            &ledger_path.to_string_lossy(),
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
