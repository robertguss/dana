#![forbid(unsafe_code)]

use crate::temp::TempDir;
use crate::{clean_dana_env, dana_bin};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::{
    PROTECTED_DRY_RUN_ACK, dry_run_with_config, dry_run_with_preview,
};
use dana_exec::runtime::{PreviewMode, RunConfig};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;

#[test]
fn dry_run_allow_preview_vs_strict_and_flag_restrictions() -> Result<(), String> {
    let dir = TempDir::new("allow_preview").map_err(|e| e.to_string())?;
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
    clean_dana_env(&mut strict_cmd);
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
    clean_dana_env(&mut preview_cmd);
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
    let mut rows = cnt.query();
    let row = rows
        .next_row()
        .map_err(|e| e.to_string())?
        .ok_or("expected count row")?;
    assert_eq!(
        row.column_int64(0),
        2,
        "dry-run --allow-preview must perform zero DB writes"
    );

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Store".into(), sq_path.to_string_lossy().into_owned());
    let sec_cfg = RunConfig {
        file: src_path,
        policy: parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?,
        lock: Some(parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?),
        root: Some(root),
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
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
        clean_dana_env(&mut c);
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
    Ok(())
}

#[test]
fn h4_dry_run_allow_preview_protects_secret_membership_order_and_columns()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h4_preview")?;
    let db_path = dir.join("h4.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE tbl_a (id BIGINT PRIMARY KEY NOT NULL, sec BIGINT NOT NULL, tag_col TEXT NOT NULL);\
         CREATE TABLE tbl_b (id BIGINT PRIMARY KEY NOT NULL, sec BIGINT NOT NULL, tag_col TEXT NOT NULL);\
         BEGIN;",
    )?;
    for i in 1..=60i64 {
        conn.execute_batch(&format!(
            "INSERT INTO tbl_a VALUES ({i}, {i}, 'tok_{i}');\
             INSERT INTO tbl_b VALUES ({i}, {}, 'tok_{i}');",
            61 - i
        ))?;
    }
    conn.execute_batch("COMMIT;")?;
    drop(conn);
    fs::write(dir.join("f.csv"), "id,sec\n1,10\n2,20\n")?;

    let lock = parse_lock(
        br#"database App sqlite
table "tbl_a" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
  tag_col: text [secret, trusted]
  key(.id)
}
table "tbl_b" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
  tag_col: text [secret, trusted]
  key(.id)
}
file "f.csv" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db App "tbl_a" [secret]
allow read db App "tbl_b" [secret]
allow read file "f.csv" [secret]
"#,
    )?;
    let db_bindings = BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]);

    let filt_job = dir.join("filt.dana");
    fs::write(
        &filt_job,
        r#"schema Row {
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}
source s = db(App, "tbl_a") as Row
pipeline p = s |> where(.sec > 30) |> select(.id)
sink out = stdout from p
"#,
    )?;
    let filt_out = dry_run_with_preview(
        &RunConfig {
            file: filt_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.path.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(filt_out.contains("[WITHHELD]"), "{filt_out}");
    assert!(
        !filt_out.contains("rows:"),
        "must not leak secret-filtered count: {filt_out}"
    );

    let file_sec_job = dir.join("file_sec.dana");
    fs::write(
        &file_sec_job,
        r#"schema Row { id: Int sec: Int [secret] }
source s = file("f.csv") as Row
sink out = stdout from s.ok
"#,
    )?;
    let file_sec_out = dry_run_with_preview(
        &RunConfig {
            file: file_sec_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.path.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(file_sec_out.contains("[WITHHELD]"), "{file_sec_out}");
    assert!(!file_sec_out.contains("rows:"), "{file_sec_out}");

    let sort_job_a = dir.join("sort_a.dana");
    let sort_job_b = dir.join("sort_b.dana");
    let sort_src = |tname: &str| {
        format!(
            r#"schema Row {{
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}}
source s = db(App, "{tname}") as Row
pipeline p = s |> sort(asc(.sec)) |> select(.id, .tag_col)
sink out = stdout from p
"#
        )
    };
    fs::write(&sort_job_a, sort_src("tbl_a"))?;
    fs::write(&sort_job_b, sort_src("tbl_b"))?;
    let sort_out_a = dry_run_with_preview(
        &RunConfig {
            file: sort_job_a,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.path.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        PreviewMode::AllowPreview,
    )?;
    let sort_out_b = dry_run_with_preview(
        &RunConfig {
            file: sort_job_b,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.path.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        PreviewMode::AllowPreview,
    )?;
    assert_eq!(
        sort_out_a, sort_out_b,
        "secret-sorted allow-preview must be invariant to secret order"
    );
    assert!(sort_out_a.contains("rows: 60"), "{sort_out_a}");
    assert!(sort_out_a.contains("[REDACTED:secret]"), "{sort_out_a}");
    assert!(
        !sort_out_a.contains("tok_"),
        "secret column leaked: {sort_out_a}"
    );

    let col_job = dir.join("col_sec.dana");
    fs::write(
        &col_job,
        r#"schema Row {
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}
source s = db(App, "tbl_a") as Row
sink out = stdout from s
"#,
    )?;
    let col_out = dry_run_with_preview(
        &RunConfig {
            file: col_job,
            policy,
            lock: Some(lock),
            root: Some(dir.path.clone()),
            db_bindings,
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(col_out.contains("rows: 60"), "{col_out}");
    assert!(
        col_out.contains("| 1 | [REDACTED:secret] | [REDACTED:secret] |"),
        "{col_out}"
    );
    assert!(!col_out.contains("tok_"), "{col_out}");
    Ok(())
}

#[test]
fn strict_preview_withholds_untrusted_destination_membership_diff() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("strict_untrusted_dst")?;
    let db_path = dir.join("store.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE src (id BIGINT PRIMARY KEY NOT NULL, note TEXT NOT NULL);\
         CREATE TABLE dst (id BIGINT PRIMARY KEY NOT NULL, note TEXT NOT NULL);\
         INSERT INTO src VALUES (1, 'v1');",
    )?;

    let lock = parse_lock(
        br#"database Store sqlite
table "dst" {
  row [untrusted]
  order []
  id: bigint []
  note: text [trusted]
  key(.id)
}
table "src" {
  row []
  order []
  id: bigint []
  note: text [trusted]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db Store "src" []
allow read db Store "dst" []
allow write db Store "dst" []
"#,
    )?;
    let job = dir.join("up.dana");
    fs::write(
        &job,
        "schema Row {\n  id: Int\n  note: Text\n  key(.id)\n}\n\
         source s = db(Store, \"src\") as Row\n\
         sink out = db_upsert(Store, \"dst\", key: .id, allows: []) from s\n",
    )?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: None,
        db_bindings: BTreeMap::from([("Store".into(), db_path.to_string_lossy().into_owned())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };

    let strict_empty = dry_run_with_config(&cfg)?;
    let human_empty = dry_run_with_preview(&cfg, PreviewMode::AllowPreview)?;
    assert!(
        strict_empty.contains("diff: [WITHHELD]\n"),
        "{strict_empty}"
    );
    assert!(!strict_empty.contains("inserts="), "{strict_empty}");
    assert!(
        human_empty.contains("diff: inserts=1 updates=0 unchanged=0"),
        "{human_empty}"
    );

    conn.execute_batch("INSERT INTO dst VALUES (1, 'v1');")?;
    let strict_present = dry_run_with_config(&cfg)?;
    let human_present = dry_run_with_preview(&cfg, PreviewMode::AllowPreview)?;
    assert_eq!(strict_empty, strict_present);
    assert!(
        human_present.contains("diff: inserts=0 updates=0 unchanged=1"),
        "{human_present}"
    );
    Ok(())
}
