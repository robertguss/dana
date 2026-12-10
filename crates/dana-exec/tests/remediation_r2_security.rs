#![forbid(unsafe_code)]

use dana_core::host::lock::{DbEngine, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Risk, ScalarTy, Trust};
use dana_exec::db::sqlite::SqliteUpsertTx;
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::dry_run_with_preview;
use dana_exec::runtime::{PreviewMode, RunConfig, run_with_config_opts};
use dana_exec::vm::fixtures::run_tests;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dana_r2_sec_{tag}_{}_{id}",
            std::process::id()
        ));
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

fn test_field(name: &str, base: Base) -> Field {
    Field {
        name: name.to_owned(),
        ty: ScalarTy::required(base),
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    }
}

#[test]
fn c6_sqlite_errors_strip_raw_cell_values_and_trigger_errmsg() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("c6_sqlite")?;
    let db_path = dir.0.join("secret.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE bool_tbl (id BIGINT PRIMARY KEY NOT NULL, flag BOOLEAN NOT NULL);\
         INSERT INTO bool_tbl VALUES (1, 987654321);\
         CREATE TABLE flt_tbl (id BIGINT PRIMARY KEY NOT NULL, score INT_DOUBLE NOT NULL);\
         INSERT INTO flt_tbl VALUES (1, 9007199254740993);\
         CREATE TABLE src_tbl (id BIGINT PRIMARY KEY NOT NULL, val BIGINT NOT NULL);\
         INSERT INTO src_tbl VALUES (1, 42);\
         CREATE TABLE dst_tbl (id BIGINT PRIMARY KEY NOT NULL, val BIGINT NOT NULL);\
         CREATE TRIGGER deny_ins BEFORE INSERT ON dst_tbl BEGIN \
           SELECT RAISE(ABORT, 'SECRET_TRIGGER_TEXT'); \
         END;",
    )?;
    drop(conn);

    let lock = parse_lock(
        br#"database App sqlite
table "bool_tbl" {
  row []
  order []
  id: bigint []
  flag: boolean []
  key(.id)
}
table "dst_tbl" {
  row []
  order []
  id: bigint []
  val: bigint []
  key(.id)
}
table "flt_tbl" {
  row []
  order []
  id: bigint []
  score: double []
  key(.id)
}
table "src_tbl" {
  row []
  order []
  id: bigint []
  val: bigint []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db App "bool_tbl" []
allow read db App "flt_tbl" []
allow read db App "src_tbl" []
allow write db App "dst_tbl" []
"#,
    )?;

    let bool_job = dir.0.join("bool.dana");
    fs::write(
        &bool_job,
        r#"schema Row { id: Int flag: Bool key(.id) }
source s = db(App, "bool_tbl") as Row
sink out = stdout from s
"#,
    )?;
    let bool_err = run_with_config_opts(
        &RunConfig {
            file: bool_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("Bool decode of 987654321 must fail")?;
    assert!(!bool_err.contains("987654321"), "leaked cell value: {bool_err}");
    assert!(bool_err.contains("expected 0/1 for Bool"), "{bool_err}");

    let flt_job = dir.0.join("flt.dana");
    fs::write(
        &flt_job,
        r#"schema Row { id: Int score: Float key(.id) }
source s = db(App, "flt_tbl") as Row
sink out = stdout from s
"#,
    )?;
    let flt_err = run_with_config_opts(
        &RunConfig {
            file: flt_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("Float decode of 9007199254740993 must fail")?;
    assert!(
        !flt_err.contains("9007199254740993"),
        "leaked integer cell value: {flt_err}"
    );
    assert!(flt_err.contains("not exact in binary64"), "{flt_err}");

    let trig_job = dir.0.join("trig.dana");
    fs::write(
        &trig_job,
        r#"schema Row { id: Int val: Int key(.id) }
source s = db(App, "src_tbl") as Row
sink out = db_upsert(App, "dst_tbl", key: .id, allows: []) from s
"#,
    )?;
    let trig_err = run_with_config_opts(
        &RunConfig {
            file: trig_job,
            policy,
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("SQLite trigger RAISE(ABORT, ...) must fail")?;
    assert!(
        !trig_err.contains("SECRET_TRIGGER_TEXT"),
        "leaked sqlite3_errmsg trigger text: {trig_err}"
    );
    assert!(trig_err.contains("code "), "{trig_err}");

    let entry_lock = lock
        .lookup_db("App", "dst_tbl")
        .ok_or("missing dst_tbl lock")?;
    let f_id = test_field("id", Base::Int);
    let f_val = test_field("val", Base::Int);
    let f_ghost = test_field("ghost", Base::Int);

    assert!(
        SqliteUpsertTx::begin(&db_path, DbEngine::Sqlite, "dst_tbl", entry_lock, &[], &["id".into()])
            .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_val.clone()],
            &[],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_id.clone()],
            &["id".into()],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_val.clone()],
            &["id".into(), "id".into()],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id, f_ghost],
            &["id".into()],
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn h4_dry_run_allow_preview_protects_secret_membership_order_and_columns()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h4_preview")?;
    let db_path = dir.0.join("h4.sqlite");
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
    fs::write(dir.0.join("f.csv"), "id,sec\n1,10\n2,20\n")?;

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

    let filt_job = dir.0.join("filt.dana");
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
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(filt_out.contains("[WITHHELD]"), "{filt_out}");
    assert!(
        !filt_out.contains("rows:"),
        "must not leak secret-filtered count: {filt_out}"
    );

    let file_sec_job = dir.0.join("file_sec.dana");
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
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(file_sec_out.contains("[WITHHELD]"), "{file_sec_out}");
    assert!(!file_sec_out.contains("rows:"), "{file_sec_out}");

    let sort_job_a = dir.0.join("sort_a.dana");
    let sort_job_b = dir.0.join("sort_b.dana");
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
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    let sort_out_b = dry_run_with_preview(
        &RunConfig {
            file: sort_job_b,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert_eq!(
        sort_out_a, sort_out_b,
        "secret-sorted allow-preview must be invariant to secret order"
    );
    assert!(sort_out_a.contains("rows: 60"), "{sort_out_a}");
    assert!(sort_out_a.contains("[REDACTED:secret]"), "{sort_out_a}");
    assert!(!sort_out_a.contains("tok_"), "secret column leaked: {sort_out_a}");

    let col_job = dir.0.join("col_sec.dana");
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
            root: Some(dir.0.clone()),
            db_bindings,
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(col_out.contains("rows: 60"), "{col_out}");
    assert!(col_out.contains("| 1 | [REDACTED:secret] | [REDACTED:secret] |"), "{col_out}");
    assert!(!col_out.contains("tok_"), "{col_out}");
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
    assert!(detail.contains("...\""), "huge cell must truncate with ellipsis: {detail}");
    assert!(
        detail.len() <= 32 * 1024,
        "diff output exceeded 32 KiB: {} bytes",
        detail.len()
    );
    Ok(())
}
