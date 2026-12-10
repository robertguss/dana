#![forbid(unsafe_code)]

use dana_core::host::lock::{DbEngine, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Risk, ScalarTy, Trust};
use dana_exec::db::sqlite::SqliteUpsertTx;
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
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
