#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::host::lock::{DbEngine, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Risk, ScalarTy, Trust};
use dana_exec::db::sqlite::SqliteUpsertTx;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{DurabilityConfig, RunConfig, run_with_config, run_with_config_opts};
use std::collections::BTreeMap;
use std::env;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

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
fn run_allow_export_returns_redacted_structured_operator_errors_vs_unapproved_fail_closed()
-> Result<(), String> {
    let dir = TempDir::new("operator_errors").map_err(|e| e.to_string())?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    let pg_src = "\
schema S { id: Int [pii] key(.id) }
source s = db(Store, \"t\") as S
sink out = stdout from s
";
    let pg_file = dir.join("pg.dana");
    fs::write(&pg_file, pg_src).map_err(|e| e.to_string())?;
    let pg_lock = parse_lock(
        b"database Store postgres\ntable \"t\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let pg_pol = parse_policy(b"allow read db Store \"t\" [pii]\n").map_err(|e| e.to_string())?;

    let mut dbs = BTreeMap::new();
    dbs.insert(
        "Store".into(),
        "postgres://admin:SuperSecretPgPass123@127.0.0.1:1/prod?sslmode=disable".into(),
    );
    let base_cfg = RunConfig {
        file: pg_file,
        policy: pg_pol,
        lock: Some(pg_lock),
        root: None,
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };

    let unapproved_err = run_with_config(&base_cfg)
        .err()
        .ok_or("expected unapproved denial")?;
    assert!(unapproved_err.contains("export denied"), "{unapproved_err}");
    assert!(!unapproved_err.contains("SuperSecretPgPass123"));

    let pg_ledger_dir = dir.join("pg_op_ledger");
    fs::create_dir_all(&pg_ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(&pg_ledger_dir, fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let mut approved_cfg = base_cfg;
    approved_cfg.allow_export = true;
    approved_cfg.durability.ledger = Some(pg_ledger_dir.join("dana.ledger"));
    let op_err = run_with_config(&approved_cfg)
        .err()
        .ok_or("expected operator connect failure")?;
    assert!(op_err.contains("stage=exec"), "{op_err}");
    assert!(
        !op_err.contains("SuperSecretPgPass123"),
        "credential leaked: {op_err}"
    );
    assert!(
        !op_err.contains("protected transcript withheld"),
        "operator error should not be swallowed: {op_err}"
    );

    let mut bad_uri_cfg = approved_cfg;
    bad_uri_cfg.db_bindings.insert(
        "Store".into(),
        "postgres://admin:SuperSecretPgPass123@127.0.0.1:5432/prod?badparam=1".into(),
    );
    let preflight_err = run_with_config(&bad_uri_cfg)
        .err()
        .ok_or("expected preflight URI failure")?;
    assert!(preflight_err.contains("stage=preflight"), "{preflight_err}");
    assert!(
        !preflight_err.contains("SuperSecretPgPass123"),
        "credential leaked: {preflight_err}"
    );

    let div_src = "\
schema S {
  id: Int [pii]
  secret_note: Text [pii]
}
source s = file(\"in.csv\") as S
pipeline p = s.ok |> derive(q: 100 / .id)
sink out = file(\"out.csv\", private: true, sanitize_formulas: true, allows: [pii]) from p
";
    let div_file = dir.join("div.dana");
    fs::write(&div_file, div_src).map_err(|e| e.to_string())?;
    fs::write(
        root.join("in.csv"),
        "id,secret_note\n0,RAW_CELL_VALUE_XYZ\n",
    )
    .map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).map_err(|e| e.to_string())?;
    let div_lock = parse_lock(
        b"file \"in.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  secret_note: text [pii, trusted]\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let div_pol = parse_policy(
        b"allow read file \"in.csv\" [pii]\nallow write file \"out.csv\" [pii]\nallow export file \"out.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let div_ledger_dir = dir.join("div_ledger");
    fs::create_dir_all(&div_ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(&div_ledger_dir, fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let div_cfg = RunConfig {
        file: div_file,
        policy: div_pol,
        lock: Some(div_lock),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(div_ledger_dir.join("dana.ledger")),
            ..DurabilityConfig::default()
        },
    };
    let exec_err = run_with_config(&div_cfg)
        .err()
        .ok_or("expected division by zero error")?;
    assert!(
        exec_err.contains("stage=exec") && exec_err.contains("code=arithmetic"),
        "{exec_err}"
    );
    assert!(
        !exec_err.contains("RAW_CELL_VALUE_XYZ"),
        "raw cell value leaked: {exec_err}"
    );
    assert!(Path::new(&dir.path).exists());
    Ok(())
}

#[test]
fn operator_error_scrubs_loaded_literal_secrets_from_secret_file_and_env() -> Result<(), String> {
    let dir = TempDir::new("op_secret_scrub").map_err(|e| e.to_string())?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    let file_secret = "SuperSecretFileVal99XYZ";
    let env_secret = "EnvSecretLiteral8899ABC";
    let secret_path = dir.join("hmac.key");
    fs::write(&secret_path, file_secret).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(&secret_path, fs::Permissions::from_mode(0o600))
        .map_err(|e| e.to_string())?;

    let missing_file = format!("missing_{file_secret}_{env_secret}.csv");
    let dana_src = format!(
        "schema S {{\n  id: Int [pii]\n  key(.id)\n}}\n\
         source s = file(\"{missing_file}\") as S\n\
         sink out = stdout from s.ok\n"
    );
    let lock_txt = format!(
        "file \"{missing_file}\" {{\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}}\n"
    );
    let pol_txt = format!("allow read file \"{missing_file}\" [pii]\n");

    let src_path = dir.join("job.dana");
    let lock_path = dir.join("schema.lock");
    let pol_path = dir.join("dana.policy");
    fs::write(&src_path, &dana_src).map_err(|e| e.to_string())?;
    fs::write(&lock_path, &lock_txt).map_err(|e| e.to_string())?;
    fs::write(&pol_path, &pol_txt).map_err(|e| e.to_string())?;

    let ledger_dir = dir.join("op_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let ledger_path = ledger_dir.join("dana.ledger");
    let mut cmd = Command::new(dana_bin());
    clean_env(&mut cmd);
    cmd.env("DANA_SECRET_EXTRA", env_secret);
    let out = cmd
        .args(["run", "--allow-export", "--ledger"])
        .arg(&ledger_path)
        .arg("--policy")
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg("--root")
        .arg(&root)
        .arg("--secret-file")
        .arg(format!("hmac_key={}", secret_path.display()))
        .arg(&src_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains(file_secret),
        "secret-file literal leaked in operator error: {stderr}"
    );
    assert!(
        !stderr.contains(env_secret),
        "DANA_SECRET_* literal leaked in operator error: {stderr}"
    );
    assert!(
        stderr.contains("[REDACTED:secret]"),
        "expected [REDACTED:secret] in operator error: {stderr}"
    );

    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let policy = parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?;
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(lock),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files,
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger_path),
            ..DurabilityConfig::default()
        },
    };
    let err_msg = run_with_config(&cfg)
        .err()
        .ok_or("missing source file must fail")?;
    assert!(!err_msg.contains(file_secret), "{err_msg}");
    assert!(err_msg.contains("[REDACTED:secret]"), "{err_msg}");
    Ok(())
}

#[test]
fn c6_sqlite_errors_strip_raw_cell_values_and_trigger_errmsg() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("c6_sqlite")?;
    let db_path = dir.join("secret.sqlite");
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

    let bool_job = dir.join("bool.dana");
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
            max_memory_bytes: None,
            durability: Default::default(),
        },
        false,
    )
    .err()
    .ok_or("Bool decode of 987654321 must fail")?;
    assert!(
        !bool_err.contains("987654321"),
        "leaked cell value: {bool_err}"
    );
    assert!(bool_err.contains("expected 0/1 for Bool"), "{bool_err}");

    let flt_job = dir.join("flt.dana");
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
            max_memory_bytes: None,
            durability: Default::default(),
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

    let trig_job = dir.join("trig.dana");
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
            max_memory_bytes: None,
            durability: Default::default(),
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
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[],
            &["id".into()]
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
