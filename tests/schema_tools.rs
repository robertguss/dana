#![forbid(unsafe_code)]

mod common;

use common::EphemeralPostgres;
use dana::db::parse_postgres_uri;
use dana::db::postgres::PostgresClient;
use dana::ffi::{SqliteConn, SqliteOpenMode};
use dana::host::lock::parse_lock;
use dana::host::lock_fmt::format_lock;
use dana::host::policy::parse_policy;
use dana::runtime::explain::explain_source;
use dana::runtime::infer_schema::{InferSchemaConfig, InferTarget, run_infer_schema};
use dana::runtime::schema_sync::{SchemaSyncConfig, run_schema_sync};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn schema_sync_sqlite_and_postgres_preserves_floors_rejects_ambiguous_and_never_writes_files()
-> Result<(), Box<dyn std::error::Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let dir = std::env::temp_dir().join(format!("dana-tools-sync-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let dir = fs::canonicalize(&dir)?;

    let sq_path = dir.join("sync.sqlite");
    let sq = SqliteConn::open_nofollow(
        sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    sq.execute_batch(
        "CREATE TABLE accounts (\
            acct_id BIGINT PRIMARY KEY NOT NULL,\
            email TEXT NOT NULL,\
            balance TEXT NOT NULL,\
            active BOOLEAN NOT NULL,\
            note TEXT\
        );\
        CREATE UNIQUE INDEX idx_email ON accounts (email);",
    )?;

    let existing_lock_txt = r#"database Local sqlite
table "accounts" {
  row [financial, pii]
  order [pii]
  acct_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  balance: numeric [financial]
  active: boolean []
  note: text? [trusted]
  key(.acct_id)
}

file "expenses.csv" {
  row []
  order []
  Category: text [trusted]
  Amount: numeric []
}
"#;
    let lock_file = dir.join("schema.lock");
    fs::write(&lock_file, existing_lock_txt)?;

    let out = Command::new(dana_bin())
        .args([
            "schema-sync",
            "--db",
            &format!("Local={}", sq_path.display()),
            "--lock",
            lock_file.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(
        out.status.success(),
        "schema-sync sqlite failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proposed = String::from_utf8(out.stdout)?;
    assert_eq!(fs::read_to_string(&lock_file)?, existing_lock_txt);

    let reparsed = parse_lock(proposed.as_bytes())?;
    assert_eq!(format_lock(&reparsed), proposed);
    let entry = reparsed
        .lookup_db("Local", "accounts")
        .ok_or("missing accounts")?;
    assert_eq!(entry.row, vec!["financial", "pii"]);
    assert_eq!(entry.order, vec!["pii"]);
    assert!(entry.col("acct_id").is_some_and(|c| c.person_id));
    assert_eq!(
        entry.col("balance").map(|c| c.native_type),
        Some(dana::host::lock::NativeType::Numeric)
    );
    assert_eq!(
        entry.col("balance").map(|c| c.tags.clone()),
        Some(vec!["financial".to_owned()])
    );
    assert!(reparsed.lookup_file("expenses.csv").is_some());
    assert!(entry.keys.contains(&vec!["email".to_owned()]));

    let bad_sq_path = dir.join("ambig.sqlite");
    let bad_sq = SqliteConn::open_nofollow(
        bad_sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    bad_sq.execute_batch(
        "CREATE TABLE bad (id INTEGER PRIMARY KEY NOT NULL, amt NUMERIC NOT NULL);",
    )?;
    let mut bad_dbs = BTreeMap::new();
    bad_dbs.insert("Bad".to_owned(), bad_sq_path.to_string_lossy().into_owned());
    let bad_res = run_schema_sync(&SchemaSyncConfig {
        db_bindings: bad_dbs,
        existing_lock: None,
        policy: None,
        pg_schemas: vec![],
    });
    assert!(bad_res.is_err());

    let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&pg_uri)?;
    pgc.execute(
        "CREATE TABLE students (\
            student_id BIGINT PRIMARY KEY NOT NULL,\
            email TEXT NOT NULL,\
            tuition NUMERIC NOT NULL,\
            born DATE NOT NULL,\
            updated TIMESTAMPTZ NOT NULL\
        )",
        &[],
    )?;
    let existing_pg_lock = parse_lock(
        br#"database Seminary postgres
table "students" {
  row [ferpa, pii]
  order [ferpa, pii]
  student_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  tuition: numeric [financial]
  born: date [pii]
  updated: timestamptz []
  key(.student_id)
}
"#,
    )?;
    let mut pg_dbs = BTreeMap::new();
    pg_dbs.insert("Seminary".to_owned(), pg.uri_verify_full());
    let pg_proposed = run_schema_sync(&SchemaSyncConfig {
        db_bindings: pg_dbs,
        existing_lock: Some(existing_pg_lock.clone()),
        policy: None,
        pg_schemas: vec!["public".to_owned()],
    })?;
    let pg_reparsed = parse_lock(pg_proposed.as_bytes())?;
    assert_eq!(pg_reparsed, existing_pg_lock);

    pgc.execute(
        "CREATE TABLE bad_pg (id BIGINT PRIMARY KEY NOT NULL, blob_json JSONB NOT NULL)",
        &[],
    )?;
    let mut bad_pg_dbs = BTreeMap::new();
    bad_pg_dbs.insert("Seminary".to_owned(), pg.uri_verify_full());
    let bad_pg_res = run_schema_sync(&SchemaSyncConfig {
        db_bindings: bad_pg_dbs,
        existing_lock: None,
        policy: None,
        pg_schemas: vec!["public".to_owned()],
    });
    assert!(bad_pg_res.is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn infer_schema_uses_metadata_only_checks_auth_and_preserves_floors()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Seminary postgres
table "students" {
  row [ferpa, pii]
  order [ferpa, pii]
  student_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  "Gross Pay": numeric? [financial]
  key(.student_id)
}

file "never_exists_on_disk.csv" {
  row []
  order []
  Category: text [trusted]
  Amount: numeric []
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db Seminary "students" [ferpa, financial, pii]
allow read file "never_exists_on_disk.csv" []
"#,
    )?;

    let schema_db = run_infer_schema(&InferSchemaConfig {
        lock: lock.clone(),
        policy: policy.clone(),
        target: InferTarget::Db {
            conn: "Seminary".to_owned(),
            table: "students".to_owned(),
        },
        schema_name: Some("Student".to_owned()),
    })?;
    assert!(schema_db.contains("schema Student {"));
    assert!(schema_db.contains("student_id: Int [pii]"));
    assert!(schema_db.contains("email: Text [pii, untrusted]"));
    assert!(schema_db.contains("gross_pay: Decimal? from \"Gross Pay\" [financial]"));
    assert!(schema_db.contains("key(.student_id)"));

    let schema_file = run_infer_schema(&InferSchemaConfig {
        lock: lock.clone(),
        policy: policy.clone(),
        target: InferTarget::File("never_exists_on_disk.csv".to_owned()),
        schema_name: None,
    })?;
    assert!(schema_file.contains("Category: Text"));
    assert!(!schema_file.contains("untrusted"));

    let narrow_policy = parse_policy(br#"allow read db Seminary "students" [pii]"#)?;
    let denied = run_infer_schema(&InferSchemaConfig {
        lock,
        policy: narrow_policy,
        target: InferTarget::Db {
            conn: "Seminary".to_owned(),
            table: "students".to_owned(),
        },
        schema_name: None,
    });
    assert!(denied.is_err());

    Ok(())
}

#[test]
fn explain_reports_pushdown_plans_fallbacks_releases_and_zero_literal_values()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Store postgres
table "orders" {
  row [financial]
  order [financial]
  id: bigint [pii, person_id]
  region: text [trusted]
  amt: bigint [financial]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db Store "orders" [financial, pii]
allow write file "out.parquet" [financial, pii]
allow export file "out.parquet" [financial, pii]
"#,
    )?;

    let dana_src = r#"schema Order {
  id: Int [pii]
  region: Text
  amt: Int [financial]
  key(.id)
}
source orders = db(Store, "orders") as Order
pipeline windowed = orders
  |> where(.region == "SECRET_FILTER_LITERAL_XYZ")
  |> window(partition_by: [.region], order_by: [asc(.id)], rsum: running_sum(.amt), rm: rolling_mean(.amt, 3))
  |> redact(.id)
sink out = file("out.parquet", private: true, allows: [financial, pii]) from windowed
"#;

    let explained = explain_source(dana_src.as_bytes(), &policy, Some(&lock))?;
    assert!(explained.contains("digest:"));
    assert!(explained.contains("outcome: [financial,pii]:trusted (protected)"));
    assert!(explained.contains("sql-pushdown("));
    assert!(explained.contains("sql_pushdown_groups:"));
    assert!(explained.contains("ROWS BETWEEN 2 PRECEDING AND CURRENT ROW"));
    assert!(explained.contains("bound_params=1"));
    assert!(explained.contains("vm(redact executes in columnar VM)"));
    assert!(explained.contains("releases:"));
    assert!(explained.contains("redact"));
    assert!(explained.contains("export_gate=required"));
    assert!(!explained.contains("SECRET_FILTER_LITERAL_XYZ"));

    let dir = std::env::temp_dir().join(format!("dana-tools-exp-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let src_path = dir.join("job.dana");
    fs::write(&src_path, dana_src)?;
    let bad_flag = Command::new(dana_bin())
        .args([
            "explain",
            "--allow-export",
            src_path.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(!bad_flag.status.success());
    let _ = fs::remove_dir_all(&dir);

    Ok(())
}
