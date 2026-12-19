#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::host::lock::parse_lock;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::runtime::schema_sync::{SchemaSyncConfig, run_schema_sync};
use std::collections::BTreeMap;
use std::error::Error;

#[test]
fn h8_schema_sync_sqlite_person_id_survives_retype_and_rejects_nullable()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h8_sync")?;
    let db_retype = dir.join("retype.sqlite");
    let conn1 = SqliteConn::open_nofollow(
        db_retype.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn1
        .execute_batch("CREATE TABLE users (pid TEXT PRIMARY KEY NOT NULL, name TEXT NOT NULL);")?;
    drop(conn1);

    let prev_lock = parse_lock(
        br#"database App sqlite
table "users" {
  row [pii]
  order []
  pid: bigint [pii, person_id]
  name: text [trusted]
  key(.pid)
}
"#,
    )?;
    let synced_txt = run_schema_sync(&SchemaSyncConfig {
        db_bindings: BTreeMap::from([("App".into(), db_retype.to_string_lossy().into_owned())]),
        existing_lock: Some(prev_lock.clone()),
        policy: None,
        pg_schemas: vec![],
        ..Default::default()
    })?;
    let synced_lock = parse_lock(synced_txt.as_bytes())?;
    let pid_col = synced_lock
        .lookup_db("App", "users")
        .and_then(|e| e.col("pid"))
        .ok_or("missing pid col")?;
    assert!(
        pid_col.person_id,
        "person_id must survive bigint -> text: {synced_txt}"
    );

    let db_nullable = dir.join("nullable.sqlite");
    let conn2 = SqliteConn::open_nofollow(
        db_nullable.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn2.execute_batch("CREATE TABLE users (pid BIGINT, name TEXT NOT NULL);")?;
    drop(conn2);
    let err = run_schema_sync(&SchemaSyncConfig {
        db_bindings: BTreeMap::from([("App".into(), db_nullable.to_string_lossy().into_owned())]),
        existing_lock: Some(prev_lock),
        policy: None,
        pg_schemas: vec![],
        ..Default::default()
    })
    .err()
    .ok_or("person_id turning nullable must fail schema-sync explicitly")?;
    assert!(err.contains("person_id"), "{err}");
    Ok(())
}
