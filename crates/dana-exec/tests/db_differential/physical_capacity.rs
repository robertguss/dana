#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::helpers::temp_dir;
use dana_core::frontend::check_source;
use dana_core::host::{lock::parse_lock, lock_fmt::format_lock, policy::parse_policy};
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust};
use dana_exec::db::postgres::upsert::PostgresUpsertTx;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::{SqlParam, parse_postgres_uri, postgres::PostgresClient};
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use dana_exec::vm::batch::BatchBuilder;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;

#[test]
fn postgres_capacity_is_locked_and_verified_before_writing() -> Result<(), Box<dyn Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut readback = PostgresClient::connect(&uri)?;
    for (table, sql_type, lock_type, base, payload, supported) in [
        (
            "limited_decimal",
            "numeric(12,4)",
            "numeric(12,4)",
            Base::Decimal,
            Payload::Decimal(123_456_789_012_345_678),
            false,
        ),
        (
            "limited_stamp",
            "timestamptz(3)",
            "timestamptz(3)",
            Base::Timestamp,
            Payload::Timestamp(1_800_000_000_123_456),
            false,
        ),
        (
            "limited_float",
            "real",
            "real",
            Base::Float,
            Payload::Float(1.000_000_01_f64.to_bits()),
            false,
        ),
        (
            "wide_decimal",
            "numeric(39,18)",
            "numeric(39,18)",
            Base::Decimal,
            Payload::Decimal(123_456_789_012_345_678),
            true,
        ),
        (
            "wide_stamp",
            "timestamptz(6)",
            "timestamptz(6)",
            Base::Timestamp,
            Payload::Timestamp(1_800_000_000_123_456),
            true,
        ),
        (
            "wide_float",
            "double precision",
            "double",
            Base::Float,
            Payload::Float(1.000_000_01_f64.to_bits()),
            true,
        ),
        (
            "limited_uuid",
            "uuid",
            "uuid",
            Base::Text,
            Payload::Text("01234567-89ab-cdef-0123-456789abcdef".into()),
            false,
        ),
        (
            "limited_naive_stamp",
            "timestamp(3)",
            "timestamp(3)",
            Base::Timestamp,
            Payload::Timestamp(1_800_000_000_123_456),
            false,
        ),
        (
            "wide_naive_stamp",
            "timestamp",
            "timestamp",
            Base::Timestamp,
            Payload::Timestamp(1_800_000_000_123_456),
            true,
        ),
        (
            "wide_naive_stamp6",
            "timestamp(6)",
            "timestamp(6)",
            Base::Timestamp,
            Payload::Timestamp(1_800_000_000_123_456),
            true,
        ),
    ] {
        readback.execute(
            &format!("CREATE TABLE {table} (id bigint PRIMARY KEY, value {sql_type} NOT NULL)"),
            &[],
        )?;
        let lock = parse_lock(
            format!("database Store postgres\ntable \"{table}\" {{\n  row []\n  order []\n  id: bigint []\n  value: {lock_type} []\n  key(.id)\n}}\n").as_bytes()
        )?;
        assert_eq!(parse_lock(format_lock(&lock).as_bytes())?, lock);
        let entry = lock.lookup_db("Store", table).ok_or("test table missing")?;
        let catalog = readback.introspect_tables(&[])?;
        let catalog_entry = catalog
            .iter()
            .find(|entry| entry.qualified_name == table)
            .ok_or("table missing from catalog")?;
        assert_eq!(
            catalog_entry.columns[1].native_type,
            Some(entry.columns[1].native_type)
        );
        readback.verify_table_lock(table, entry)?;

        let fields: Vec<_> = entry
            .columns
            .iter()
            .map(|col| Field {
                name: col.name.clone(),
                ty: ScalarTy {
                    base: col.base,
                    nullable: false,
                },
                label: Label {
                    tags: Vec::new(),
                    trust: Trust::Trusted,
                },
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: Vec::new(),
                },
                generation: Gen::Raw,
            })
            .collect();
        let keys = vec!["id".into()];
        let tx = PostgresUpsertTx::begin(&uri, table, entry, &fields, &keys);
        if supported {
            let mut tx = tx?;
            let mut builder = BatchBuilder::new(
                vec![
                    ScalarTy::required(Base::Int),
                    ScalarTy {
                        base,
                        nullable: false,
                    },
                ],
                1,
            );
            builder.push_payloads(&[Payload::Int(1), payload.clone()]);
            tx.write_batch(&builder.flush().ok_or("missing test batch")?)?;
            tx.commit()?;
            let param = match payload {
                Payload::Decimal(value) => SqlParam::Decimal(value),
                Payload::Timestamp(value) => SqlParam::Timestamp(value),
                Payload::Float(value) => SqlParam::Float(value),
                _ => return Err("unexpected test value type".into()),
            };
            let mut matched = false;
            readback.query_rows_text(
                &format!("SELECT value = $1 FROM {table} WHERE id = 1"),
                &[param],
                |_, cells| {
                    matched = cells[0] == Some(b"t");
                    Ok(())
                },
            )?;
            assert!(matched, "{table} did not round-trip its value");
        } else {
            assert!(
                matches!(tx, Err(err) if err.contains("cannot store the full Dana value domain"))
            );
            let mut count = None;
            readback.query_rows_text(
                &format!("SELECT count(*) FROM {table}"),
                &[],
                |_, cells| {
                    count = cells[0].map(|text| text.to_vec());
                    Ok(())
                },
            )?;
            assert_eq!(count.as_deref(), Some(b"0".as_slice()));
        }
    }
    Ok(())
}

#[test]
fn sqlite_colliding_sinks_are_rejected_before_writes() -> Result<(), Box<dyn Error>> {
    let dir = temp_dir("sqlite_sink_collision")?;
    let db = dir.join("store.sqlite");
    let conn = SqliteConn::open_nofollow(
        db.to_str().ok_or("non-UTF-8 path")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE src (id INTEGER NOT NULL PRIMARY KEY);
         CREATE TABLE dest (id INTEGER NOT NULL PRIMARY KEY);
         CREATE TABLE other (id INTEGER NOT NULL PRIMARY KEY);
         INSERT INTO src VALUES (1);",
    )?;
    let lock = parse_lock(
        br#"database Alias sqlite
table "other" {
  row []
  order []
  id: bigint []
  key(.id)
}
database Store sqlite
table "dest" {
  row []
  order []
  id: bigint []
  key(.id)
}
table "src" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db Store "src" []
allow write db Store "dest" []
allow write db Alias "other" []
"#,
    )?;
    let source = br#"schema Item { id: Int key(.id) }
source s = db(Store, "src") as Item
sink one = db_upsert(Store, "dest", key: .id, allows: []) from s
"#;
    let file = dir.join("copy.dana");
    let mut both_sinks = source.to_vec();
    both_sinks.extend_from_slice(
        b"sink two = db_upsert(Alias, \"other\", key: .id, allows: []) from s\n",
    );
    fs::write(&file, both_sinks)?;
    let path = db.to_string_lossy().to_string();
    let config = RunConfig {
        file: file.clone(),
        policy,
        lock: Some(lock),
        root: None,
        db_bindings: BTreeMap::from([("Store".into(), path.clone()), ("Alias".into(), path)]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    assert!(matches!(run_with_config(&config), Err(e) if e.contains("same SQLite database")));
    let count = |name| -> Result<i64, Box<dyn Error>> {
        let mut stmt = conn.prepare(&format!("SELECT COUNT(*) FROM {name}"))?;
        let mut rows = stmt.query();
        let row = rows.next_row()?.ok_or("expected count row")?;
        Ok(row.column_int64(0))
    };
    assert_eq!(count("dest")?, 0);
    assert_eq!(count("other")?, 0);
    fs::write(&file, source)?;
    run_with_config(&config)?;
    assert_eq!(count("dest")?, 1);
    assert_eq!(count("other")?, 0);
    fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn postgres_read_timeout_cancels_the_server_query() -> Result<(), Box<dyn Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let mut timed_uri = pg.uri_verify_full();
    timed_uri.push_str("&io_timeout=1");
    let mut client = PostgresClient::connect(&parse_postgres_uri(&timed_uri)?)?;
    let mut pid = None;
    client.query_rows_text("SELECT pg_backend_pid()", &[], |_, cells| {
        pid = cells[0]
            .and_then(|raw| std::str::from_utf8(raw).ok())
            .and_then(|text| text.parse::<i64>().ok());
        Ok(())
    })?;
    let pid = pid.ok_or("missing client PID")?;
    let mut observer = PostgresClient::connect(&parse_postgres_uri(&pg.uri_verify_full())?)?;
    let result = client.execute("SELECT pg_sleep(8)", &[]);
    assert!(
        matches!(&result, Err(e) if e.contains("SQLSTATE 57014") || e.contains("PostgreSQL read failed")),
        "expected PostgreSQL timeout cancellation error, got {result:?}"
    );
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
    loop {
        let mut active = false;
        observer.query_rows_text(
            "SELECT EXISTS (SELECT FROM pg_stat_activity WHERE pid = $1 AND state = 'active')",
            &[SqlParam::Int(pid)],
            |_, cells| {
                active = cells[0] == Some(b"t");
                Ok(())
            },
        )?;
        if !active {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "server query is still active"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    Ok(())
}

#[test]
fn sqlite_non_strict_invalid_cell_fails_under_both_planner_modes() -> Result<(), Box<dyn Error>> {
    let dir = temp_dir("sqlite_nonstrict_admit")?;
    let db_path = dir.join("nonstrict.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE items (id INTEGER PRIMARY KEY NOT NULL, v INTEGER NOT NULL);\
         INSERT INTO items VALUES (1, 'bad');",
    )?;
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"items\" {\n\
            row []\n\
            order []\n\
            id: bigint []\n\
            v: bigint []\n\
            key(.id)\n\
          }\n",
    )?;
    let policy = parse_policy(b"allow read db Store \"items\" []\n")?;
    let job = dir.join("cnt.dana");
    fs::write(
        &job,
        "schema Item { id: Int v: Int key(.id) }\n\
         source s = db(Store, \"items\") as Item\n\
         pipeline p = s |> summarize(n: count())\n\
         sink out = stdout from p\n",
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
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let pushed_err = run_with_config_opts(&cfg, true)
        .err()
        .ok_or("pushed COUNT(*) must reject non-INTEGER value")?;
    let vm_err = run_with_config_opts(&cfg, false)
        .err()
        .ok_or("VM COUNT(*) must reject non-INTEGER value")?;
    assert!(pushed_err.contains("expected INTEGER"), "{pushed_err}");
    assert!(vm_err.contains("expected INTEGER"), "{vm_err}");
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn sqlite_large_same_db_rollback_journal_upsert_does_not_deadlock() -> Result<(), Box<dyn Error>> {
    let dir = temp_dir("sqlite_large_same_db")?;
    let db_path = dir.join("large.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "PRAGMA journal_mode=DELETE;\
         CREATE TABLE src (id INTEGER PRIMARY KEY NOT NULL, payload TEXT NOT NULL);\
         CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, payload TEXT NOT NULL);",
    )?;
    let big = "x".repeat(1024);
    conn.execute_batch("BEGIN")?;
    {
        let mut ins = conn.prepare("INSERT INTO src (id, payload) VALUES (?1, ?2)")?;
        for id in 1..=3_600i64 {
            ins.clear_bindings();
            ins.bind_int64(1, id)?;
            ins.bind_text(2, &big)?;
            ins.execute()?;
        }
    }
    conn.execute_batch("COMMIT")?;

    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"dst\" {\n\
            row []\n\
            order []\n\
            id: bigint []\n\
            payload: text [trusted]\n\
            key(.id)\n\
          }\n\
          table \"src\" {\n\
            row []\n\
            order []\n\
            id: bigint []\n\
            payload: text [trusted]\n\
            key(.id)\n\
          }\n",
    )?;
    let policy = parse_policy(
        b"allow read db Store \"src\" []\n\
          allow write db Store \"dst\" []\n",
    )?;
    let job = dir.join("copy.dana");
    fs::write(
        &job,
        "schema Row { id: Int payload: Text key(.id) }\n\
         source s = db(Store, \"src\") as Row\n\
         pipeline p = s\n\
         sink out = db_upsert(Store, \"dst\", key: .id, allows: []) from p\n",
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
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    run_with_config(&cfg)?;
    let mut cnt = conn.prepare("SELECT COUNT(*) FROM dst")?;
    assert_eq!(
        cnt.query().next_row()?.ok_or("count row")?.column_int64(0),
        3_600
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn postgres_static_narrowing_and_noncanonical_lock_modifiers_are_rejected()
-> Result<(), Box<dyn Error>> {
    let policy = parse_policy(
        b"allow read db Store \"src\" []\n\
          allow write db Store \"dst\" []\n",
    )?;
    for (lock_type, dana_type, allowed) in [
        ("bigint", "Int", true),
        ("integer", "Int", false),
        ("smallint", "Int", false),
        ("double", "Float", true),
        ("real", "Float", false),
        ("text", "Text", true),
        ("text(64)", "Text", false),
        ("uuid", "Text", false),
        ("timestamptz", "Timestamp", true),
        ("timestamptz(6)", "Timestamp", true),
        ("timestamptz(3)", "Timestamp", false),
        ("timestamp", "Timestamp", true),
        ("timestamp(6)", "Timestamp", true),
        ("timestamp(3)", "Timestamp", false),
        ("numeric", "Decimal", true),
        ("numeric(39,18)", "Decimal", true),
        ("numeric(38,18)", "Decimal", false),
        ("numeric(20,2)", "Decimal", false),
    ] {
        let trust = if dana_type == "Text" { "trusted" } else { "" };
        let lock_txt = format!(
            "database Store postgres\n\
             table \"dst\" {{\n  row []\n  order []\n  id: bigint []\n  v: {lock_type} [{trust}]\n  key(.id)\n}}\n\
             table \"src\" {{\n  row []\n  order []\n  id: bigint []\n  v: {lock_type} [{trust}]\n  key(.id)\n}}\n"
        );
        let lock = parse_lock(lock_txt.as_bytes())?;
        let src = format!(
            "schema R {{ id: Int v: {dana_type} key(.id) }}\n\
             source s = db(Store, \"src\") as R\n\
             sink out = db_upsert(Store, \"dst\", key: .id, allows: []) from s\n"
        );
        let res = check_source(src.as_bytes(), &policy, Some(&lock));
        assert_eq!(
            res.is_ok(),
            allowed,
            "lock_type={lock_type} expected allowed={allowed}, got {res:?}"
        );
    }

    for bad_mod in [
        "numeric(-0,2)",
        "numeric(00,2)",
        "timestamptz(-0)",
        "timestamp(-0)",
        "timestamp(7)",
        "uuid(16)",
        "text(00)",
        "text(0)",
    ] {
        let bad_lock = format!(
            "database Store postgres\n\
             table \"t\" {{\n  row []\n  order []\n  id: bigint []\n  v: {bad_mod} []\n  key(.id)\n}}\n"
        );
        assert!(
            parse_lock(bad_lock.as_bytes()).is_err(),
            "expected non-canonical lock modifier '{bad_mod}' to fail"
        );
    }
    Ok(())
}
