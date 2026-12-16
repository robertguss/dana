#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::temp::TempDir;
use dana_core::frontend::check_source;
use dana_core::host::lock::{DbEngine, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::postgres::codec::{
    decode_pg_binary, decode_pg_text, encode_pg_param, is_canonical_lowercase_uuid, oid,
};
use dana_exec::db::postgres::upsert::PostgresUpsertTx;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::sqlite::{SqliteUpsertTx, verify_sqlite_table_lock};
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::plan::analyze_program;
use dana_exec::runtime::dry_run::dry_run_with_config;
use dana_exec::runtime::schema_sync::{SchemaSyncConfig, run_schema_sync_with_notices};
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;

fn plain_field(name: &str, base: Base, nullable: bool, trust: Trust) -> Field {
    Field {
        name: name.into(),
        ty: ScalarTy { base, nullable },
        label: Label {
            tags: vec![],
            trust,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    }
}

#[test]
fn sqlite_partial_lock_views_and_upsert_guards() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("sqlite_partial_views")?;
    let db_path = dir.join("interop.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE wide_src (\
            id BIGINT PRIMARY KEY NOT NULL,\
            unused_num NUMERIC NOT NULL,\
            name TEXT NOT NULL,\
            doubled BIGINT GENERATED ALWAYS AS (id * 2) STORED,\
            active BOOLEAN NOT NULL,\
            secret_note TEXT\
         );\
         INSERT INTO wide_src (id, unused_num, name, active, secret_note) VALUES\
            (1, 99.5, 'alpha', 1, 'priv1'),\
            (2, 42.0, 'beta', 0, 'priv2'),\
            (3, 12.25, 'gamma', 1, NULL);\
         CREATE VIEW active_items AS SELECT id, name FROM wide_src WHERE active = 1 AND sqrt(id) > 0;\
         CREATE TABLE dst_ok (\
            id BIGINT PRIMARY KEY NOT NULL,\
            name TEXT NOT NULL,\
            opt_col TEXT,\
            def_col TEXT NOT NULL DEFAULT 'seed',\
            doubled BIGINT GENERATED ALWAYS AS (id * 2) STORED\
         );\
         CREATE VIRTUAL TABLE dst_ok_fts USING fts5(name);\
         CREATE VIRTUAL TABLE dst_ok_rtree USING rtree(id, min_x, max_x);\
         CREATE TRIGGER dst_ok_ai AFTER INSERT ON dst_ok BEGIN \
            INSERT INTO dst_ok_fts(name) VALUES (NEW.name); \
            INSERT OR REPLACE INTO dst_ok_rtree(id, min_x, max_x) VALUES (NEW.id, NEW.id, NEW.id); \
         END;\
         CREATE TABLE dst_missing_req (\
            id BIGINT PRIMARY KEY NOT NULL,\
            name TEXT NOT NULL,\
            must_have TEXT NOT NULL\
         );",
    )?;

    let lock = parse_lock(
        br#"database App sqlite
table "active_items" {
  row []
  order []
  id: bigint ? []
  name: text ? [trusted]
}
table "dst_missing_req" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  key(.id)
}
table "dst_ok" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  key(.id)
}
table "wide_src" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  secret_note: text ? [trusted]
  key(.id)
}
"#,
    )?;
    verify_sqlite_table_lock(
        &conn,
        "wide_src",
        lock.lookup_db("App", "wide_src").ok_or("wide_src")?,
    )?;
    verify_sqlite_table_lock(
        &conn,
        "active_items",
        lock.lookup_db("App", "active_items").ok_or("view")?,
    )?;

    let policy = parse_policy(
        br#"allow read db App "wide_src" []
allow read db App "active_items" []
allow write db App "dst_ok" []
allow write db App "dst_missing_req" []
allow write db App "active_items" []
"#,
    )?;
    let dbs = BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]);

    let partial_read_job = dir.join("partial_read.dana");
    fs::write(
        &partial_read_job,
        r#"schema PartialRow {
  id: Int
  name: Text
  key(.id)
}
source wide = db(App, "wide_src") as PartialRow
pipeline p_wide = wide |> where(.id >= 2)
sink out_wide = stdout from p_wide
sink write_ok = db_upsert(App, "dst_ok", key: .id, allows: []) from p_wide
"#,
    )?;
    let cfg = RunConfig {
        file: partial_read_job,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: None,
        db_bindings: dbs.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        durability: Default::default(),
    };
    let pushed = run_with_config_opts(&cfg, true)?;
    let vm = run_with_config_opts(&cfg, false)?;
    assert_eq!(pushed, vm);
    assert!(pushed.contains("beta") && pushed.contains("gamma"));

    let view_read_job = dir.join("view_read.dana");
    fs::write(
        &view_read_job,
        r#"schema ViewRow {
  id: Int?
  name: Text?
}
source act = db(App, "active_items") as ViewRow
pipeline p_view = act |> sort(asc(.id))
sink out_view = stdout from p_view
"#,
    )?;
    let view_cfg = RunConfig {
        file: view_read_job,
        ..cfg.clone()
    };
    let v_pushed = run_with_config_opts(&view_cfg, true)?;
    let v_vm = run_with_config_opts(&view_cfg, false)?;
    assert_eq!(v_pushed, v_vm);
    assert!(v_pushed.contains("alpha") && v_pushed.contains("gamma"));

    let mut stmt =
        conn.prepare("SELECT id, name, opt_col, def_col, doubled FROM dst_ok ORDER BY id")?;
    {
        let mut rows = stmt.query();
        let r1 = rows.next_row()?.ok_or("expected row 1")?;
        assert_eq!(r1.column_int64(0), 2);
        assert_eq!(r1.column_text(1)?, "beta");
        assert_eq!(r1.column_text(3)?, "seed");
        assert_eq!(r1.column_int64(4), 4);
        let r2 = rows.next_row()?.ok_or("expected row 2")?;
        assert_eq!(r2.column_int64(0), 3);
        assert_eq!(r2.column_int64(4), 6);
    }
    let mut fts_stmt =
        conn.prepare("SELECT COUNT(*) FROM dst_ok_fts WHERE dst_ok_fts MATCH 'beta'")?;
    assert!(
        fts_stmt
            .query()
            .next_row()?
            .ok_or("fts row")?
            .column_int64(0)
            >= 1
    );
    let mut rt_stmt =
        conn.prepare("SELECT COUNT(*) FROM dst_ok_rtree WHERE min_x <= 3 AND max_x >= 3")?;
    assert_eq!(
        rt_stmt
            .query()
            .next_row()?
            .ok_or("rtree row")?
            .column_int64(0),
        1
    );

    let dst_fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("name", Base::Text, false, Trust::Trusted),
    ];
    let bad_req_err = SqliteUpsertTx::begin(
        &db_path,
        DbEngine::Sqlite,
        "dst_missing_req",
        lock.lookup_db("App", "dst_missing_req")
            .ok_or("dst_missing_req")?,
        &dst_fields,
        &["id".into()],
    )
    .err()
    .ok_or("unprojected NOT NULL without default must fail upsert")?;
    assert!(bad_req_err.contains("must_have"), "{bad_req_err}");

    let req_job = dir.join("upsert_req_fail.dana");
    fs::write(
        &req_job,
        r#"schema PartialRow { id: Int name: Text key(.id) }
source wide = db(App, "wide_src") as PartialRow
sink bad = db_upsert(App, "dst_missing_req", key: .id, allows: []) from wide
"#,
    )?;
    let req_cfg = RunConfig {
        file: req_job,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: None,
        db_bindings: dbs.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        durability: Default::default(),
    };
    let dry_req_err = dry_run_with_config(&req_cfg)
        .err()
        .ok_or("dry-run must reject unprojected NOT NULL column")?;
    assert!(dry_req_err.contains("must_have"), "{dry_req_err}");
    let run_req_err = run_with_config(&req_cfg)
        .err()
        .ok_or("run must reject unprojected NOT NULL column")?;
    assert!(run_req_err.contains("must_have"), "{run_req_err}");

    let view_upsert_lock = parse_lock(
        br#"database App sqlite
table "active_items" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  key(.id)
}
table "wide_src" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  key(.id)
}
"#,
    )?;
    let view_err = SqliteUpsertTx::begin(
        &db_path,
        DbEngine::Sqlite,
        "active_items",
        view_upsert_lock
            .lookup_db("App", "active_items")
            .ok_or("view")?,
        &dst_fields,
        &["id".into()],
    )
    .err()
    .ok_or("view upsert must fail")?;
    assert!(view_err.contains("view (read-only)"), "{view_err}");

    let view_job = dir.join("upsert_view_fail.dana");
    fs::write(
        &view_job,
        r#"schema PartialRow { id: Int name: Text key(.id) }
source wide = db(App, "wide_src") as PartialRow
sink bad = db_upsert(App, "active_items", key: .id, allows: []) from wide
"#,
    )?;
    let view_cfg = RunConfig {
        file: view_job,
        policy: policy.clone(),
        lock: Some(view_upsert_lock),
        root: None,
        db_bindings: dbs.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        durability: Default::default(),
    };
    let dry_view_err = dry_run_with_config(&view_cfg)
        .err()
        .ok_or("dry-run must reject view upsert")?;
    assert!(dry_view_err.contains("view (read-only)"), "{dry_view_err}");
    let run_view_err = run_with_config(&view_cfg)
        .err()
        .ok_or("run must reject view upsert")?;
    assert!(run_view_err.contains("view (read-only)"), "{run_view_err}");

    let missing_locked_col_src = r#"schema OnlyId { id: Int key(.id) }
source wide = db(App, "wide_src") as OnlyId
sink bad = db_upsert(App, "dst_ok", key: .id, allows: []) from wide
"#;
    assert!(
        check_source(missing_locked_col_src.as_bytes(), &policy, Some(&lock)).is_err(),
        "db_upsert omitting a non-nullable locked column must fail statically"
    );

    let existing_subset = parse_lock(
        br#"database App sqlite
table "wide_src" {
  row [pii]
  order [pii]
  name: text [pii, trusted]
  id: bigint [pii, person_id]
  key(.id)
}
"#,
    )?;
    let subset_policy = parse_policy(br#"allow read db App "wide_src" [pii]"#)?;
    let (synced_txt, notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        db_bindings: dbs,
        existing_lock: Some(existing_subset),
        policy: Some(subset_policy),
        pg_schemas: vec![],
    })?;
    assert!(notices.iter().any(|n| n.contains("unused_num")));
    assert!(notices.iter().any(|n| n.contains("doubled")));
    let synced = parse_lock(synced_txt.as_bytes())?;
    let synced_wide = synced.lookup_db("App", "wide_src").ok_or("wide_src")?;
    let col_names: Vec<&str> = synced_wide
        .columns
        .iter()
        .map(|c| c.name.as_str())
        .collect();
    assert_eq!(col_names, vec!["name", "id"]);
    assert_eq!(synced_wide.row, vec!["pii"]);
    assert!(synced_wide.col("id").is_some_and(|c| c.person_id));
    Ok(())
}

#[test]
fn postgres_uuid_and_naive_timestamp_codecs_and_sql_pushdown() -> Result<(), Box<dyn Error>> {
    assert!(is_canonical_lowercase_uuid(
        "01234567-89ab-cdef-0123-456789abcdef"
    ));
    assert!(!is_canonical_lowercase_uuid(
        "01234567-89AB-CDEF-0123-456789ABCDEF"
    ));
    assert!(!is_canonical_lowercase_uuid("not-a-uuid"));
    assert!(!is_canonical_lowercase_uuid(
        "0123456789abcdef0123456789abcdef"
    ));

    let raw_uuid: [u8; 16] = [
        0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32,
        0x10,
    ];
    let decoded_bin = decode_pg_binary(oid::UUID, &raw_uuid, "u", Base::Text)?;
    assert_eq!(
        decoded_bin,
        Payload::Text("01234567-89ab-cdef-fedc-ba9876543210".into())
    );
    assert!(decode_pg_binary(oid::UUID, &raw_uuid[..15], "u", Base::Text).is_err());
    let decoded_txt = decode_pg_text(
        oid::UUID,
        b"01234567-89ab-cdef-fedc-ba9876543210",
        "u",
        Base::Text,
    )?;
    assert_eq!(decoded_txt, decoded_bin);

    let naive_us: i64 = 1_772_600_767_123_456;
    let pg_epoch_us: i64 = 10_957 * 86_400 * 1_000_000;
    let pg_bin = (naive_us - pg_epoch_us).to_be_bytes();
    assert_eq!(
        decode_pg_binary(oid::TIMESTAMP, &pg_bin, "ts", Base::Timestamp)?,
        Payload::Timestamp(naive_us)
    );
    assert_eq!(
        decode_pg_text(
            oid::TIMESTAMP,
            b"2026-03-04 05:06:07.123456",
            "ts",
            Base::Timestamp
        )?,
        Payload::Timestamp(naive_us)
    );
    assert!(
        decode_pg_text(
            oid::TIMESTAMPTZ,
            b"2026-03-04 05:06:07.123456",
            "tz",
            Base::Timestamp
        )
        .is_err()
    );
    let (fmt_naive, bytes_naive) = encode_pg_param(&SqlParam::Timestamp(naive_us), oid::TIMESTAMP);
    assert_eq!(fmt_naive, 0);
    assert_eq!(
        bytes_naive.as_deref(),
        Some(b"2026-03-04T05:06:07.123456".as_slice())
    );
    let (_, bytes_tz) = encode_pg_param(&SqlParam::Timestamp(naive_us), oid::TIMESTAMPTZ);
    assert_eq!(
        bytes_tz.as_deref(),
        Some(b"2026-03-04T05:06:07.123456Z".as_slice())
    );

    let lock = parse_lock(
        br#"database Pg postgres
table "events" {
  row []
  order []
  id: uuid [trusted]
  created_at: timestamp []
  synced_at: timestamptz []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(br#"allow read db Pg "events" []"#)?;
    let prog = r#"schema Event {
  id: Text
  created_at: Timestamp
  synced_at: Timestamp
  key(.id)
}
source ev = db(Pg, "events") as Event
pipeline idx_filter = ev
  |> where(.id == "01234567-89ab-cdef-0123-456789abcdef" and .created_at >= Timestamp("2026-03-04T05:06:07.123456Z"))
  |> sort(asc(.id))
pipeline fallback_filter = ev
  |> where(.id == "NOT-A-UUID" or .id == "01234567-89AB-CDEF-0123-456789ABCDEF" or .id.contains("abcd") or .created_at == .synced_at)
  |> summarize(n: count_distinct(.id), mn: min(.id), mx: max(.created_at))
sink out1 = stdout from idx_filter
sink out2 = stdout from fallback_filter
"#;
    let unit =
        check_source(prog.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(prog)))?;
    let plan = analyze_program(&unit.program, Some(&lock));
    assert_eq!(plan.groups.len(), 2, "expected 2 SQL pushdown groups");
    let g1 = &plan.groups[0];
    assert!(
        g1.sql.contains("::uuid"),
        "expected ::uuid bind: {}",
        g1.sql
    );
    assert!(
        g1.sql.contains("::timestamp"),
        "expected ::timestamp bind: {}",
        g1.sql
    );
    assert!(
        !g1.sql.contains("\"id\" COLLATE"),
        "uuid must not use COLLATE: {}",
        g1.sql
    );
    let g2 = &plan.groups[1];
    assert!(
        !g2.sql.contains("::uuid"),
        "non-uuid/uppercase literals must not bind ::uuid: {}",
        g2.sql
    );
    assert!(
        g2.sql.contains("CAST(\"id\" AS TEXT)"),
        "string ops and min(uuid) must cast uuid to text: {}",
        g2.sql
    );
    assert!(
        g2.sql.contains("COUNT(DISTINCT \"id\")"),
        "count_distinct(uuid) must use native uuid: {}",
        g2.sql
    );
    assert!(
        g2.sql.contains("AT TIME ZONE 'UTC'"),
        "mixed naive/tz timestamp must cast AT TIME ZONE UTC: {}",
        g2.sql
    );
    Ok(())
}

const PG_LIVE_1F_LOCK: &[u8] = br#"database Pg postgres
table "active_events" {
  row []
  order []
  id: uuid ? [trusted]
  created_at: timestamp ? []
  n: bigint ? []
}
table "mat_events" {
  row []
  order []
  id: uuid ? [trusted]
  created_at: timestamp ? []
  n: bigint ? []
}
table "upsert_missing_req" {
  row []
  order []
  id: bigint []
  ts: timestamp []
  key(.id)
}
table "upsert_ts" {
  row []
  order []
  id: bigint []
  ts: timestamp []
  key(.id)
}
table "wide_events" {
  row []
  order []
  id: uuid [trusted]
  created_at: timestamp []
  n: bigint []
  key(.id)
}
"#;

const PG_LIVE_1F_POLICY: &[u8] = br#"allow read db Pg "wide_events" []
allow read db Pg "active_events" []
allow read db Pg "mat_events" []
allow write db Pg "upsert_ts" []
allow write db Pg "upsert_missing_req" []
"#;

const PG_LIVE_1F_JOB: &str = r#"schema WideSub {
  id: Text
  created_at: Timestamp
  key(.id)
}
source wide = db(Pg, "wide_events") as WideSub
pipeline p_uuid = wide
  |> where(.id == "01234567-89ab-cdef-0123-456789abcdef" or .id == "NOT-A-UUID" or .id == "01234567-89AB-CDEF-0123-456789ABCDEF")
  |> sort(asc(.id))
pipeline p_agg = wide
  |> summarize(c: count_distinct(.id), mn: min(.id), mx: max(.created_at))
pipeline to_write = wide
  |> derive(id_num: if .id == "01234567-89ab-cdef-0123-456789abcdef" { 1 } else { 2 })
  |> select(.id_num, .created_at)
  |> rename(id: .id_num, ts: .created_at)
  |> dedupe_by(.id)
sink out1 = stdout from p_uuid
sink out2 = stdout from p_agg
sink dst = db_upsert(Pg, "upsert_ts", key: .id, allows: []) from to_write
"#;

const PG_LIVE_1F_VIEW_JOB: &str = r#"schema ViewSub { id: Text? created_at: Timestamp? n: Int? }
source vw = db(Pg, "active_events") as ViewSub
pipeline p_vw = vw |> sort(asc(.id))
pipeline p_vw_agg = vw |> summarize(cnt: count(), total: sum(.n))
sink out3 = stdout from p_vw
sink out3_agg = stdout from p_vw_agg
"#;

const PG_LIVE_1F_MATVIEW_JOB: &str = r#"schema ViewSub { id: Text? created_at: Timestamp? n: Int? }
source mv = db(Pg, "mat_events") as ViewSub
pipeline p_mv = mv |> sort(asc(.id))
sink out4 = stdout from p_mv
"#;

#[test]
fn postgres_live_views_partial_lock_uuid_and_naive_timestamp() -> Result<(), Box<dyn Error>> {
    let static_lock = parse_lock(PG_LIVE_1F_LOCK)?;
    let static_policy = parse_policy(PG_LIVE_1F_POLICY)?;
    let unit = check_source(
        PG_LIVE_1F_JOB.as_bytes(),
        &static_policy,
        Some(&static_lock),
    )
    .map_err(|d| d.render(Some(PG_LIVE_1F_JOB)))?;
    assert_eq!(unit.program.sinks.len(), 3);
    check_source(
        PG_LIVE_1F_VIEW_JOB.as_bytes(),
        &static_policy,
        Some(&static_lock),
    )
    .map_err(|d| d.render(Some(PG_LIVE_1F_VIEW_JOB)))?;
    check_source(
        PG_LIVE_1F_MATVIEW_JOB.as_bytes(),
        &static_policy,
        Some(&static_lock),
    )
    .map_err(|d| d.render(Some(PG_LIVE_1F_MATVIEW_JOB)))?;

    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&uri)?;
    pgc.execute(
        "CREATE TABLE wide_events (\
            id UUID PRIMARY KEY,\
            created_at TIMESTAMP NOT NULL,\
            updated_at TIMESTAMP(6) NOT NULL,\
            coarse_at TIMESTAMP(3),\
            n BIGINT NOT NULL,\
            raw_json JSONB NOT NULL DEFAULT '{}'::jsonb,\
            tags TEXT[] NOT NULL DEFAULT ARRAY['a'],\
            doubled BIGINT GENERATED ALWAYS AS (n * 2) STORED\
        )",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO wide_events (id, created_at, updated_at, coarse_at, n) VALUES \
            ('01234567-89ab-cdef-0123-456789abcdef', '2026-03-04 05:06:07.123456', '2026-03-04 05:06:07.123456', '2026-03-04 05:06:07.123', 10),\
            ('11234567-89ab-cdef-0123-456789abcdef', '2026-03-05 01:02:03.000001', '2026-03-05 01:02:03.000001', NULL, 20),\
            ('21234567-89ab-cdef-0123-456789abcdef', '2026-03-06 00:00:00.000000', '2026-03-06 00:00:00.000000', NULL, 5)",
        &[],
    )?;
    pgc.execute(
        "CREATE VIEW active_events AS SELECT id, created_at, n FROM wide_events WHERE n >= 10",
        &[],
    )?;
    pgc.execute(
        "CREATE MATERIALIZED VIEW mat_events AS SELECT id, created_at, n FROM wide_events WHERE n > 10",
        &[],
    )?;
    pgc.execute(
        "CREATE TABLE upsert_ts (\
            id BIGINT PRIMARY KEY,\
            ts TIMESTAMP NOT NULL,\
            opt TEXT,\
            def_col TEXT NOT NULL DEFAULT 'ok'\
        )",
        &[],
    )?;
    pgc.execute(
        "CREATE TABLE upsert_missing_req (\
            id BIGINT PRIMARY KEY,\
            ts TIMESTAMP NOT NULL,\
            req_unprojected TEXT NOT NULL\
        )",
        &[],
    )?;

    let pg_dbs = BTreeMap::from([("Pg".to_owned(), pg.uri_verify_full())]);
    let (synced_txt, notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        db_bindings: pg_dbs.clone(),
        existing_lock: None,
        policy: None,
        pg_schemas: vec!["public".to_owned()],
    })?;
    assert!(notices.iter().any(|n| n.contains("raw_json")));
    assert!(notices.iter().any(|n| n.contains("tags")));
    assert!(notices.iter().any(|n| n.contains("doubled")));
    let synced_lock = parse_lock(synced_txt.as_bytes())?;
    assert!(synced_lock.lookup_db("Pg", "active_events").is_some());
    assert!(synced_lock.lookup_db("Pg", "mat_events").is_some());
    let wide_entry = synced_lock.lookup_db("Pg", "wide_events").ok_or("wide")?;
    assert_eq!(
        wide_entry.col("id").map(|c| c.native_type),
        Some(dana_core::host::lock::NativeType::Uuid)
    );
    assert_eq!(
        wide_entry.col("created_at").map(|c| c.native_type),
        Some(dana_core::host::lock::NativeType::Timestamp)
    );
    assert_eq!(
        wide_entry.col("updated_at").map(|c| c.native_type),
        Some(dana_core::host::lock::NativeType::TimestampSized(6))
    );
    assert_eq!(
        wide_entry.col("coarse_at").map(|c| c.native_type),
        Some(dana_core::host::lock::NativeType::TimestampSized(3))
    );

    let dir = TempDir::new("pg_live_1f")?;
    let lock = parse_lock(PG_LIVE_1F_LOCK)?;
    let policy = parse_policy(PG_LIVE_1F_POLICY)?;
    let job = dir.join("pg_job.dana");
    fs::write(&job, PG_LIVE_1F_JOB)?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock.clone()),
        root: None,
        db_bindings: pg_dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        durability: Default::default(),
    };
    let pushed = run_with_config_opts(&cfg, true)?;
    let vm = run_with_config_opts(&cfg, false)?;
    assert_eq!(pushed, vm);
    assert!(pushed.contains("01234567-89ab-cdef-0123-456789abcdef"));
    assert!(pushed.contains("2026-03-04T05:06:07.123456Z"));

    for (name, src, expect_sub) in [
        ("pg_vw.dana", PG_LIVE_1F_VIEW_JOB, Some("2,30")),
        ("pg_mv.dana", PG_LIVE_1F_MATVIEW_JOB, None),
    ] {
        let p = dir.join(name);
        fs::write(&p, src)?;
        let vcfg = RunConfig {
            file: p,
            ..cfg.clone()
        };
        let pushed_v = run_with_config_opts(&vcfg, true)?;
        let vm_v = run_with_config_opts(&vcfg, false)?;
        assert_eq!(pushed_v, vm_v);
        if let Some(sub) = expect_sub {
            assert!(pushed_v.contains(sub), "{name}: {pushed_v}");
        }
    }

    let view_upsert_lock = parse_lock(
        br#"database Pg postgres
table "active_events" {
  row []
  order []
  n: bigint []
  key(.n)
}
table "mat_events" {
  row []
  order []
  n: bigint []
  key(.n)
}
"#,
    )?;
    let n_fields = vec![plain_field("n", Base::Int, false, Trust::Trusted)];
    let vw_err = PostgresUpsertTx::begin(
        &uri,
        "active_events",
        view_upsert_lock
            .lookup_db("Pg", "active_events")
            .ok_or("vw")?,
        &n_fields,
        &["n".into()],
    )
    .err()
    .ok_or("PG view upsert must fail")?;
    assert!(vw_err.contains("read-only"), "{vw_err}");
    let mv_err = PostgresUpsertTx::begin(
        &uri,
        "mat_events",
        view_upsert_lock.lookup_db("Pg", "mat_events").ok_or("mv")?,
        &n_fields,
        &["n".into()],
    )
    .err()
    .ok_or("PG matview upsert must fail")?;
    assert!(mv_err.contains("read-only"), "{mv_err}");

    let ts_fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("ts", Base::Timestamp, false, Trust::Trusted),
    ];
    let missing_err = PostgresUpsertTx::begin(
        &uri,
        "upsert_missing_req",
        lock.lookup_db("Pg", "upsert_missing_req").ok_or("mr")?,
        &ts_fields,
        &["id".into()],
    )
    .err()
    .ok_or("unprojected NOT NULL without default must fail PG upsert")?;
    assert!(missing_err.contains("req_unprojected"), "{missing_err}");
    Ok(())
}
