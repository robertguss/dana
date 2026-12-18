#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::helpers::{
    oracle_stdout_csv, run_live_both_modes, run_live_both_modes_err, temp_dir, val_bool, val_bytes,
    val_date, val_dur, val_float, val_int, val_ts,
};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Input, Record};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::{SqlDialect, parse_postgres_uri};
use dana_exec::plan::{StepDecision, analyze_program};
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use std::collections::BTreeMap;
use std::fs;

#[test]
fn adversarial_types_widening_timestamps_durations_and_upsert_same_db()
-> Result<(), Box<dyn std::error::Error>> {
    let pg = EphemeralPostgres::start_or_skip()?;
    let dir = temp_dir("adv2")?;
    let sqlite_path = dir.join("adv2.sqlite");
    let sq = SqliteConn::open_nofollow(
        sqlite_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;

    sq.execute_batch(
        "CREATE TABLE rich (\
           id INTEGER PRIMARY KEY NOT NULL,\
           d TEXT NOT NULL,\
           b BLOB NOT NULL,\
           ts TEXT NOT NULL,\
           dur INTEGER NOT NULL,\
           flag INTEGER NOT NULL\
         );\
         INSERT INTO rich VALUES\
           (1, '2026-03-15', X'0102', '2026-01-01T00:00:00.000Z', 5000000, 1),\
           (2, '2026-03-20', X'00ff', '2026-01-01T00:00:00.500Z', 1000000, 0);\
         CREATE TABLE out_tbl (id INTEGER PRIMARY KEY NOT NULL, m TEXT NOT NULL);",
    )?;

    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        pgc.execute(
            "CREATE TABLE rich (\
           id INTEGER PRIMARY KEY NOT NULL,\
           d DATE NOT NULL,\
           b BYTEA NOT NULL,\
           ts TIMESTAMPTZ NOT NULL,\
           dur INTERVAL NOT NULL,\
           flag BOOLEAN NOT NULL\
         )",
            &[],
        )?;
        pgc.execute(
        "INSERT INTO rich VALUES (1, DATE '2026-03-15', E'\\\\x0102'::bytea, TIMESTAMPTZ '2026-01-01T00:00:00Z', INTERVAL '5 seconds', true)",
        &[],
    )?;
        pgc.execute(
        "INSERT INTO rich VALUES (2, DATE '2026-03-20', E'\\\\x00ff'::bytea, TIMESTAMPTZ '2026-01-01T00:00:00.5Z', INTERVAL '1 second', false)",
        &[],
    )?;
        pgc.execute(
        "CREATE TABLE int4_tbl (id INTEGER PRIMARY KEY NOT NULL, x INTEGER NOT NULL, r REAL NOT NULL)",
        &[],
    )?;
        pgc.execute(
            "INSERT INTO int4_tbl VALUES (1, 2147483647, 16777216.0)",
            &[],
        )?;
        pgc.execute(
        "CREATE TABLE dec_ovf (id BIGINT PRIMARY KEY NOT NULL, grp TEXT NOT NULL, amt NUMERIC NOT NULL)",
        &[],
    )?;
        pgc.execute(
        "INSERT INTO dec_ovf VALUES (1, 'A', 100000000000000000000.0), (2, 'A', 100000000000000000000.0)",
        &[],
    )?;
        pgc.execute(
            "CREATE TABLE out_tbl (id BIGINT PRIMARY KEY NOT NULL, m DATE NOT NULL)",
            &[],
        )?;
    }

    let sq_lock = parse_lock(
        br#"database Store sqlite
table "out_tbl" {
  row []
  order []
  id: bigint []
  m: date []
  key(.id)
}
table "rich" {
  row []
  order []
  id: bigint []
  d: date []
  b: blob [trusted]
  ts: timestamptz []
  dur: duration_us []
  flag: boolean []
  key(.id)
}
"#,
    )?;
    let pg_lock = parse_lock(
        br#"database Store postgres
table "dec_ovf" {
  row []
  order []
  id: bigint []
  grp: text [trusted]
  amt: numeric []
  key(.id)
}
table "int4_tbl" {
  row []
  order []
  id: integer []
  x: integer []
  r: real []
  key(.id)
}
table "out_tbl" {
  row []
  order []
  id: bigint []
  m: date []
  key(.id)
}
table "rich" {
  row []
  order []
  id: integer []
  d: date []
  b: bytea [trusted]
  ts: timestamptz []
  dur: duration_us []
  flag: boolean []
  key(.id)
}
"#,
    )?;
    let policy_src = "allow read db Store \"rich\" []\n\
                      allow read db Store \"int4_tbl\" []\n\
                      allow read db Store \"dec_ovf\" []\n\
                      allow write db Store \"out_tbl\" []\n";
    let policy = parse_policy(policy_src.as_bytes())?;

    let rich_rows = vec![
        Record::Row(vec![
            val_int(1),
            val_date(20527),
            val_bytes(&[0x01, 0x02]),
            val_ts(1_767_225_600_000_000),
            val_dur(5_000_000),
            val_bool(true),
        ]),
        Record::Row(vec![
            val_int(2),
            val_date(20532),
            val_bytes(&[0x00, 0xff]),
            val_ts(1_767_225_600_500_000),
            val_dur(1_000_000),
            val_bool(false),
        ]),
    ];

    let date_bytes_src = r#"schema Rich {
  id: Int
  d: Date
  b: Bytes
  ts: Timestamp
  dur: Duration
  flag: Bool
  key(.id)
}
source rs = db(Store, "rich") as Rich
pipeline p1 = rs
  |> derive(m: coarsen(.d))
  |> sort(asc(.b))
  |> select(.id, .m, .b)
pipeline p2 = rs
  |> where(.ts == Timestamp("2026-01-01T00:00:00Z"))
  |> select(.id, .ts)
pipeline p3 = rs
  |> derive(opt_d: if .flag { .dur } else { none })
  |> where(.dur == Duration("PT5S"))
  |> select(.id, .opt_d)
sink o1 = stdout from p1
sink o2 = stdout from p2
sink o3 = stdout from p3"#;

    let unit_sq_r = check_source(date_bytes_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(date_bytes_src)))?;
    let plan_sq_r = analyze_program(&unit_sq_r.program, Some(&sq_lock));
    assert!(plan_sq_r.groups.is_empty());
    let unit_pg_r = check_source(date_bytes_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(date_bytes_src)))?;
    let plan_pg_r = analyze_program(&unit_pg_r.program, Some(&pg_lock));
    assert!(
        plan_pg_r
            .groups
            .iter()
            .any(|g| g.sql.contains("::timestamp)::date"))
    );
    assert!(
        plan_pg_r
            .groups
            .iter()
            .any(|g| g.sql.contains("= ($1::timestamptz)"))
    );

    let oracle_r = oracle_stdout_csv(
        date_bytes_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, rich_rows)],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "rich_sq",
        date_bytes_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_r, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (vm_pg, push_pg) = run_live_both_modes(
            &dir,
            "rich_pg",
            date_bytes_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, vm_pg);
        assert_eq!(vm_pg, push_pg);
    }

    if let Some(pg) = &pg {
        let widen_src = r#"schema Wide {
  id: Int
  x: Int
  r: Float
  key(.id)
}
source ws = db(Store, "int4_tbl") as Wide
pipeline p = ws
  |> derive(x2: .x + 1, r2: .r + 1.0f)
  |> select(.id, .x2, .r2)
sink out = stdout from p"#;
        let oracle_w = oracle_stdout_csv(
            widen_src,
            policy_src,
            &pg_lock,
            vec![Input::RowsInput(
                0,
                vec![Record::Row(vec![
                    val_int(1),
                    val_int(2_147_483_647),
                    val_float(16_777_216.0),
                ])],
            )],
        )?;
        let (vm_pg_w, push_pg_w) = run_live_both_modes(
            &dir,
            "wide_pg",
            widen_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(oracle_w, vm_pg_w);
        assert_eq!(vm_pg_w, push_pg_w);

        let int4_only_src = r#"schema Wide { id: Int x: Int r: Float key(.id) }
source ws = db(Store, "int4_tbl") as Wide
pipeline p = ws |> derive(x2: .x + 1) |> select(.id, .x2)
sink out = stdout from p"#;
        let unit_w = check_source(int4_only_src.as_bytes(), &policy, Some(&pg_lock))
            .map_err(|d| d.render(Some(int4_only_src)))?;
        let plan_w = analyze_program(&unit_w.program, Some(&pg_lock));
        assert_eq!(plan_w.groups.len(), 1);
        assert!(matches!(
            plan_w.step_decisions[1],
            StepDecision::Pushed {
                dialect: SqlDialect::Postgres,
                ..
            }
        ));
        let (vm_i4, push_i4) = run_live_both_modes(
            &dir,
            "i4_pg",
            int4_only_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(vm_i4, push_i4);
        assert!(push_i4.contains("2147483648"));

        let dec_ovf_src = r#"schema DecOvf { id: Int grp: Text amt: Decimal key(.id) }
source ds = db(Store, "dec_ovf") as DecOvf
pipeline p = ds |> group_by(.grp) |> summarize(tot: sum(.amt)) |> select(.grp)
sink out = stdout from p"#;
        let (vm_do, push_do) = run_live_both_modes_err(
            &dir,
            "dec_ovf_pg",
            dec_ovf_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert!(vm_do.is_err());
        assert!(push_do.is_err());
    }

    sq.execute_batch(
        "CREATE TABLE sec_dec (id INTEGER PRIMARY KEY NOT NULL, amt TEXT NOT NULL UNIQUE);\
         INSERT INTO sec_dec VALUES (1, '1.0'), (2, '1.00');",
    )?;
    let sec_dec_lock = parse_lock(
        br#"database Store sqlite
table "sec_dec" {
  row []
  order []
  id: bigint []
  amt: numeric []
  key(.amt)
  key(.id)
}
"#,
    )?;
    let sec_dec_policy = "allow read db Store \"sec_dec\" []\n";
    let sec_dec_src = r#"schema SecDec {
  id: Int
  amt: Decimal
  key(.id)
  key(.amt)
}
source s = db(Store, "sec_dec") as SecDec
pipeline p = s |> select(.id)
sink out = stdout from p"#;
    let unit_sd = check_source(
        sec_dec_src.as_bytes(),
        &parse_policy(sec_dec_policy.as_bytes())?,
        Some(&sec_dec_lock),
    )
    .map_err(|d| d.render(Some(sec_dec_src)))?;
    assert!(
        analyze_program(&unit_sd.program, Some(&sec_dec_lock))
            .groups
            .is_empty()
    );
    let (vm_sd, push_sd) = run_live_both_modes_err(
        &dir,
        "sec_dec_sq",
        sec_dec_src,
        sec_dec_policy,
        sec_dec_lock,
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert!(vm_sd.is_err());
    assert!(push_sd.is_err());

    let swap_self_src = r#"schema Rich {
  id: Int
  d: Date
  b: Bytes
  ts: Timestamp
  dur: Duration
  flag: Bool
  key(.id)
}
source rs = db(Store, "rich") as Rich
pipeline r_left = rs |> select(.id, .flag)
pipeline r_right = rs |> select(.id, .d)
pipeline r_id = rs |> select(.id)
pipeline swapped = rs
  |> select(.id, .d, .flag)
  |> rename(flag2: .flag, d2: .d)
  |> rename(flag: .d2, d: .flag2)
  |> drop(.d)
pipeline self_j = r_left |> join_one(r_right, on: .id)
pipeline true_self_j = r_id |> join_one(r_id, on: .id)
sink o1 = stdout from swapped
sink o2 = stdout from self_j
sink o3 = stdout from true_self_j"#;
    let (vm_sw_sq, push_sw_sq) = run_live_both_modes(
        &dir,
        "sw_sq",
        swap_self_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(vm_sw_sq, push_sw_sq);
    if let Some(pg) = &pg {
        let (vm_sw_pg, push_sw_pg) = run_live_both_modes(
            &dir,
            "sw_pg",
            swap_self_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sw_sq, vm_sw_pg);
        assert_eq!(vm_sw_pg, push_sw_pg);
    }

    let upsert_src = r#"schema Rich {
  id: Int
  d: Date
  b: Bytes
  ts: Timestamp
  dur: Duration
  flag: Bool
  key(.id)
}
source rs = db(Store, "rich") as Rich
pipeline p = rs |> derive(m: coarsen(.d)) |> select(.id, .m)
sink w = db_upsert(Store, "out_tbl", key: .id, allows: []) from p"#;
    let sqlite = ("up_sq", sq_lock, sqlite_path.to_string_lossy().into_owned());
    let postgres = pg
        .as_ref()
        .map(|pg| ("up_pg", pg_lock, pg.uri_verify_full()));
    for (tag, lock, spec) in std::iter::once(sqlite).chain(postgres) {
        let src_path = dir.join(format!("{tag}.dana"));
        fs::write(&src_path, upsert_src)?;
        let mut db_bindings = BTreeMap::new();
        db_bindings.insert("Store".to_owned(), spec);
        let cfg = RunConfig {
            file: src_path,
            policy: parse_policy(policy_src.as_bytes())?,
            lock: Some(lock),
            root: None,
            db_bindings,
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        };
        run_with_config_opts(&cfg, true)?;
    }

    let mut sq_cnt = 0i64;
    {
        let mut stmt = sq.prepare("SELECT COUNT(*) FROM out_tbl WHERE m = '2026-03-01'")?;
        let mut rows = stmt.query();
        if let Some(row) = rows.next_row()? {
            sq_cnt = row.column_int64(0);
        }
    }
    assert_eq!(sq_cnt, 2);

    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        let mut pg_cnt = 0i64;
        pgc.query_rows_text(
            "SELECT COUNT(*) FROM out_tbl WHERE m = DATE '2026-03-01'",
            &[],
            |_, cells| {
                if let Some(raw) = cells[0] {
                    pg_cnt = std::str::from_utf8(raw)
                        .map_err(|_| "utf8".to_owned())?
                        .parse::<i64>()
                        .map_err(|_| "int".to_owned())?;
                }
                Ok(())
            },
        )?;
        assert_eq!(pg_cnt, 2);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
