#![forbid(unsafe_code)]

#[path = "db_differential/adversarial.rs"]
mod adversarial;
mod common;
#[path = "db_differential/extra.rs"]
mod extra;
#[path = "db_differential/helpers.rs"]
mod helpers;
#[path = "db_differential/physical_capacity.rs"]
mod physical_capacity;
#[path = "common/temp.rs"]
pub(crate) mod temp;
#[path = "db_differential/types_and_upsert.rs"]
mod types_and_upsert;
#[path = "db_differential/views_and_types.rs"]
mod views_and_types;

use common::EphemeralPostgres;
use dana_core::frontend::check_source;
use dana_core::host::lock::{SchemaLock, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Input, Record};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::{SqlDialect, SqlParam, parse_postgres_uri};
use dana_exec::plan::{StepDecision, analyze_program};
use helpers::{
    oracle_stdout_csv, run_live_both_modes, temp_dir, val_bool, val_dec, val_int, val_opt_int,
    val_opt_txt, val_txt,
};
use std::fs;

#[test]
fn four_way_differential_filters_sorts_dedupe_joins_summaries_and_windows()
-> Result<(), Box<dyn std::error::Error>> {
    let pg = EphemeralPostgres::start_or_skip()?;
    let dir = temp_dir("four_way")?;
    let sqlite_path = dir.join("store.sqlite");
    let sq = SqliteConn::open_nofollow(
        sqlite_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;

    sq.execute_batch(
        "CREATE TABLE items (\
            id INTEGER PRIMARY KEY NOT NULL,\
            grp TEXT NOT NULL,\
            note TEXT,\
            val INTEGER,\
            flag INTEGER NOT NULL\
        );\
        INSERT INTO items VALUES\
            (1, 'B', '  Alpha  ', 10, 1),\
            (2, 'a', 'beta', 20, 0),\
            (3, 'B', NULL, NULL, 1),\
            (4, 'B', 'alpha_2', 15, 1),\
            (5, 'a', 'Beta_2', 5, 1),\
            (6, 'a', NULL, 2, 0);\
        CREATE TABLE lookup (\
            id INTEGER PRIMARY KEY NOT NULL,\
            label TEXT NOT NULL\
        );\
        INSERT INTO lookup VALUES (1, 'L1'), (2, 'L2'), (4, 'L4'), (99, 'L99');\
        CREATE TABLE events (\
            eid INTEGER PRIMARY KEY NOT NULL,\
            item_id INTEGER NOT NULL,\
            delta INTEGER NOT NULL\
        );\
        INSERT INTO events VALUES (10, 1, 3), (11, 1, 7), (12, 2, -2), (13, 99, 5);",
    )?;

    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        pgc.execute(
            "CREATE TABLE items (\
            id BIGINT PRIMARY KEY NOT NULL,\
            grp TEXT NOT NULL,\
            note TEXT,\
            val BIGINT,\
            flag BOOLEAN NOT NULL\
        )",
            &[],
        )?;
        for (id, grp, tag, val, flag) in [
            (1i64, "B", Some("  Alpha  "), Some(10i64), true),
            (2, "a", Some("beta"), Some(20), false),
            (3, "B", None, None, true),
            (4, "B", Some("alpha_2"), Some(15), true),
            (5, "a", Some("Beta_2"), Some(5), true),
            (6, "a", None, Some(2), false),
        ] {
            pgc.execute(
                "INSERT INTO items VALUES ($1, $2, $3, $4, $5)",
                &[
                    SqlParam::Int(id),
                    SqlParam::Text(grp.to_owned()),
                    tag.map_or(SqlParam::Null, |s| SqlParam::Text(s.to_owned())),
                    val.map_or(SqlParam::Null, SqlParam::Int),
                    SqlParam::Bool(flag),
                ],
            )?;
        }
        pgc.execute(
            "CREATE TABLE lookup (id BIGINT PRIMARY KEY NOT NULL, label TEXT NOT NULL)",
            &[],
        )?;
        for (id, lbl) in [(1i64, "L1"), (2, "L2"), (4, "L4"), (99, "L99")] {
            pgc.execute(
                "INSERT INTO lookup VALUES ($1, $2)",
                &[SqlParam::Int(id), SqlParam::Text(lbl.to_owned())],
            )?;
        }
        pgc.execute(
        "CREATE TABLE events (eid BIGINT PRIMARY KEY NOT NULL, item_id BIGINT NOT NULL, delta BIGINT NOT NULL)",
        &[],
    )?;
        for (eid, iid, d) in [(10i64, 1i64, 3i64), (11, 1, 7), (12, 2, -2), (13, 99, 5)] {
            pgc.execute(
                "INSERT INTO events VALUES ($1, $2, $3)",
                &[SqlParam::Int(eid), SqlParam::Int(iid), SqlParam::Int(d)],
            )?;
        }
    }

    let make_lock = |engine: &str| -> Result<SchemaLock, Box<dyn std::error::Error>> {
        let txt = format!(
            "database Store {engine}\n\
             table \"events\" {{\n  row []\n  order []\n  eid: bigint []\n  item_id: bigint []\n  delta: bigint []\n  key(.eid)\n}}\n\
             table \"items\" {{\n  row []\n  order []\n  id: bigint []\n  grp: text [trusted]\n  note: text? [trusted]\n  val: bigint? []\n  flag: boolean []\n  key(.id)\n}}\n\
             table \"lookup\" {{\n  row []\n  order []\n  id: bigint []\n  label: text [trusted]\n  key(.id)\n}}\n"
        );
        Ok(parse_lock(txt.as_bytes())?)
    };
    let sq_lock = make_lock("sqlite")?;
    let pg_lock = make_lock("postgres")?;

    let policy_src = "allow read db Store \"items\" []\n\
                      allow read db Store \"lookup\" []\n\
                      allow read db Store \"events\" []\n";

    let items_rows = vec![
        Record::Row(vec![
            val_int(1),
            val_txt("B"),
            val_opt_txt(Some("  Alpha  ")),
            val_opt_int(Some(10)),
            val_bool(true),
        ]),
        Record::Row(vec![
            val_int(2),
            val_txt("a"),
            val_opt_txt(Some("beta")),
            val_opt_int(Some(20)),
            val_bool(false),
        ]),
        Record::Row(vec![
            val_int(3),
            val_txt("B"),
            val_opt_txt(None),
            val_opt_int(None),
            val_bool(true),
        ]),
        Record::Row(vec![
            val_int(4),
            val_txt("B"),
            val_opt_txt(Some("alpha_2")),
            val_opt_int(Some(15)),
            val_bool(true),
        ]),
        Record::Row(vec![
            val_int(5),
            val_txt("a"),
            val_opt_txt(Some("Beta_2")),
            val_opt_int(Some(5)),
            val_bool(true),
        ]),
        Record::Row(vec![
            val_int(6),
            val_txt("a"),
            val_opt_txt(None),
            val_opt_int(Some(2)),
            val_bool(false),
        ]),
    ];
    let lookup_rows = vec![
        Record::Row(vec![val_int(1), val_txt("L1")]),
        Record::Row(vec![val_int(2), val_txt("L2")]),
        Record::Row(vec![val_int(4), val_txt("L4")]),
        Record::Row(vec![val_int(99), val_txt("L99")]),
    ];
    let events_rows = vec![
        Record::Row(vec![val_int(10), val_int(1), val_int(3)]),
        Record::Row(vec![val_int(11), val_int(1), val_int(7)]),
        Record::Row(vec![val_int(12), val_int(2), val_int(-2)]),
        Record::Row(vec![val_int(13), val_int(99), val_int(5)]),
    ];

    let case1_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Item
pipeline p = items
  |> where(.note == none or (.note.trim.lower.contains("alpha") ?? false) or .grp < "b")
  |> derive(norm_note: .note.trim.lower ?? "EMPTY", doubled: (.val ?? 0) * 2)
  |> sort(asc(.grp), desc(.val))
  |> select(.id, .grp, .norm_note, .doubled)
  |> limit(5)
sink out = stdout from p
"#;
    let policy = parse_policy(policy_src.as_bytes())?;
    let unit_sq1 = check_source(case1_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(case1_src)))?;
    let plan_sq1 = analyze_program(&unit_sq1.program, Some(&sq_lock));
    assert!(plan_sq1.groups.is_empty());

    let unit_pg1 = check_source(case1_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case1_src)))?;
    let plan_pg1 = analyze_program(&unit_pg1.program, Some(&pg_lock));
    assert_eq!(plan_pg1.groups.len(), 1);
    assert!(plan_pg1.groups[0].sql.contains("COLLATE \"C\""));
    assert!(plan_pg1.groups[0].sql.contains("IS NULL"));
    assert!(!plan_pg1.groups[0].sql.contains("ROW_NUMBER()"));
    assert!(!plan_pg1.groups[0].sql.contains("alpha"));
    assert!(
        plan_pg1.groups[0]
            .params
            .contains(&SqlParam::Text("alpha".to_owned()))
    );

    let oracle1 = oracle_stdout_csv(
        case1_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, items_rows.clone())],
    )?;
    let (vm1, sq1) = run_live_both_modes(
        &dir,
        "c1_sq",
        case1_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle1, vm1);
    assert_eq!(vm1, sq1);
    if let Some(pg) = &pg {
        let (vm1_pg, pg1) = run_live_both_modes(
            &dir,
            "c1_pg",
            case1_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq1, vm1_pg);
        assert_eq!(vm1_pg, pg1);
    }

    let case2_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Item
pipeline ded = items |> dedupe_by(.grp) |> select(.id, .grp)
sink out = stdout from ded
"#;
    let unit_pg2 = check_source(case2_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case2_src)))?;
    let plan_pg2 = analyze_program(&unit_pg2.program, Some(&pg_lock));
    assert_eq!(plan_pg2.groups.len(), 1);
    assert!(
        plan_pg2.groups[0]
            .sql
            .contains("ROW_NUMBER() OVER (PARTITION BY")
    );
    let oracle2 = oracle_stdout_csv(
        case2_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, items_rows.clone())],
    )?;
    let (vm2, sq2) = run_live_both_modes(
        &dir,
        "c2_sq",
        case2_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle2, vm2);
    assert_eq!(vm2, sq2);
    if let Some(pg) = &pg {
        let (_, pg2) = run_live_both_modes(
            &dir,
            "c2_pg",
            case2_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq2, pg2);
    }

    let case3_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
schema Lookup {
  id: Int
  label: Text
  key(.id)
}
schema Event {
  eid: Int
  item_id: Int
  delta: Int
  key(.eid)
}
source items = db(Store, "items") as Item
source lkp = db(Store, "lookup") as Lookup
source evs = db(Store, "events") as Event
pipeline left_j = items |> left_join_one(lkp, on: .id) |> select(.id, .grp, .label)
pipeline semi_j = items |> semi_join(lkp, on: .id) |> select(.id, .grp)
pipeline anti_j = items |> anti_join(lkp, on: .id) |> select(.id, .grp)
pipeline m2o_j = evs |> rename(id: .item_id) |> join_many_to_one(lkp, on: .id) |> select(.eid, .id, .delta, .label)
sink s_left = stdout from left_j
sink s_semi = stdout from semi_j
sink s_anti = stdout from anti_j
sink s_m2o = stdout from m2o_j
"#;
    let unit_sq3 = check_source(case3_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(case3_src)))?;
    let plan_sq3 = analyze_program(&unit_sq3.program, Some(&sq_lock));
    assert!(plan_sq3.groups.is_empty());
    let unit_pg3 = check_source(case3_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case3_src)))?;
    let plan_pg3 = analyze_program(&unit_pg3.program, Some(&pg_lock));
    assert!(plan_pg3.groups.iter().any(|g| g.sql.contains("INNER JOIN")));
    let oracle3 = oracle_stdout_csv(
        case3_src,
        policy_src,
        &sq_lock,
        vec![
            Input::RowsInput(0, items_rows.clone()),
            Input::RowsInput(1, lookup_rows.clone()),
            Input::RowsInput(2, events_rows.clone()),
        ],
    )?;
    let (vm3, sq3) = run_live_both_modes(
        &dir,
        "c3_sq",
        case3_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle3, vm3);
    assert_eq!(vm3, sq3);
    if let Some(pg) = &pg {
        let (_, pg3) = run_live_both_modes(
            &dir,
            "c3_pg",
            case3_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq3, pg3);
    }

    let case3b_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
schema Lookup {
  id: Int
  label: Text
  key(.id)
}
source items = db(Store, "items") as Item
source lkp = db(Store, "lookup") as Lookup
pipeline left_only = items |> left_join_one(lkp, on: .id) |> select(.id, .grp, .label)
sink s_left = stdout from left_only
"#;
    let unit_pg3b = check_source(case3b_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case3b_src)))?;
    let plan_pg3b = analyze_program(&unit_pg3b.program, Some(&pg_lock));
    assert_eq!(plan_pg3b.groups.len(), 1);
    assert!(plan_pg3b.groups[0].sql.contains("LEFT JOIN"));
    let oracle3b = oracle_stdout_csv(
        case3b_src,
        policy_src,
        &sq_lock,
        vec![
            Input::RowsInput(0, items_rows.clone()),
            Input::RowsInput(1, lookup_rows.clone()),
        ],
    )?;
    let (vm3b, sq3b) = run_live_both_modes(
        &dir,
        "c3b_sq",
        case3b_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle3b, vm3b);
    assert_eq!(vm3b, sq3b);
    if let Some(pg) = &pg {
        let (_, pg3b) = run_live_both_modes(
            &dir,
            "c3b_pg",
            case3b_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq3b, pg3b);
    }

    let case4_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Item
pipeline grouped = items
  |> group_by(.grp)
  |> summarize(
       n: count(),
       d_val: count_distinct(.val),
       flagged: count_if(.flag),
       total: sum(.val),
       lo: min(.val),
       hi: max(.val),
       any_flag: max(.flag),
       all_flag: min(.flag)
     )
sink s_grp = stdout from grouped
"#;
    let unit_pg4 = check_source(case4_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case4_src)))?;
    let plan_pg4 = analyze_program(&unit_pg4.program, Some(&pg_lock));
    assert_eq!(plan_pg4.groups.len(), 1);
    assert!(plan_pg4.groups[0].sql.contains("GROUP BY"));
    assert!(plan_pg4.groups[0].sql.contains("BOOL_OR"));
    assert!(plan_pg4.groups[0].sql.contains("BOOL_AND"));
    let oracle4 = oracle_stdout_csv(
        case4_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, items_rows.clone())],
    )?;
    let (vm4, sq4) = run_live_both_modes(
        &dir,
        "c4_sq",
        case4_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle4, vm4);
    assert_eq!(vm4, sq4);
    if let Some(pg) = &pg {
        let (_, pg4) = run_live_both_modes(
            &dir,
            "c4_pg",
            case4_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq4, pg4);
    }

    let case4_empty_global = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Item
pipeline empty_sum = items
  |> where(.id < 0)
  |> summarize(n: count(), flagged: count_if(.flag), total: sum(.val), hi: max(.val))
sink s_glob = stdout from empty_sum
"#;
    let unit_sq4e = check_source(case4_empty_global.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(case4_empty_global)))?;
    let plan_sq4e = analyze_program(&unit_sq4e.program, Some(&sq_lock));
    assert!(plan_sq4e.groups.is_empty());
    let unit_pg4e = check_source(case4_empty_global.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case4_empty_global)))?;
    let plan_pg4e = analyze_program(&unit_pg4e.program, Some(&pg_lock));
    assert_eq!(plan_pg4e.groups.len(), 1);
    let oracle4e = oracle_stdout_csv(
        case4_empty_global,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, items_rows.clone())],
    )?;
    let (vm4e, sq4e) = run_live_both_modes(
        &dir,
        "c4e_sq",
        case4_empty_global,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle4e, vm4e);
    assert_eq!(vm4e, sq4e);
    if let Some(pg) = &pg {
        let (_, pg4e) = run_live_both_modes(
            &dir,
            "c4e_pg",
            case4_empty_global,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq4e, pg4e);
    }

    let case5_win_src = r#"schema Item {
  id: Int
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Item
pipeline windowed = items
  |> window(
       partition_by: [.grp],
       order_by: [asc(.val)],
       rn: row_number(),
       rk: rank(),
       prev_v: lag(.val),
       next_v: lead(.val),
       rsum: running_sum(.val),
       rmean: rolling_mean(.val, 3)
     )
  |> select(.id, .grp, .val, .rn, .rk, .prev_v, .next_v, .rsum, .rmean)
sink s_win = stdout from windowed
"#;
    let unit_sq5 = check_source(case5_win_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(case5_win_src)))?;
    let plan_sq5 = analyze_program(&unit_sq5.program, Some(&sq_lock));
    assert!(plan_sq5.groups.is_empty());

    let unit_pg5 = check_source(case5_win_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(case5_win_src)))?;
    let plan_pg5 = analyze_program(&unit_pg5.program, Some(&pg_lock));
    assert_eq!(plan_pg5.groups.len(), 1);
    assert!(plan_pg5.groups[0].sql.contains("ROW_NUMBER() OVER"));
    assert!(plan_pg5.groups[0].sql.contains("RANK() OVER"));
    assert!(plan_pg5.groups[0].sql.contains("LAG("));
    assert!(plan_pg5.groups[0].sql.contains("LEAD("));
    assert!(
        plan_pg5.groups[0]
            .sql
            .contains("ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW")
    );
    assert!(
        plan_pg5.groups[0]
            .sql
            .contains("ROWS BETWEEN 2 PRECEDING AND CURRENT ROW")
    );
    assert!(plan_pg5.groups[0].sql.contains("CAST(SUM("));
    assert!(!plan_pg5.groups[0].post_ops.is_empty());

    let oracle5 = oracle_stdout_csv(
        case5_win_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, items_rows)],
    )?;
    let (vm5, sq5) = run_live_both_modes(
        &dir,
        "c5_sq",
        case5_win_src,
        policy_src,
        sq_lock,
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle5, vm5);
    assert_eq!(vm5, sq5);
    if let Some(pg) = &pg {
        let (vm5_pg, pg5) = run_live_both_modes(
            &dir,
            "c5_pg",
            case5_win_src,
            policy_src,
            pg_lock,
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq5, vm5_pg);
        assert_eq!(vm5_pg, pg5);
    }

    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        pgc.execute(
        "CREATE TABLE dec_win (id BIGINT PRIMARY KEY NOT NULL, grp TEXT NOT NULL, amt NUMERIC NOT NULL)",
        &[],
    )?;
        for (id, grp, dec_c) in [
            (1i64, "A", 1_000_000_000_000_000_000i128),
            (2, "A", 2_000_000_000_000_000_000),
            (3, "A", 4_000_000_000_000_000_000),
            (4, "A", 5_000_000_000_000_000_000),
        ] {
            pgc.execute(
                "INSERT INTO dec_win VALUES ($1, $2, $3)",
                &[
                    SqlParam::Int(id),
                    SqlParam::Text(grp.to_owned()),
                    SqlParam::Decimal(dec_c),
                ],
            )?;
        }
        let dec_lock = parse_lock(
            br#"database Store postgres
table "dec_win" {
  row []
  order []
  id: bigint []
  grp: text [trusted]
  amt: numeric []
  key(.id)
}
"#,
        )?;
        let dec_policy_src = "allow read db Store \"dec_win\" []\n";
        let dec_src = r#"schema DecRow {
  id: Int
  grp: Text
  amt: Decimal
  key(.id)
}
source d = db(Store, "dec_win") as DecRow
pipeline w = d
  |> window(
       partition_by: [.grp],
       order_by: [asc(.id)],
       rsum: running_sum(.amt),
       rmean: rolling_mean(.amt, 3)
     )
sink out = stdout from w
"#;
        let dec_policy = parse_policy(dec_policy_src.as_bytes())?;
        let unit_dec = check_source(dec_src.as_bytes(), &dec_policy, Some(&dec_lock))
            .map_err(|d| d.render(Some(dec_src)))?;
        let plan_dec = analyze_program(&unit_dec.program, Some(&dec_lock));
        assert_eq!(plan_dec.groups.len(), 1);
        assert!(matches!(
            plan_dec.step_decisions[1],
            StepDecision::Pushed {
                dialect: SqlDialect::Postgres,
                ..
            }
        ));
        let dec_rows = vec![
            Record::Row(vec![
                val_int(1),
                val_txt("A"),
                val_dec(1_000_000_000_000_000_000),
            ]),
            Record::Row(vec![
                val_int(2),
                val_txt("A"),
                val_dec(2_000_000_000_000_000_000),
            ]),
            Record::Row(vec![
                val_int(3),
                val_txt("A"),
                val_dec(4_000_000_000_000_000_000),
            ]),
            Record::Row(vec![
                val_int(4),
                val_txt("A"),
                val_dec(5_000_000_000_000_000_000),
            ]),
        ];
        let oracle_dec = oracle_stdout_csv(
            dec_src,
            dec_policy_src,
            &dec_lock,
            vec![Input::RowsInput(0, dec_rows)],
        )?;
        let (vm_dec, pg_dec) = run_live_both_modes(
            &dir,
            "dec_pg",
            dec_src,
            dec_policy_src,
            dec_lock,
            pg.uri_verify_full(),
        )?;
        assert_eq!(oracle_dec, vm_dec);
        assert_eq!(vm_dec, pg_dec);
    }

    let constrained_src = r#"schema Constrained {
  id: Int where .id > 0
  grp: Text
  note: Text?
  val: Int?
  flag: Bool
  key(.id)
}
source items = db(Store, "items") as Constrained
pipeline p = items |> where(.id > 1)
sink out = stdout from p
"#;
    let sq_lock_c = make_lock("sqlite")?;
    let unit_c = check_source(constrained_src.as_bytes(), &policy, Some(&sq_lock_c))
        .map_err(|d| d.render(Some(constrained_src)))?;
    let plan_c = analyze_program(&unit_c.program, Some(&sq_lock_c));
    assert!(plan_c.groups.is_empty());
    assert!(matches!(plan_c.step_decisions[0], StepDecision::Vm { .. }));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
