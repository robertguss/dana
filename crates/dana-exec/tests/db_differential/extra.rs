#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::helpers::{
    oracle_stdout_csv, run_live_both_modes, temp_dir, val_int, val_opt_int, val_txt,
};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Input, Record};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::plan::analyze_program;
use std::fs;

#[test]
fn remaining_joins_distinct_and_all_null_window_prefix_four_way()
-> Result<(), Box<dyn std::error::Error>> {
    let pg = EphemeralPostgres::start_or_skip()?;
    let dir = temp_dir("extra_way")?;
    let sqlite_path = dir.join("extra.sqlite");
    let sq = SqliteConn::open_nofollow(
        sqlite_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;

    sq.execute_batch(
        "CREATE TABLE parents (pid INTEGER PRIMARY KEY NOT NULL, ptag TEXT NOT NULL);\
         INSERT INTO parents VALUES (1, 'P1'), (2, 'P2'), (3, 'P3');\
         CREATE TABLE children (cid INTEGER PRIMARY KEY NOT NULL, pid INTEGER, amt INTEGER);\
         INSERT INTO children VALUES (10, 1, NULL), (11, 1, NULL), (12, 1, 5), (13, 1, 6), (14, NULL, 9);",
    )?;
    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        pgc.execute(
            "CREATE TABLE parents (pid BIGINT PRIMARY KEY NOT NULL, ptag TEXT NOT NULL)",
            &[],
        )?;
        for (pid, ptag) in [(1i64, "P1"), (2, "P2"), (3, "P3")] {
            pgc.execute(
                "INSERT INTO parents VALUES ($1, $2)",
                &[SqlParam::Int(pid), SqlParam::Text(ptag.to_owned())],
            )?;
        }
        pgc.execute(
            "CREATE TABLE children (cid BIGINT PRIMARY KEY NOT NULL, pid BIGINT, amt BIGINT)",
            &[],
        )?;
        for (cid, pid, amt) in [
            (10i64, Some(1i64), None),
            (11, Some(1), None),
            (12, Some(1), Some(5i64)),
            (13, Some(1), Some(6)),
            (14, None, Some(9)),
        ] {
            pgc.execute(
                "INSERT INTO children VALUES ($1, $2, $3)",
                &[
                    SqlParam::Int(cid),
                    pid.map_or(SqlParam::Null, SqlParam::Int),
                    amt.map_or(SqlParam::Null, SqlParam::Int),
                ],
            )?;
        }
    }

    let make_lock = |engine: &str| {
        format!(
            "database Store {engine}\n\
             table \"children\" {{\n  row []\n  order []\n  cid: bigint []\n  pid: bigint? []\n  amt: bigint? []\n  key(.cid)\n}}\n\
             table \"parents\" {{\n  row []\n  order []\n  pid: bigint []\n  ptag: text [trusted]\n  key(.pid)\n}}\n"
        )
    };
    let sq_lock = parse_lock(make_lock("sqlite").as_bytes())?;
    let pg_lock = parse_lock(make_lock("postgres").as_bytes())?;
    let policy_src = "allow read db Store \"parents\" []\nallow read db Store \"children\" []\n";

    let parent_rows = vec![
        Record::Row(vec![val_int(1), val_txt("P1")]),
        Record::Row(vec![val_int(2), val_txt("P2")]),
        Record::Row(vec![val_int(3), val_txt("P3")]),
    ];
    let child_rows = vec![
        Record::Row(vec![val_int(10), val_opt_int(Some(1)), val_opt_int(None)]),
        Record::Row(vec![val_int(11), val_opt_int(Some(1)), val_opt_int(None)]),
        Record::Row(vec![
            val_int(12),
            val_opt_int(Some(1)),
            val_opt_int(Some(5)),
        ]),
        Record::Row(vec![
            val_int(13),
            val_opt_int(Some(1)),
            val_opt_int(Some(6)),
        ]),
        Record::Row(vec![val_int(14), val_opt_int(None), val_opt_int(Some(9))]),
    ];

    let src = r#"schema Parent {
  pid: Int
  ptag: Text
  key(.pid)
}
schema Child {
  cid: Int
  pid: Int?
  amt: Int?
  key(.cid)
}
source ps = db(Store, "parents") as Parent
source cs = db(Store, "children") as Child
pipeline ps2 = ps |> rename(ptag2: .ptag)
pipeline cs1 = cs |> where(.pid != none) |> derive(pid: .pid ?? 0)
pipeline cs2 = cs |> where(.pid != none) |> derive(pid: .pid ?? 0)
pipeline cs3 = cs |> where(.pid != none) |> derive(pid: .pid ?? 0)
pipeline j_one = ps |> join_one(ps2, on: .pid)
pipeline j_many = ps |> join_many(cs1, on: .pid)
pipeline lj_many = ps |> left_join_many(cs2, on: .pid)
pipeline lj_m2o = cs3 |> left_join_many_to_one(ps, on: .pid)
pipeline dist = cs |> select(.pid) |> distinct
pipeline win_null = cs |> window(partition_by: [.pid], order_by: [asc(.cid)], rs: running_sum(.amt), rm: rolling_mean(.amt, 2))
sink s1 = stdout from j_one
sink s2 = stdout from j_many
sink s3 = stdout from lj_many
sink s4 = stdout from lj_m2o
sink s5 = stdout from dist
sink s6 = stdout from win_null
"#;
    let policy = parse_policy(policy_src.as_bytes())?;
    let unit_pg =
        check_source(src.as_bytes(), &policy, Some(&pg_lock)).map_err(|d| d.render(Some(src)))?;
    let plan_pg = analyze_program(&unit_pg.program, Some(&pg_lock));
    assert_eq!(plan_pg.groups.len(), 6);
    assert!(
        plan_pg
            .groups
            .iter()
            .any(|g| g.sql.contains("COALESCE(SUM("))
    );
    assert!(
        plan_pg
            .groups
            .iter()
            .any(|g| g.sql.contains("ROWS BETWEEN 1 PRECEDING AND CURRENT ROW"))
    );

    let oracle = oracle_stdout_csv(
        src,
        policy_src,
        &sq_lock,
        vec![
            Input::RowsInput(0, parent_rows),
            Input::RowsInput(1, child_rows),
        ],
    )?;
    let (vm_sq, sq_out) = run_live_both_modes(
        &dir,
        "ex_sq",
        src,
        policy_src,
        sq_lock,
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle, vm_sq);
    assert_eq!(vm_sq, sq_out);
    if let Some(pg) = &pg {
        let (vm_pg, pg_out) = run_live_both_modes(
            &dir,
            "ex_pg",
            src,
            policy_src,
            pg_lock,
            pg.uri_verify_full(),
        )?;
        assert_eq!(sq_out, vm_pg);
        assert_eq!(vm_pg, pg_out);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
