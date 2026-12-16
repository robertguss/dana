#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::helpers::{
    oracle_stdout_csv, run_live_both_modes, temp_dir, val_int, val_opt_int, val_txt,
};
use dana_core::frontend::check_source;
use dana_core::frontend::json::{self, Json};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Input, Record};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::plan::analyze_program;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use std::collections::BTreeMap;
use std::error::Error;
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

    Ok(())
}

fn collect_plan_node_types(v: &Json, out: &mut Vec<String>) {
    match v {
        Json::Array(items) => {
            for item in items {
                collect_plan_node_types(item, out);
            }
        }
        Json::Object(entries) => {
            for (k, val) in entries {
                if k == "Node Type"
                    && let Json::String(s) = val
                {
                    out.push(s.clone());
                } else if k == "Plan" || k == "Plans" {
                    collect_plan_node_types(val, out);
                }
            }
        }
        _ => {}
    }
}

#[test]
fn postgres_explain_json_index_scan_proof_bigint_and_int4() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"database IdxPg postgres
table "items_bigint" {
  row []
  order []
  id: bigint []
  label: text [trusted]
  key(.id)
}
table "items_int4" {
  row []
  order []
  id: integer []
  label: text [trusted]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        b"allow read db IdxPg \"items_bigint\" []\nallow read db IdxPg \"items_int4\" []\n",
    )?;
    let job_for = |tbl: &str| {
        format!(
            "schema Item {{\n  id: Int\n  label: Text\n  key(.id)\n}}\n\
             source s = db(IdxPg, \"{tbl}\") as Item\n\
             pipeline p = s |> where(.id == 2500)\n\
             sink out = stdout from p\n"
        )
    };

    let mut compiled = Vec::new();
    for tbl in ["items_bigint", "items_int4"] {
        let src = job_for(tbl);
        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(&src)))?;
        let plan = analyze_program(&unit.program, Some(&lock));
        assert_eq!(plan.groups.len(), 1, "{tbl}: {:?}", plan.groups);
        let grp = &plan.groups[0];
        assert!(!grp.sql.contains("ROW_NUMBER("), "{tbl}: {}", grp.sql);
        assert!(!grp.sql.contains("AS MATERIALIZED"), "{tbl}: {}", grp.sql);
        assert!(
            !grp.sql.contains("CAST(\"id\" AS BIGINT)"),
            "{tbl}: {}",
            grp.sql
        );
        assert!(
            !grp.sql.contains("IS NOT DISTINCT FROM"),
            "{tbl}: {}",
            grp.sql
        );
        assert!(
            grp.sql.contains("(\"id\") = ($1::bigint)"),
            "{tbl}: {}",
            grp.sql
        );
        compiled.push((tbl, src, grp.sql.clone(), grp.params.clone()));
    }

    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&uri)?;
    pgc.execute(
        "CREATE TABLE items_bigint (id BIGINT PRIMARY KEY, label TEXT NOT NULL)",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO items_bigint SELECT g, 'big_' || g FROM generate_series(1, 5000) AS g",
        &[],
    )?;
    pgc.execute("ANALYZE items_bigint", &[])?;

    pgc.execute(
        "CREATE TABLE items_int4 (id INTEGER PRIMARY KEY, label TEXT NOT NULL)",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO items_int4 SELECT g, 'i4_' || g FROM generate_series(1, 5000) AS g",
        &[],
    )?;
    pgc.execute("ANALYZE items_int4", &[])?;

    let dir = temp_dir("pg_explain_idx")?;
    let pg_dbs = BTreeMap::from([("IdxPg".to_owned(), pg.uri_verify_full())]);

    for (tbl, src, sql, params) in compiled {
        let explain_sql = format!("EXPLAIN (FORMAT JSON) {sql}");
        let mut plan_json_text = String::new();
        pgc.query_rows_text(&explain_sql, &params, |_, cells| {
            if let Some(Some(bytes)) = cells.first() {
                plan_json_text.push_str(std::str::from_utf8(bytes).map_err(|e| e.to_string())?);
            }
            Ok(())
        })?;
        let parsed = json::parse(plan_json_text.trim())?;
        let mut nodes = Vec::new();
        collect_plan_node_types(&parsed, &mut nodes);
        assert!(
            nodes
                .iter()
                .any(|n| n == "Index Scan" || n == "Index Only Scan"),
            "{tbl} did not use Index Scan; nodes={nodes:?}\nsql={sql}\nplan={plan_json_text}"
        );
        assert!(
            !nodes.iter().any(|n| n == "Seq Scan"),
            "{tbl} unexpectedly used Seq Scan; nodes={nodes:?}\nsql={sql}\nplan={plan_json_text}"
        );

        let job_path = dir.join(format!("{tbl}.dana"));
        fs::write(&job_path, &src)?;
        let cfg = RunConfig {
            file: job_path,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: pg_dbs.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        };
        let pushed = run_with_config_opts(&cfg, true)?;
        let vm = run_with_config_opts(&cfg, false)?;
        assert_eq!(pushed, vm);
        assert!(pushed.contains("2500"), "{tbl}: {pushed}");
    }
    Ok(())
}
