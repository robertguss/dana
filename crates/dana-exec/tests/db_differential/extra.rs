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
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::{SqlParam, parse_postgres_uri};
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
            max_memory_bytes: None,
            durability: Default::default(),
        };
        let pushed = run_with_config_opts(&cfg, true)?;
        let vm = run_with_config_opts(&cfg, false)?;
        assert_eq!(pushed, vm);
        assert!(pushed.contains("2500"), "{tbl}: {pushed}");
    }
    Ok(())
}

#[test]
fn slice2b_pg_sql_admission_plan_tiers_and_live_domain_rejection() -> Result<(), Box<dyn Error>> {
    use dana_exec::db::postgres::{
        PgClusterId, PgSqlAdmissionPlan, PgTableIdentity, plan_pg_sql_admission,
    };
    use std::collections::BTreeSet;

    let lock = parse_lock(
        br#"database Pg postgres
table "domain_total" {
  row []
  order []
  id: bigint []
  name: text [trusted]
  key(.id)
}
table "financial" {
  row []
  order []
  id: bigint []
  amt: numeric []
  score: double []
  day: date []
  ts: timestamptz []
  naive_ts: timestamp []
  dur: duration_us []
  key(.id)
}
"#,
    )?;
    let pol =
        parse_policy(b"allow read db Pg \"domain_total\" []\nallow read db Pg \"financial\" []\n")?;

    let src_total = r#"
schema Total {
  id: Int
  name: Text
  key(.id)
}
source s = db(Pg, "domain_total") as Total
pipeline p = s |> where(.id > 0)
sink out = stdout from p
"#;
    let u_total = check_source(src_total.as_bytes(), &pol, Some(&lock))
        .map_err(|d| d.render(Some(src_total)))?;
    let total_lock = lock
        .lookup_db("Pg", "domain_total")
        .ok_or("missing domain_total lock")?;
    let base_id = PgTableIdentity {
        cluster: PgClusterId::Unknown,
        db_oid: 1,
        rel_oid: 10,
        covered_oids: BTreeSet::from([10]),
        has_inherited_children: false,
        interval_cols: BTreeSet::new(),
        validated_checks: BTreeSet::new(),
    };
    assert_eq!(
        plan_pg_sql_admission(
            "domain_total",
            total_lock,
            &base_id,
            &u_total.program.sources[0]
        )?,
        PgSqlAdmissionPlan::CatalogProven
    );
    let mut inherited_id = base_id.clone();
    inherited_id.has_inherited_children = true;
    assert_eq!(
        plan_pg_sql_admission(
            "domain_total",
            total_lock,
            &inherited_id,
            &u_total.program.sources[0]
        )?,
        PgSqlAdmissionPlan::NeedsFullScan
    );

    let src_fin = r#"
schema Fin {
  id: Int
  amt: Decimal
  score: Float
  day: Date
  ts: Timestamp
  naive_ts: Timestamp
  dur: Duration
  key(.id)
}
source s = db(Pg, "financial") as Fin
pipeline p = s |> where(.id == 1)
sink out = stdout from p
"#;
    let u_fin =
        check_source(src_fin.as_bytes(), &pol, Some(&lock)).map_err(|d| d.render(Some(src_fin)))?;
    let fin_lock = lock
        .lookup_db("Pg", "financial")
        .ok_or("missing financial lock")?;
    let PgSqlAdmissionPlan::SqlCheck(sql) =
        plan_pg_sql_admission("financial", fin_lock, &base_id, &u_fin.program.sources[0])?
    else {
        return Err(
            "expected zero-transfer SqlCheck for numeric/float/date/timestamp table".into(),
        );
    };
    assert!(
        sql.starts_with("SELECT 1 FROM \"financial\" WHERE "),
        "{sql}"
    );
    assert!(sql.ends_with(" LIMIT 1"), "{sql}");
    assert!(sql.contains("trunc(\"amt\", 18)"), "{sql}");
    assert!(
        sql.contains("170141183460469231731.687303715884105727"),
        "{sql}"
    );
    assert!(sql.contains("'NaN'::float8"), "{sql}");
    assert!(sql.contains("DATE '0001-01-01'"), "{sql}");
    assert!(
        sql.contains("TIMESTAMPTZ '9999-12-31 23:59:59.999999+00'"),
        "{sql}"
    );
    assert!(sql.contains("TIMESTAMP '0001-01-01 00:00:00'"), "{sql}");

    let mut interval_id = base_id.clone();
    interval_id.interval_cols.insert("dur".to_owned());
    assert_eq!(
        plan_pg_sql_admission(
            "financial",
            fin_lock,
            &interval_id,
            &u_fin.program.sources[0]
        )?,
        PgSqlAdmissionPlan::NeedsFullScan
    );

    let src_float_only = r#"
schema Flt {
  id: Int
  score: Float
  key(.id)
}
source s = db(Pg, "financial") as Flt
pipeline p = s |> where(.id == 1)
sink out = stdout from p
"#;
    let u_flt = check_source(src_float_only.as_bytes(), &pol, Some(&lock))
        .map_err(|d| d.render(Some(src_float_only)))?;
    let mut checked_id = base_id.clone();
    checked_id.validated_checks.insert(
        "CHECK (((score <> 'NaN'::double precision) AND (score <> 'Infinity'::double precision) AND (score <> '-Infinity'::double precision)))".to_owned(),
    );
    assert_eq!(
        plan_pg_sql_admission(
            "financial",
            fin_lock,
            &checked_id,
            &u_flt.program.sources[0]
        )?,
        PgSqlAdmissionPlan::CatalogProven
    );

    let src_where = r#"
schema FinPred {
  id: Int where .id > 0
  score: Float
  key(.id)
}
source s = db(Pg, "financial") as FinPred
pipeline p = s |> select(.id, .score)
sink out = stdout from p
"#;
    let u_pred = check_source(src_where.as_bytes(), &pol, Some(&lock))
        .map_err(|d| d.render(Some(src_where)))?;
    assert_eq!(
        plan_pg_sql_admission("financial", fin_lock, &base_id, &u_pred.program.sources[0])?,
        PgSqlAdmissionPlan::NeedsFullScan
    );

    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let mut pgc = PostgresClient::connect(&parse_postgres_uri(&pg.uri_verify_full())?)?;
    pgc.execute(
        "CREATE TABLE financial (\
           id BIGINT PRIMARY KEY, \
           amt NUMERIC NOT NULL, \
           score DOUBLE PRECISION NOT NULL, \
           day DATE NOT NULL, \
           ts TIMESTAMPTZ NOT NULL, \
           naive_ts TIMESTAMP NOT NULL, \
           dur BIGINT NOT NULL\
         )",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO financial VALUES \
         (1, 12.50, 1.5, '2026-01-01', '2026-01-01 00:00:00+00', '2026-01-01 00:00:00', 5000000), \
         (2, 1.00000000000000000000, 2.5, '2026-01-02', '2026-01-02 00:00:00+00', '2026-01-02 00:00:00', 1000000)",
        &[],
    )?;
    let dir = temp_dir("pg_adm_s2b_live")?;
    let job_path = dir.join("fin.dana");
    fs::write(&job_path, src_fin)?;
    let cfg = RunConfig {
        file: job_path,
        policy: pol.clone(),
        lock: Some(lock.clone()),
        root: None,
        db_bindings: BTreeMap::from([("Pg".to_owned(), pg.uri_verify_full())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let pushed_ok = run_with_config_opts(&cfg, true)?;
    let vm_ok = run_with_config_opts(&cfg, false)?;
    assert_eq!(pushed_ok, vm_ok);
    assert!(pushed_ok.contains("12.5"));

    pgc.execute(
        "INSERT INTO financial VALUES \
         (3, 1.0000000000000000001, 3.5, '2026-01-03', '2026-01-03 00:00:00+00', '2026-01-03 00:00:00', 1000000)",
        &[],
    )?;
    assert!(
        run_with_config_opts(&cfg, true).is_err(),
        "filtered-out scale-19 numeric row must fail pushed SQL admission"
    );
    assert!(
        run_with_config_opts(&cfg, false).is_err(),
        "filtered-out scale-19 numeric row must fail VM admission"
    );

    pgc.execute(
        "CREATE TABLE domain_total (id BIGINT PRIMARY KEY, name TEXT NOT NULL)",
        &[],
    )?;
    pgc.execute(
        "CREATE TABLE domain_total_child () INHERITS (domain_total)",
        &[],
    )?;
    pgc.execute("INSERT INTO domain_total VALUES (1, 'parent')", &[])?;
    pgc.execute("INSERT INTO domain_total_child VALUES (1, 'child')", &[])?;
    let src_inh_agg = r#"
schema Total {
  id: Int
  name: Text
  key(.id)
}
source s = db(Pg, "domain_total") as Total
pipeline p = s |> group_by(.name) |> summarize(n: count())
sink out = stdout from p
"#;
    let inh_path = dir.join("inh.dana");
    fs::write(&inh_path, src_inh_agg)?;
    let cfg_inh = RunConfig {
        file: inh_path,
        policy: pol,
        lock: Some(lock),
        root: None,
        db_bindings: BTreeMap::from([("Pg".to_owned(), pg.uri_verify_full())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    assert!(
        run_with_config_opts(&cfg_inh, true).is_err(),
        "duplicate key across inherited PostgreSQL child must fail pushed execution"
    );
    assert!(
        run_with_config_opts(&cfg_inh, false).is_err(),
        "duplicate key across inherited PostgreSQL child must fail VM execution"
    );
    Ok(())
}
