#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::helpers::{
    oracle_stdout_csv, run_live_both_modes, run_live_both_modes_err, temp_dir, val_float, val_int,
    val_opt_txt, val_txt,
};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Input, Record, Source};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::plan::window_post::parse_arbitrary_decimal_to_scaled_bigint;
use dana_exec::plan::{PlanAnalysis, SqlGroup, analyze_program};
use dana_exec::secret::SecretBuf;
use dana_exec::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use dana_exec::vm::optimize::ParquetScanOpt;
use dana_exec::vm::stream::VmError;
use dana_exec::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use std::cell::Cell;
use std::fs;
use std::rc::Rc;

#[test]
fn adversarial_sentinels_overflows_cte_fences_and_split_sums()
-> Result<(), Box<dyn std::error::Error>> {
    for bad in [
        "",
        "-",
        ".",
        "-.",
        "NaN",
        "Infinity",
        "+1",
        "1.0000000000000000001",
    ] {
        assert!(
            parse_arbitrary_decimal_to_scaled_bigint(bad).is_err(),
            "expected error for malformed numeric '{bad}'"
        );
    }

    let pg = EphemeralPostgres::start_or_skip()?;
    let dir = temp_dir("adv1")?;
    let sqlite_path = dir.join("adv1.sqlite");
    let sq = SqliteConn::open_nofollow(
        sqlite_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;

    sq.execute_batch(
        "CREATE TABLE nums (id INTEGER PRIMARY KEY NOT NULL, grp TEXT NOT NULL, x INTEGER NOT NULL, y INTEGER NOT NULL, note TEXT);\
         INSERT INTO nums VALUES (1, 'A', 10, 2, 'hi'), (2, 'A', 5, 0, NULL), (3, 'B', 7, 3, 'lo');\
         CREATE TABLE bigints (id INTEGER PRIMARY KEY NOT NULL, grp TEXT NOT NULL, v INTEGER NOT NULL);\
         INSERT INTO bigints VALUES (1, 'M', 9223372036854775807), (2, 'M', 9223372036854775807);\
         CREATE TABLE cancel_sum (id INTEGER PRIMARY KEY NOT NULL, v INTEGER NOT NULL);\
         INSERT INTO cancel_sum VALUES (1, 9223372036854775807), (2, 1), (3, -10);\
         CREATE TABLE min_int (id INTEGER PRIMARY KEY NOT NULL, v INTEGER NOT NULL);\
         INSERT INTO min_int VALUES (1, -9223372036854775808);\
         CREATE TABLE flts (id INTEGER PRIMARY KEY NOT NULL, f REAL NOT NULL);\
         INSERT INTO flts VALUES (1, 1e-300), (2, 1e308);",
    )?;

    if let Some(pg) = &pg {
        let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
        let mut pgc = PostgresClient::connect(&pg_uri)?;
        pgc.execute(
        "CREATE TABLE nums (id BIGINT PRIMARY KEY NOT NULL, grp TEXT NOT NULL, x BIGINT NOT NULL, y BIGINT NOT NULL, note TEXT)",
        &[],
    )?;
        for (id, grp, x, y, note) in [
            (1i64, "A", 10i64, 2i64, Some("hi")),
            (2, "A", 5, 0, None),
            (3, "B", 7, 3, Some("lo")),
        ] {
            pgc.execute(
                "INSERT INTO nums VALUES ($1, $2, $3, $4, $5)",
                &[
                    SqlParam::Int(id),
                    SqlParam::Text(grp.to_owned()),
                    SqlParam::Int(x),
                    SqlParam::Int(y),
                    note.map_or(SqlParam::Null, |s| SqlParam::Text(s.to_owned())),
                ],
            )?;
        }
        pgc.execute(
        "CREATE TABLE bigints (id BIGINT PRIMARY KEY NOT NULL, grp TEXT NOT NULL, v BIGINT NOT NULL)",
        &[],
    )?;
        for (id, grp, v) in [(1i64, "M", i64::MAX), (2, "M", i64::MAX)] {
            pgc.execute(
                "INSERT INTO bigints VALUES ($1, $2, $3)",
                &[
                    SqlParam::Int(id),
                    SqlParam::Text(grp.to_owned()),
                    SqlParam::Int(v),
                ],
            )?;
        }
        pgc.execute(
            "CREATE TABLE cancel_sum (id BIGINT PRIMARY KEY NOT NULL, v BIGINT NOT NULL)",
            &[],
        )?;
        for (id, v) in [(1i64, i64::MAX), (2, 1), (3, -10)] {
            pgc.execute(
                "INSERT INTO cancel_sum VALUES ($1, $2)",
                &[SqlParam::Int(id), SqlParam::Int(v)],
            )?;
        }
        pgc.execute(
            "CREATE TABLE min_int (id BIGINT PRIMARY KEY NOT NULL, v BIGINT NOT NULL)",
            &[],
        )?;
        pgc.execute(
            "INSERT INTO min_int VALUES ($1, $2)",
            &[SqlParam::Int(1), SqlParam::Int(i64::MIN)],
        )?;
        pgc.execute(
            "CREATE TABLE flts (id BIGINT PRIMARY KEY NOT NULL, f DOUBLE PRECISION NOT NULL)",
            &[],
        )?;
        for (id, f) in [(1i64, 1e-300f64), (2, 1e308f64)] {
            pgc.execute(
                "INSERT INTO flts VALUES ($1, $2)",
                &[SqlParam::Int(id), SqlParam::Float(f.to_bits())],
            )?;
        }
    }

    let make_lock =
        |engine: &str| -> Result<dana_core::host::lock::SchemaLock, Box<dyn std::error::Error>> {
            let txt = format!(
                "database Store {engine}\n\
             table \"bigints\" {{\n  row []\n  order []\n  id: bigint []\n  grp: text [trusted]\n  v: bigint []\n  key(.id)\n}}\n\
             table \"cancel_sum\" {{\n  row []\n  order []\n  id: bigint []\n  v: bigint []\n  key(.id)\n}}\n\
             table \"flts\" {{\n  row []\n  order []\n  id: bigint []\n  f: double []\n  key(.id)\n}}\n\
             table \"min_int\" {{\n  row []\n  order []\n  id: bigint []\n  v: bigint []\n  key(.id)\n}}\n\
             table \"nums\" {{\n  row []\n  order []\n  id: bigint []\n  grp: text [trusted]\n  x: bigint []\n  y: bigint []\n  note: text? [trusted]\n  key(.id)\n}}\n"
            );
            Ok(parse_lock(txt.as_bytes())?)
        };
    let sq_lock = make_lock("sqlite")?;
    let pg_lock = make_lock("postgres")?;
    let policy_src = "allow read db Store \"nums\" []\n\
                      allow read db Store \"bigints\" []\n\
                      allow read db Store \"cancel_sum\" []\n\
                      allow read db Store \"min_int\" []\n\
                      allow read db Store \"flts\" []\n";
    let policy = parse_policy(policy_src.as_bytes())?;

    let nums_rows = vec![
        Record::Row(vec![
            val_int(1),
            val_txt("A"),
            val_int(10),
            val_int(2),
            val_opt_txt(Some("hi")),
        ]),
        Record::Row(vec![
            val_int(2),
            val_txt("A"),
            val_int(5),
            val_int(0),
            val_opt_txt(None),
        ]),
        Record::Row(vec![
            val_int(3),
            val_txt("B"),
            val_int(7),
            val_int(3),
            val_opt_txt(Some("lo")),
        ]),
    ];

    let sentinel_src = r#"schema Num {
  id: Int
  grp: Text
  x: Int
  y: Int
  note: Text?
  key(.id)
}
source ns = db(Store, "nums") as Num
pipeline p = ns
  |> derive(__dana_ord: 999, __dana_rn: 1, __dana_rm_sum_0: 42)
  |> sort(desc(.id))
  |> dedupe_by(.grp)
  |> window(partition_by: [.grp], order_by: [asc(.id)], rm: rolling_mean(.x, 2))
sink out = stdout from p
"#;
    let unit_sq = check_source(sentinel_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(sentinel_src)))?;
    assert!(
        analyze_program(&unit_sq.program, Some(&sq_lock))
            .groups
            .is_empty()
    );
    let unit_pg = check_source(sentinel_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(sentinel_src)))?;
    assert_eq!(
        analyze_program(&unit_pg.program, Some(&pg_lock))
            .groups
            .len(),
        1
    );
    let oracle_s = oracle_stdout_csv(
        sentinel_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, nums_rows.clone())],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "sent_sq",
        sentinel_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_s, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (vm_pg, push_pg) = run_live_both_modes(
            &dir,
            "sent_pg",
            sentinel_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, vm_pg);
        assert_eq!(vm_pg, push_pg);
    }

    let sum_div_src = r#"schema Num {
  id: Int
  grp: Text
  x: Int
  y: Int
  note: Text?
  key(.id)
}
source ns = db(Store, "nums") as Num
pipeline s1 = ns
  |> group_by(.grp)
  |> summarize(tot: sum(.x))
  |> derive(half: .tot / 2)
pipeline s2 = ns
  |> window(partition_by: [.grp], order_by: [asc(.id)], rs: running_sum(.x))
  |> derive(half_rs: .rs / 2)
  |> select(.id, .rs, .half_rs)
sink o1 = stdout from s1
sink o2 = stdout from s2
"#;
    let unit_pg_sd = check_source(sum_div_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(sum_div_src)))?;
    let plan_pg_sd = analyze_program(&unit_pg_sd.program, Some(&pg_lock));
    assert_eq!(plan_pg_sd.groups.len(), 2);
    assert!(
        plan_pg_sd
            .groups
            .iter()
            .all(|g| g.sql.contains("AS BIGINT"))
    );
    let oracle_sd = oracle_stdout_csv(
        sum_div_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, nums_rows.clone())],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "sd_sq",
        sum_div_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_sd, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "sd_pg",
            sum_div_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    let safe_div_src = r#"schema Num {
  id: Int
  grp: Text
  x: Int
  y: Int
  note: Text?
  key(.id)
}
source ns = db(Store, "nums") as Num
pipeline safe = ns
  |> where(.y != 0)
  |> derive(q: 100 / .y)
  |> where(.q > 10)
  |> select(.id, .q)
sink out = stdout from safe
"#;
    let unit_pg_safe = check_source(safe_div_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(safe_div_src)))?;
    let plan_pg_safe = analyze_program(&unit_pg_safe.program, Some(&pg_lock));
    assert_eq!(plan_pg_safe.groups.len(), 1);
    assert!(plan_pg_safe.groups[0].sql.contains("AS MATERIALIZED"));
    let oracle_safe = oracle_stdout_csv(
        safe_div_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, nums_rows.clone())],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "safe_sq",
        safe_div_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_safe, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "safe_pg",
            safe_div_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    for (tag, bad_src) in [
        (
            "drop_div0",
            r#"schema Num { id: Int grp: Text x: Int y: Int note: Text? key(.id) }
source ns = db(Store, "nums") as Num
pipeline p = ns |> derive(q: 100 / .y) |> select(.id)
sink out = stdout from p"#,
        ),
        (
            "lim0_div0",
            r#"schema Num { id: Int grp: Text x: Int y: Int note: Text? key(.id) }
source ns = db(Store, "nums") as Num
pipeline p = ns |> derive(q: 100 / .y) |> limit(0)
sink out = stdout from p"#,
        ),
        (
            "ovf_add_where",
            r#"schema Big { id: Int grp: Text v: Int key(.id) }
source bs = db(Store, "bigints") as Big
pipeline p = bs |> where((.v + 1) > 0)
sink out = stdout from p"#,
        ),
        (
            "ovf_neg_where",
            r#"schema MinI { id: Int v: Int key(.id) }
source ms = db(Store, "min_int") as MinI
pipeline p = ms |> where((-.v) > 0)
sink out = stdout from p"#,
        ),
        (
            "ovf_flt_where",
            r#"schema Flt { id: Int f: Float key(.id) }
source fs = db(Store, "flts") as Flt
pipeline p = fs |> where((.f * 10.0f) > 0.0f)
sink out = stdout from p"#,
        ),
    ] {
        let (vm_sq, push_sq) = run_live_both_modes_err(
            &dir,
            &format!("{tag}_sq"),
            bad_src,
            policy_src,
            sq_lock.clone(),
            sqlite_path.to_string_lossy().into_owned(),
        )?;
        assert!(vm_sq.is_err(), "{tag} VM SQLite should fail");
        assert!(push_sq.is_err(), "{tag} Pushdown SQLite should fail");
        if let Some(pg) = &pg {
            let (vm_pg, push_pg) = run_live_both_modes_err(
                &dir,
                &format!("{tag}_pg"),
                bad_src,
                policy_src,
                pg_lock.clone(),
                pg.uri_verify_full(),
            )?;
            assert!(vm_pg.is_err(), "{tag} VM PG should fail");
            assert!(push_pg.is_err(), "{tag} Pushdown PG should fail");
        }
    }

    let underflow_src = r#"schema Flt { id: Int f: Float key(.id) }
source fs = db(Store, "flts") as Flt
pipeline p = fs |> where(.id == 1) |> derive(z: .f * .f)
sink out = stdout from p"#;
    let oracle_uf = oracle_stdout_csv(
        underflow_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(
            0,
            vec![
                Record::Row(vec![val_int(1), val_float(1e-300)]),
                Record::Row(vec![val_int(2), val_float(1e308)]),
            ],
        )],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "uf_sq",
        underflow_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_uf, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "uf_pg",
            underflow_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    let split_ok_src = r#"schema Big { id: Int grp: Text v: Int key(.id) }
schema Cancel { id: Int v: Int key(.id) }
source bs = db(Store, "bigints") as Big
source cs = db(Store, "cancel_sum") as Cancel
pipeline p_rm = bs |> window(partition_by: [.grp], order_by: [asc(.id)], rm: rolling_mean(.v, 2))
pipeline p_sum = cs |> summarize(total: sum(.v))
sink o1 = stdout from p_rm
sink o2 = stdout from p_sum"#;
    let unit_sq_sp = check_source(split_ok_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(split_ok_src)))?;
    let plan_sq_sp = analyze_program(&unit_sq_sp.program, Some(&sq_lock));
    assert!(plan_sq_sp.groups.is_empty());
    let unit_pg_sp = check_source(split_ok_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(split_ok_src)))?;
    let plan_pg_sp = analyze_program(&unit_pg_sp.program, Some(&pg_lock));
    assert_eq!(plan_pg_sp.groups.len(), 2);
    assert!(plan_pg_sp.groups.iter().any(|g| !g.post_ops.is_empty()));
    let oracle_sp = oracle_stdout_csv(
        split_ok_src,
        policy_src,
        &sq_lock,
        vec![
            Input::RowsInput(
                0,
                vec![
                    Record::Row(vec![val_int(1), val_txt("M"), val_int(i64::MAX)]),
                    Record::Row(vec![val_int(2), val_txt("M"), val_int(i64::MAX)]),
                ],
            ),
            Input::RowsInput(
                1,
                vec![
                    Record::Row(vec![val_int(1), val_int(i64::MAX)]),
                    Record::Row(vec![val_int(2), val_int(1)]),
                    Record::Row(vec![val_int(3), val_int(-10)]),
                ],
            ),
        ],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "sp_sq",
        split_ok_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_sp, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "sp_pg",
            split_ok_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    let param_order_src = r#"schema Num { id: Int grp: Text x: Int y: Int note: Text? key(.id) }
source ns = db(Store, "nums") as Num
pipeline agg_p = ns
  |> group_by(.grp)
  |> summarize(cd: count_distinct(.note ?? "Z"), tot: sum(.x))
pipeline win_p = ns
  |> window(
       partition_by: [.grp],
       order_by: [asc(.id)],
       prev_n: lag(.note ?? "Z"),
       rm: rolling_mean(.x, 2)
     )
sink o1 = stdout from agg_p
sink o2 = stdout from win_p"#;
    let oracle_po = oracle_stdout_csv(
        param_order_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, nums_rows.clone())],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "po_sq",
        param_order_src,
        policy_src,
        sq_lock.clone(),
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_po, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "po_pg",
            param_order_src,
            policy_src,
            pg_lock.clone(),
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    let shared_read_src = r#"schema Num { id: Int grp: Text x: Int y: Int note: Text? key(.id) }
source ns = db(Store, "nums") as Num
pipeline pushed_p = ns |> where(.id > 1)
pipeline vm_p = ns |> redact(.note)
sink o1 = stdout from pushed_p
sink o2 = stdout from vm_p"#;
    let unit_sr = check_source(shared_read_src.as_bytes(), &policy, Some(&sq_lock))
        .map_err(|d| d.render(Some(shared_read_src)))?;
    let plan_sr = analyze_program(&unit_sr.program, Some(&sq_lock));
    assert!(plan_sr.groups.is_empty());
    let unit_sr_pg = check_source(shared_read_src.as_bytes(), &policy, Some(&pg_lock))
        .map_err(|d| d.render(Some(shared_read_src)))?;
    let plan_sr_pg = analyze_program(&unit_sr_pg.program, Some(&pg_lock));
    assert_eq!(plan_sr_pg.groups.len(), 1);
    assert!(!plan_sr_pg.is_absorbed(0));
    let oracle_sr = oracle_stdout_csv(
        shared_read_src,
        policy_src,
        &sq_lock,
        vec![Input::RowsInput(0, nums_rows)],
    )?;
    let (vm_sq, push_sq) = run_live_both_modes(
        &dir,
        "sr_sq",
        shared_read_src,
        policy_src,
        sq_lock,
        sqlite_path.to_string_lossy().into_owned(),
    )?;
    assert_eq!(oracle_sr, vm_sq);
    assert_eq!(vm_sq, push_sq);
    if let Some(pg) = &pg {
        let (_, push_pg) = run_live_both_modes(
            &dir,
            "sr_pg",
            shared_read_src,
            policy_src,
            pg_lock,
            pg.uri_verify_full(),
        )?;
        assert_eq!(push_sq, push_pg);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

struct NoopSink;

impl LiveSinkWriter for NoopSink {
    fn write_batch(&mut self, _batch: &ColumnBatch) -> Result<(), VmError> {
        Ok(())
    }

    fn finish(self: Box<Self>) -> Result<(), VmError> {
        Ok(())
    }
}

struct SpyHost {
    plan: PlanAnalysis,
    read_calls: Cell<usize>,
    sql_group_calls: Cell<usize>,
}

impl LiveHost for SpyHost {
    fn read_source(
        &self,
        _source_idx: usize,
        _source: &Source,
        _opt: &ParquetScanOpt,
        _callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        self.read_calls.set(self.read_calls.get() + 1);
        Ok(())
    }

    fn open_sink(&mut self, _sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        Ok(Box::new(NoopSink))
    }

    fn secret(&self, _key_name: &str) -> Option<Rc<SecretBuf>> {
        None
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        Some(&self.plan)
    }

    fn execute_sql_group(
        &self,
        _group: &SqlGroup,
        _on_batch: &mut dyn FnMut(ColumnBatch) -> Result<dana_exec::vm::PushFlow, VmError>,
    ) -> Result<(), VmError> {
        self.sql_group_calls.set(self.sql_group_calls.get() + 1);
        Ok(())
    }
}

#[test]
fn shared_base_read_executes_sql_group_without_being_stolen_by_vm()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Store postgres
table "nums" {
  row []
  order []
  id: bigint []
  note: text? [trusted]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(b"allow read db Store \"nums\" []\n")?;
    let src = r#"schema Num {
  id: Int
  note: Text?
  key(.id)
}
source ns = db(Store, "nums") as Num
pipeline pushed_p = ns |> where(.id > 1)
pipeline vm_p = ns |> redact(.note)
sink o1 = stdout from pushed_p
sink o2 = stdout from vm_p"#;
    let unit =
        check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
    let plan = analyze_program(&unit.program, Some(&lock));
    assert_eq!(plan.groups.len(), 1);
    assert!(!plan.is_absorbed(0));

    let mut host = SpyHost {
        plan,
        read_calls: Cell::new(0),
        sql_group_calls: Cell::new(0),
    };
    execute_live_program(&unit.program, &mut host, DEFAULT_BATCH_SIZE)
        .map_err(|e| e.into_message())?;
    assert_eq!(host.read_calls.get(), 1);
    assert_eq!(host.sql_group_calls.get(), 1);
    Ok(())
}

#[test]
fn dead_or_test_only_pipelines_do_not_prevent_read_absorption_or_emit_phantom_groups()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Store postgres
table "nums" {
  row []
  order []
  id: bigint []
  note: text? [trusted]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(b"allow read db Store \"nums\" []\n")?;
    let src = r#"schema Num {
  id: Int
  note: Text?
  key(.id)
}
source ns = db(Store, "nums") as Num
pipeline pushed_p = ns |> where(.id > 1)
pipeline dead_vm = ns |> redact(.note)
pipeline dead_push = ns |> where(.id > 0)
sink o1 = stdout from pushed_p
test "dead_vm_fixture" {
  fake_db(ns, table {
    | id | note |
    | --- | --- |
    | 1 | "x" |
  })
  assert table(dead_vm) == table {
    | id | note |
    | --- | --- |
    | 1 | "[REDACTED]" |
  }
}"#;
    let unit =
        check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
    let plan = analyze_program(&unit.program, Some(&lock));
    assert_eq!(plan.groups.len(), 1);
    assert!(plan.is_absorbed(0));

    let mut host = SpyHost {
        plan,
        read_calls: Cell::new(0),
        sql_group_calls: Cell::new(0),
    };
    execute_live_program(&unit.program, &mut host, DEFAULT_BATCH_SIZE)
        .map_err(|e| e.into_message())?;
    assert_eq!(host.read_calls.get(), 0);
    assert_eq!(host.sql_group_calls.get(), 1);
    Ok(())
}
