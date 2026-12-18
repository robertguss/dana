#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Base, ColGrain, Environment, Field, Gen, Input, Label, Payload, Record, Request,
    Result as IrResult, Risk, ScalarTy, Source, Trust, Value,
};
use dana_core::oracle::eval as oracle_eval;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use dana_exec::secret::SecretBuf;
use dana_exec::vm::batch::{BatchBuilder, ColumnBatch};
use dana_exec::vm::optimize::ParquetScanOpt;
use dana_exec::vm::{
    LiveHost, LiveSinkWriter, PushFlow, SourceCallbacks, VmError, execute_live_program,
};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::rc::Rc;

struct MemHost {
    rows: Vec<Vec<Vec<Value>>>,
    out_rows: Rc<RefCell<Vec<Vec<Value>>>>,
}

struct CollectSink(Rc<RefCell<Vec<Vec<Value>>>>);

impl LiveSinkWriter for CollectSink {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        self.0.borrow_mut().extend(batch.to_rows());
        Ok(())
    }

    fn finish(self: Box<Self>) -> Result<(), VmError> {
        Ok(())
    }
}

impl LiveHost for MemHost {
    fn read_source(
        &self,
        source_idx: usize,
        source: &Source,
        _opt: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        if let Some(on_ok) = callbacks.on_ok {
            for batch in ColumnBatch::from_rows(&source.ty.1.fields, &self.rows[source_idx], 2) {
                if on_ok(batch)? == PushFlow::Done {
                    break;
                }
            }
        }
        Ok(())
    }

    fn open_sink(&mut self, _sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        Ok(Box::new(CollectSink(Rc::clone(&self.out_rows))))
    }

    fn secret(&self, _key_name: &str) -> Option<Rc<SecretBuf>> {
        None
    }
}

fn verify_vm_vs_oracle(
    src: &str,
    lock_src: &[u8],
    policy_src: &[u8],
    data: Vec<Vec<Vec<Payload>>>,
) -> Result<Vec<Vec<Value>>, Box<dyn Error>> {
    let lock = parse_lock(lock_src)?;
    let policy = parse_policy(policy_src)?;
    let unit =
        check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
    let typed_rows: Vec<Vec<Vec<Value>>> = data
        .iter()
        .enumerate()
        .map(|(si, rows)| {
            let cols = &unit.program.sources[si].columns;
            rows.iter()
                .map(|r| {
                    cols.iter()
                        .zip(r)
                        .map(|(c, p)| Value(c.ty, p.clone()))
                        .collect()
                })
                .collect()
        })
        .collect();
    let inputs: Vec<Input> = typed_rows
        .iter()
        .enumerate()
        .map(|(si, rows)| Input::RowsInput(si, rows.iter().cloned().map(Record::Row).collect()))
        .collect();
    let expected = match oracle_eval(Request {
        program: unit.program.clone(),
        context: unit.context.clone(),
        live: Environment {
            inputs,
            permutations: vec![],
            macs: vec![],
        },
        tests: vec![],
    }) {
        IrResult::Ok(_, intents, _) => intents[0].1.clone(),
        IrResult::Error(code, _) => return Err(format!("oracle failed: {code:?}").into()),
    };

    let out_rows = Rc::new(RefCell::new(Vec::new()));
    let mut host = MemHost {
        rows: typed_rows,
        out_rows: Rc::clone(&out_rows),
    };
    execute_live_program(&unit.program, &mut host, 2).map_err(|e| format!("vm failed: {e:?}"))?;
    let actual = out_rows.borrow().clone();
    assert_eq!(actual, expected);
    Ok(actual)
}

#[test]
fn c3_streaming_join_through_summarize_and_diamond_matches_oracle_and_e2e()
-> Result<(), Box<dyn Error>> {
    let lock = br#"file "left.csv" {
  row []
  order []
  id: bigint []
  k: bigint []
  key(.id)
}
file "right.csv" {
  row []
  order []
  k: bigint []
  label: text [trusted]
  key(.k)
}
"#;
    let policy = br#"allow read file "left.csv" []
allow read file "right.csv" []
"#;
    let left_rows: Vec<Vec<Payload>> = vec![
        vec![Payload::Int(1), Payload::Int(10)],
        vec![Payload::Int(2), Payload::Int(10)],
        vec![Payload::Int(3), Payload::Int(20)],
        vec![Payload::Int(4), Payload::Int(30)],
        vec![Payload::Int(5), Payload::Int(30)],
        vec![Payload::Int(6), Payload::Int(30)],
    ];
    let right_rows: Vec<Vec<Payload>> = vec![
        vec![Payload::Int(10), Payload::Text("ten".into())],
        vec![Payload::Int(20), Payload::Text("twenty".into())],
        vec![Payload::Int(30), Payload::Text("thirty".into())],
    ];

    let summarize_where_join = r#"schema L { id: Int k: Int key(.id) }
schema R { k: Int label: Text key(.k) }
source l = file("left.csv") as L
source r = file("right.csv") as R
pipeline p = l.ok
  |> group_by(.k)
  |> summarize(n: count())
  |> where(.n > 0)
  |> join_many_to_one(r.ok, on: .k)
sink out = stdout from p
"#;
    let rows1 = verify_vm_vs_oracle(
        summarize_where_join,
        lock,
        policy,
        vec![left_rows.clone(), right_rows.clone()],
    )?;
    assert_eq!(rows1.len(), 3);

    let summarize_direct_join = r#"schema L { id: Int k: Int key(.id) }
schema R { k: Int label: Text key(.k) }
source l = file("left.csv") as L
source r = file("right.csv") as R
pipeline p = l.ok
  |> group_by(.k)
  |> summarize(n: count())
  |> join_many_to_one(r.ok, on: .k)
sink out = stdout from p
"#;
    let rows2 = verify_vm_vs_oracle(
        summarize_direct_join,
        lock,
        policy,
        vec![left_rows.clone(), right_rows.clone()],
    )?;
    assert_eq!(rows2.len(), 3);

    let sort_summarize_join = r#"schema L { id: Int k: Int key(.id) }
schema R { k: Int label: Text key(.k) }
source l = file("left.csv") as L
source r = file("right.csv") as R
pipeline p = l.ok
  |> sort(desc(.k))
  |> group_by(.k)
  |> summarize(n: count())
  |> join_many_to_one(r.ok, on: .k)
sink out = stdout from p
"#;
    let rows3 = verify_vm_vs_oracle(
        sort_summarize_join,
        lock,
        policy,
        vec![left_rows.clone(), right_rows.clone()],
    )?;
    assert_eq!(rows3.len(), 3);

    let diamond_summarize = r#"schema L { id: Int k: Int key(.id) }
source l = file("left.csv") as L
pipeline agg = l.ok |> group_by(.k) |> summarize(n: count())
pipeline a = agg |> where(.n > 0)
pipeline b = agg |> where(.n > 1) |> rename(m: .n)
pipeline j = a |> join_one(b, on: .k)
sink out = stdout from j
"#;
    let rows_d = verify_vm_vs_oracle(diamond_summarize, lock, policy, vec![left_rows])?;
    assert_eq!(rows_d.len(), 2);

    let dir = TempDir::new("c3_e2e")?;
    fs::write(
        dir.join("left.csv"),
        "id,k\n1,10\n2,10\n3,20\n4,30\n5,30\n6,30\n",
    )?;
    fs::write(
        dir.join("right.csv"),
        "k,label\n10,ten\n20,twenty\n30,thirty\n",
    )?;
    let job1 = dir.join("sum_join.dana");
    fs::write(&job1, summarize_where_join)?;
    let out1 = run_with_config_opts(
        &RunConfig {
            file: job1,
            policy: parse_policy(policy)?,
            lock: Some(parse_lock(lock)?),
            root: Some(dir.path.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        true,
    )?;
    assert!(out1.contains("10,2,ten"), "{out1}");
    assert!(out1.contains("20,1,twenty"), "{out1}");
    assert!(out1.contains("30,3,thirty"), "{out1}");

    let job2 = dir.join("diamond_sum.dana");
    fs::write(&job2, diamond_summarize)?;
    let out2 = run_with_config_opts(
        &RunConfig {
            file: job2,
            policy: parse_policy(policy)?,
            lock: Some(parse_lock(lock)?),
            root: Some(dir.path.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        true,
    )?;
    assert!(out2.contains("10,2,2"), "{out2}");
    assert!(out2.contains("30,3,3"), "{out2}");
    assert!(!out2.contains("20,"), "{out2}");
    Ok(())
}

fn build_two_col_int_double_parquet(
    rows: usize,
    nan_row: Option<usize>,
    extra_col: bool,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let mk_field = |name: &str, base: Base| Field {
        name: name.into(),
        ty: ScalarTy::required(base),
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    };
    let mut fields = vec![mk_field("id", Base::Int), mk_field("score", Base::Float)];
    if extra_col {
        fields.push(mk_field("rogue", Base::Int));
    }
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let mut bb = BatchBuilder::new(tys, rows.max(1));
    for i in 0..rows {
        let f = if nan_row == Some(i) {
            f64::NAN
        } else {
            1.5 + (i as f64)
        };
        let mut row = vec![Payload::Int(i as i64 + 1), Payload::Float(f.to_bits())];
        if extra_col {
            row.push(Payload::Int(i as i64));
        }
        bb.push_payloads(&row);
    }
    let mut writer = ParquetWriter::new(Vec::new(), fields, ParquetCompression::Uncompressed)?;
    if let Some(batch) = bb.flush() {
        writer.write_batch(&batch)?;
    }
    Ok(writer.finish()?)
}

#[test]
fn c4_hostile_files_under_limit_still_fail_past_batch_one() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("c4_files")?;
    let pq_bytes = build_two_col_int_double_parquet(5000, Some(4096), false)?;
    fs::write(dir.join("nan_late.parquet"), pq_bytes)?;

    let mut jsonl = String::new();
    for i in 0..5000 {
        if i == 4096 {
            jsonl.push_str(&format!("{{\"id\":{},\"rogue\":1}}\n", i + 1));
        } else {
            jsonl.push_str(&format!("{{\"id\":{}}}\n", i + 1));
        }
    }
    fs::write(dir.join("extra_late.jsonl"), jsonl)?;

    let lock = parse_lock(
        br#"file "extra_late.jsonl" {
  row []
  order []
  id: bigint []
}
file "nan_late.parquet" {
  row []
  order []
  id: bigint []
  score: double []
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read file "nan_late.parquet" []
allow read file "extra_late.jsonl" []
"#,
    )?;

    let pq_job = dir.join("pq_limit.dana");
    fs::write(
        &pq_job,
        r#"schema Row { id: Int score: Float }
source s = file("nan_late.parquet") as Row
pipeline p = s.ok |> select(.id) |> limit(10)
sink out = stdout from p
"#,
    )?;
    let pq_err = run_with_config_opts(
        &RunConfig {
            file: pq_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.path.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        true,
    )
    .err()
    .ok_or("Parquet unprojected NaN at row 4097 under limit(10) must fail")?;
    assert!(pq_err.contains("non-finite"), "{pq_err}");

    let jsonl_job = dir.join("jsonl_limit.dana");
    fs::write(
        &jsonl_job,
        r#"schema Row { id: Int }
source s = file("extra_late.jsonl", extra_columns: reject) as Row
pipeline p = s.ok |> limit(10)
sink out = stdout from p
"#,
    )?;
    let jsonl_err = run_with_config_opts(
        &RunConfig {
            file: jsonl_job,
            policy,
            lock: Some(lock),
            root: Some(dir.path.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: Default::default(),
        },
        true,
    )
    .err()
    .ok_or("JSONL extra_columns: reject rogue key at row 4097 under limit(10) must fail")?;
    assert!(
        jsonl_err.contains("unknown") || jsonl_err.contains("extra") || jsonl_err.contains("rogue"),
        "{jsonl_err}"
    );
    Ok(())
}

#[test]
fn h7_sqlite_sum_overflow_past_batch_one_under_limit_fails_both_planner_modes()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h7_sqlite")?;
    let db_path = dir.join("ovf.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE grp_vals (id BIGINT PRIMARY KEY NOT NULL, k BIGINT NOT NULL, v BIGINT NOT NULL); BEGIN;",
    )?;
    let mut id = 1i64;
    for k in 1..=5000i64 {
        if k == 4097 {
            conn.execute_batch(&format!(
                "INSERT INTO grp_vals VALUES ({id}, {k}, 9000000000000000000);"
            ))?;
            id += 1;
            conn.execute_batch(&format!(
                "INSERT INTO grp_vals VALUES ({id}, {k}, 9000000000000000000);"
            ))?;
            id += 1;
        } else {
            conn.execute_batch(&format!("INSERT INTO grp_vals VALUES ({id}, {k}, 1);"))?;
            id += 1;
        }
    }
    conn.execute_batch("COMMIT;")?;
    drop(conn);

    let lock = parse_lock(
        br#"database App sqlite
table "grp_vals" {
  row []
  order []
  id: bigint []
  k: bigint []
  v: bigint []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(br#"allow read db App "grp_vals" []"#)?;
    let job = dir.join("sum_limit.dana");
    fs::write(
        &job,
        r#"schema Row { id: Int k: Int v: Int key(.id) }
source s = db(App, "grp_vals") as Row
pipeline p = s |> group_by(.k) |> summarize(tot: sum(.v)) |> limit(1)
sink out = stdout from p
"#,
    )?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: None,
        db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    for pushdown in [false, true] {
        let err = run_with_config_opts(&cfg, pushdown)
            .err()
            .ok_or(format!(
                "SQLite grouped sum overflow at group 4097 under limit(1) must fail (pushdown={pushdown})"
            ))?;
        assert!(
            err.contains("overflow") || err.contains("arithmetic"),
            "pushdown={pushdown}: {err}"
        );
    }
    Ok(())
}
