#![forbid(unsafe_code)]

use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Environment, Input, Payload, Record, Request, Result as IrResult, Source, Value,
};
use dana_core::oracle::eval as oracle_eval;
use dana_exec::ffi::SecretBuf;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use dana_exec::vm::batch::ColumnBatch;
use dana_exec::vm::optimize::ParquetScanOpt;
use dana_exec::vm::{
    LiveHost, LiveSinkWriter, PushFlow, SourceCallbacks, VmError, execute_live_program,
};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dana_r2_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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
        dir.0.join("left.csv"),
        "id,k\n1,10\n2,10\n3,20\n4,30\n5,30\n6,30\n",
    )?;
    fs::write(
        dir.0.join("right.csv"),
        "k,label\n10,ten\n20,twenty\n30,thirty\n",
    )?;
    let job1 = dir.0.join("sum_join.dana");
    fs::write(&job1, summarize_where_join)?;
    let out1 = run_with_config_opts(
        &RunConfig {
            file: job1,
            policy: parse_policy(policy)?,
            lock: Some(parse_lock(lock)?),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )?;
    assert!(out1.contains("10,2,ten"), "{out1}");
    assert!(out1.contains("20,1,twenty"), "{out1}");
    assert!(out1.contains("30,3,thirty"), "{out1}");

    let job2 = dir.0.join("diamond_sum.dana");
    fs::write(&job2, diamond_summarize)?;
    let out2 = run_with_config_opts(
        &RunConfig {
            file: job2,
            policy: parse_policy(policy)?,
            lock: Some(parse_lock(lock)?),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )?;
    assert!(out2.contains("10,2,2"), "{out2}");
    assert!(out2.contains("30,3,3"), "{out2}");
    assert!(!out2.contains("20,"), "{out2}");
    Ok(())
}
