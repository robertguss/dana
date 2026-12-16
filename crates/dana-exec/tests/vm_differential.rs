#![forbid(unsafe_code)]

#[path = "vm_differential/cases.rs"]
mod cases;
#[path = "vm_differential/limit_cancellation.rs"]
mod limit_cancellation;
#[path = "common/parquet.rs"]
mod parquet_test;
#[path = "common/repo.rs"]
mod repo;
#[path = "vm_differential/streaming_joins.rs"]
mod streaming_joins;
#[path = "common/temp.rs"]
pub(crate) mod temp;
#[path = "vm_differential/windows.rs"]
mod windows;

use dana_core::ir::*;
use dana_core::oracle;
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::stream_parquet_source;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::vm;
use dana_exec::vm::batch::{BatchBuilder, ColumnBatch, batches_to_rows};
use dana_exec::vm::optimize::optimize_parquet_read;
use parquet_test::read_parquet_fields;
use std::error::Error;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::result::Result;
use std::sync::atomic::{AtomicU64, Ordering};

static CASE_ID: AtomicU64 = AtomicU64::new(0);

fn ensure_lean_bin() -> Result<PathBuf, Box<dyn Error>> {
    let p = repo::repo_root().join("formal/.lake/build/bin/danacore");
    if p.exists() {
        return Ok(p);
    }
    Err("missing formal/.lake/build/bin/danacore; run `make lean-bin` first".into())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FailureStage {
    Check,
    Admission,
    Vm,
}

type FixtureResult = Result<(Vec<Bag>, Vec<Intent>, Vec<bool>), (FailureStage, Code)>;

fn live_fixture_result(
    Request {
        program,
        context,
        live: env,
        tests,
    }: &Request,
    batch_size: usize,
) -> FixtureResult {
    use vm::fixtures::{
        FixtureBindings, collect_fixture_outputs, fixture_intent, observation_sink, run_fixture,
    };
    check::check(program, Some(context)).map_err(|c| (FailureStage::Check, c))?;
    if env.inputs.len() != program.sources.len() || tests.len() != program.tests.len() {
        return Err((FailureStage::Check, Code::Invalid));
    }

    let inputs = program
        .sources
        .iter()
        .zip(&env.inputs)
        .enumerate()
        .map(|(i, (source, Input::RowsInput(index, rows)))| {
            if i != *index {
                return Err((FailureStage::Check, Code::Invalid));
            }
            oracle::admission::admit(source, rows.iter().cloned())
                .map(Some)
                .map_err(|c| (FailureStage::Admission, c))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut observed = program.clone();
    observed
        .sinks
        .extend((0..program.plans.len()).map(|step| observation_sink(program, step)));
    let mut outputs = collect_fixture_outputs(
        &observed,
        &inputs,
        FixtureBindings::Replay(env),
        batch_size,
        false,
    )
    .map_err(|c| (FailureStage::Vm, c))?;
    let bags = outputs
        .split_off(program.sinks.len())
        .into_iter()
        .enumerate()
        .collect();
    let intents = program
        .sinks
        .iter()
        .zip(&outputs)
        .enumerate()
        .map(|(i, (s, rows))| fixture_intent(i, s, rows))
        .collect::<Parsed<Vec<_>>>()
        .map_err(|c| (FailureStage::Vm, c))?;
    for (test, env) in program.tests.iter().zip(tests) {
        run_fixture(program, test, Some(env), batch_size).map_err(|c| (FailureStage::Vm, c))?;
    }
    Ok((bags, intents, vec![true; tests.len()]))
}

pub(crate) fn assert_three_way_outcome(
    lean_bin: &Path,
    req: &Request,
) -> Result<Option<(FailureStage, Code)>, Box<dyn Error>> {
    let id = CASE_ID.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!("dana-vm-diff-{}-{id}", std::process::id()));
    fs::create_dir_all(&tmp_dir)?;
    let case_path = tmp_dir.join("case.sexpr");
    fs::write(&case_path, encode(req))?;

    let lean_out = Command::new(lean_bin)
        .arg("eval")
        .arg(&case_path)
        .output()?;
    let _ = fs::remove_dir_all(&tmp_dir);
    let lean_stdout = String::from_utf8(lean_out.stdout)?;

    let o_res = oracle::eval(req.clone());
    let o_wire = String::from_utf8(encode(&o_res))?;
    let expected_exit = i32::from(matches!(o_res, dana_core::ir::Result::Error(..)));
    assert_eq!(lean_out.status.code(), Some(expected_exit));
    assert_eq!(lean_stdout, o_wire, "Lean != Oracle:\n{}", req.render());
    let mut final_err: Option<(FailureStage, Code)> = None;
    for batch_size in [2048, 3] {
        let outcome = live_fixture_result(req, batch_size);
        match (&o_res, outcome) {
            (dana_core::ir::Result::Ok(..), Ok((bags, intents, tests))) => {
                assert_eq!(
                    encode(&dana_core::ir::Result::Ok(bags, intents, tests)),
                    o_wire.as_bytes()
                );
            }
            (dana_core::ir::Result::Error(expected, _), Err((stage, actual))) => {
                assert_eq!(*expected, actual);
                if let Some(prev) = final_err {
                    assert_eq!(prev, (stage, *expected));
                }
                final_err = Some((stage, *expected));
            }
            _ => {
                return Err(format!(
                    "VM({batch_size}) disagrees with the oracle for {}",
                    req.render()
                )
                .into());
            }
        }
    }
    Ok(final_err)
}

pub(crate) fn assert_three_way_ok(lean_bin: &Path, req: &Request) -> Result<(), Box<dyn Error>> {
    match assert_three_way_outcome(lean_bin, req)? {
        None => Ok(()),
        Some((stage, code)) => Err(format!(
            "expected Ok from Lean/Oracle/VM, got {stage:?}({code:?}) for {}",
            req.render()
        )
        .into()),
    }
}

pub(crate) fn assert_three_way_err(
    lean_bin: &Path,
    req: &Request,
    expected_stage: FailureStage,
    expected: Code,
) -> Result<(), Box<dyn Error>> {
    match assert_three_way_outcome(lean_bin, req)? {
        Some((stage, actual)) if stage == expected_stage && actual == expected => Ok(()),
        other => Err(format!(
            "expected {expected_stage:?}({expected:?}) from Lean/Oracle/VM, got {other:?} for {}",
            req.render()
        )
        .into()),
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next() % span) as i64
    }
}

#[test]
fn three_way_curated_examples_and_all_ops() -> Result<(), Box<dyn Error>> {
    let lean = ensure_lean_bin()?;
    cases::test_examples_three_way(&lean)?;
    cases::test_all_error_codes_three_way(&lean)?;
    cases::test_all_ops_coverage_three_way(&lean)?;
    Ok(())
}

#[test]
fn three_way_randomized_scalar_and_relational_plans() -> Result<(), Box<dyn Error>> {
    let lean = ensure_lean_bin()?;
    let mut rng = Rng(0x55AA_1234_9988_7766);
    let mut ok_trials = 0usize;
    let mut arith_trials = 0usize;

    for trial in 0..80usize {
        let mut req = cases::base_request();
        let l = check::bottom();
        let int_ty = ScalarTy::optional(Base::Int);
        let bool_ty = ScalarTy::required(Base::Bool);
        let grp_ty = ScalarTy::required(Base::Text);

        req.program.sources[0].columns = vec![
            Column {
                name: "x".into(),
                raw: "x".into(),
                ty: int_ty,
                label: l.clone(),
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "g".into(),
                raw: "g".into(),
                ty: grp_ty,
                label: l.clone(),
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "w".into(),
                raw: "w".into(),
                ty: int_ty,
                label: l.clone(),
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
        ];
        let orig = vec![Origin {
            plan: 0,
            stream: 0,
            determinant: vec![],
        }];
        let fields = vec![
            Field {
                name: "x".into(),
                ty: int_ty,
                label: l.clone(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: orig.clone(),
                },
                generation: Gen::Raw,
            },
            Field {
                name: "g".into(),
                ty: grp_ty,
                label: l.clone(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: orig.clone(),
                },
                generation: Gen::Raw,
            },
            Field {
                name: "w".into(),
                ty: int_ty,
                label: l.clone(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: orig,
                },
                generation: Gen::Raw,
            },
        ];
        let in_t = TableTy {
            fields: fields.clone(),
            membership: l.clone(),
            order: l.clone(),
            grain: Grain {
                keys: vec![],
                singleton: false,
            },
            outcome: l.clone(),
        };
        req.program.sources[0].ty.1 = in_t.clone();
        req.program.plans = vec![Plan(in_t.clone(), Op::Read(0, Arm::Ok))];

        let row_cnt = (rng.next() % 18) as usize;
        let mut rows = Vec::with_capacity(row_cnt);
        let groups = ["a", "b", "c"];
        for _ in 0..row_cnt {
            let xv = if rng.next().is_multiple_of(5) {
                Payload::None
            } else {
                Payload::Int(rng.range(-8, 12))
            };
            let gv = Payload::Text(groups[(rng.next() % 3) as usize].into());
            let wv = if rng.next().is_multiple_of(6) {
                Payload::None
            } else {
                Payload::Int(rng.range(-4, 5))
            };
            rows.push(Record::Row(vec![
                Value(int_ty, xv),
                Value(grp_ty, gv),
                Value(int_ty, wv),
            ]));
        }
        req.live.inputs = vec![Input::RowsInput(0, rows)];

        let thresh = rng.range(-5, 6);
        let fx = Expr {
            ty: int_ty,
            label: l.clone(),
            failure: l.clone(),
            grain: fields[0].grain.clone(),
            term: Term::Field("x".into()),
        };
        let fw = Expr {
            ty: int_ty,
            label: l.clone(),
            failure: l.clone(),
            grain: fields[2].grain.clone(),
            term: Term::Field("w".into()),
        };
        let lit_t = Expr {
            ty: ScalarTy::required(Base::Int),
            label: l.clone(),
            failure: l.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Lit(Value(ScalarTy::required(Base::Int), Payload::Int(thresh))),
        };
        let lit_0 = Expr {
            ty: ScalarTy::required(Base::Int),
            label: l.clone(),
            failure: l.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Lit(Value(ScalarTy::required(Base::Int), Payload::Int(0))),
        };

        let cmp_op = [Binary::Gt, Binary::Le, Binary::Eq, Binary::Ne][trial % 4];
        let mut pred = match cmp_op {
            Binary::Eq | Binary::Ne => Expr {
                ty: bool_ty,
                label: l.clone(),
                failure: l.clone(),
                grain: fields[0].grain.clone(),
                term: Term::Bin(cmp_op, Box::new(fx.clone()), Box::new(lit_t)),
            },
            _ => {
                let pred_cmp = Expr {
                    ty: ScalarTy::optional(Base::Bool),
                    label: l.clone(),
                    failure: l.clone(),
                    grain: fields[0].grain.clone(),
                    term: Term::Bin(cmp_op, Box::new(fx.clone()), Box::new(lit_t)),
                };
                Expr {
                    ty: bool_ty,
                    label: l.clone(),
                    failure: l.clone(),
                    grain: fields[0].grain.clone(),
                    term: Term::Bin(
                        Binary::Default,
                        Box::new(pred_cmp),
                        Box::new(Expr {
                            ty: bool_ty,
                            label: l.clone(),
                            failure: l.clone(),
                            grain: ColGrain {
                                risk: Risk::Current,
                                origins: vec![],
                            },
                            term: Term::Lit(Value(bool_ty, Payload::Bool(false))),
                        }),
                    ),
                }
            }
        };
        expr::annotate(&mut pred, &in_t.fields).map_err(|c| format!("{c:?}"))?;
        let where_op = Op::Where(0, pred);
        let where_t = plan::infer(&req.program, 1, &where_op).map_err(|c| format!("{c:?}"))?;
        req.program.plans.push(Plan(where_t.clone(), where_op));

        let denom = if trial.is_multiple_of(13) {
            fw.clone()
        } else {
            Expr {
                ty: ScalarTy::required(Base::Int),
                label: l.clone(),
                failure: l.clone(),
                grain: fields[2].grain.clone(),
                term: Term::Bin(
                    Binary::Add,
                    Box::new(Expr {
                        ty: ScalarTy::required(Base::Int),
                        label: l.clone(),
                        failure: l.clone(),
                        grain: fields[2].grain.clone(),
                        term: Term::Bin(
                            Binary::Default,
                            Box::new(fw.clone()),
                            Box::new(lit_0.clone()),
                        ),
                    }),
                    Box::new(Expr {
                        ty: ScalarTy::required(Base::Int),
                        label: l.clone(),
                        failure: l.clone(),
                        grain: ColGrain {
                            risk: Risk::Current,
                            origins: vec![],
                        },
                        term: Term::Lit(Value(ScalarTy::required(Base::Int), Payload::Int(10))),
                    }),
                ),
            }
        };
        let mut div_e = Expr {
            ty: int_ty,
            label: l.clone(),
            failure: l.clone(),
            grain: fields[0].grain.clone(),
            term: Term::Bin(Binary::Div, Box::new(fx.clone()), Box::new(denom)),
        };
        expr::annotate(&mut div_e, &where_t.fields).map_err(|c| format!("{c:?}"))?;
        let derive_op = Op::Derive(1, vec![("z".into(), div_e)]);
        let d_t = plan::infer(&req.program, 2, &derive_op).map_err(|c| format!("{c:?}"))?;
        req.program.plans.push(Plan(d_t, derive_op));

        let sum_op = Op::Summarize(
            2,
            vec!["g".into()],
            vec![
                ("cnt".into(), Agg::Count),
                ("sx".into(), Agg::Sum(fx.clone())),
                ("mx".into(), Agg::Mean(fx.clone())),
                ("vx".into(), Agg::Variance(fx)),
            ],
        );
        let sum_ty = plan::infer(&req.program, 3, &sum_op).map_err(|c| format!("{c:?}"))?;
        req.program.plans.push(Plan(sum_ty, sum_op));

        let lim = (rng.next() % 5) + 1;
        let sort_op = Op::Sort(3, vec![Order::Desc("cnt".into()), Order::Asc("g".into())]);
        let sort_ty = plan::infer(&req.program, 4, &sort_op).map_err(|c| format!("{c:?}"))?;
        req.program.plans.push(Plan(sort_ty, sort_op));

        let limit_op = Op::Limit(4, lim as usize);
        let limit_ty = plan::infer(&req.program, 5, &limit_op).map_err(|c| format!("{c:?}"))?;
        req.program.plans.push(Plan(limit_ty, limit_op));

        match assert_three_way_outcome(&lean, &req)? {
            None => ok_trials += 1,
            Some((FailureStage::Vm, Code::Arithmetic)) => arith_trials += 1,
            Some(other) => {
                return Err(format!("trial {trial} returned unexpected error {other:?}").into());
            }
        }
    }
    assert!(
        ok_trials >= 60,
        "expected >=60 Ok randomized trials, got {ok_trials} ok and {arith_trials} arithmetic"
    );
    assert!(
        arith_trials >= 1,
        "expected >=1 Arithmetic randomized trial, got 0"
    );
    Ok(())
}

#[test]
fn parquet_projection_matches_oracle_full_scan() -> Result<(), Box<dyn Error>> {
    let pol = dana_core::host::policy::parse_policy(
        b"
allow read file \"events.parquet\" []
allow write file \"out.parquet\" []
allow export file \"out.parquet\" []
",
    )
    .map_err(|e| e.to_string())?;
    let lock = dana_core::host::lock::parse_lock(
        b"
file \"events.parquet\" {
  row []
  order []
  id: bigint []
  grp: text [trusted]
  amt: bigint []
  note: text [trusted]
}
",
    )
    .map_err(|e| e.to_string())?;
    let src_code = b"
schema Ev {
  id: Int
  grp: Text
  amt: Int
  note: Text
}
source ev = file(\"events.parquet\") as Ev
pipeline q = ev.ok
  |> where(.id >= 200)
  |> select(.grp, .amt)
  |> group_by(.grp)
  |> summarize(total: sum(.amt))
  |> sort(asc(.grp))
sink out_f = file(\"out.parquet\") from q
";
    let mut unit = dana_core::frontend::check_source(src_code, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;
    unit.context.export_enabled = true;

    let src_fields = unit.program.sources[0].ty.1.fields.clone();
    let tys: Vec<ScalarTy> = src_fields.iter().map(|f| f.ty).collect();
    let mut buf = Vec::new();
    let mut all_recs = Vec::new();
    {
        let mut pw = ParquetWriter::new(&mut buf, src_fields.clone(), ParquetCompression::Zstd)?;
        for rg_idx in 0..4i64 {
            let mut bb = BatchBuilder::new(tys.clone(), 8);
            for r in 0..5i64 {
                let id = rg_idx * 100 + r;
                let grp = format!("g{}", r % 2);
                let amt = id + 10;
                let note = format!("row_{id}");
                let payloads = [
                    Payload::Int(id),
                    Payload::Text(grp),
                    Payload::Int(amt),
                    Payload::Text(note),
                ];
                bb.push_payloads(&payloads);
                all_recs.push(Record::Row(
                    src_fields
                        .iter()
                        .zip(payloads)
                        .map(|(f, p)| Value(f.ty, p))
                        .collect(),
                ));
            }
            if let Some(b) = bb.flush() {
                pw.write_batch(&b)?;
            }
            pw.flush_row_group()?;
        }
        pw.finish()?;
    }

    let opt = optimize_parquet_read(&unit.program, 0);
    assert_eq!(opt.projected_source_cols, Some(vec![0, 1, 2]));

    let full_b;
    let mut proj_b = Vec::new();
    let mut bad_b = Vec::new();
    {
        let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
            proj_b.push(b);
            Ok(())
        };
        let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
            bad_b.push(b);
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: false,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        let mut cur = Cursor::new(&buf);
        stream_parquet_source(
            &mut cur,
            &unit.program.sources[0],
            opt.projected_source_cols.as_deref(),
            &mut sinks,
        )?;
        let mut cur2 = Cursor::new(&buf);
        full_b = read_parquet_fields(&mut cur2, &src_fields)?;
    }

    let projected_all: Vec<_> = batches_to_rows(&full_b)
        .into_iter()
        .map(|mut row| {
            row.truncate(3);
            row
        })
        .collect();
    assert_eq!(batches_to_rows(&proj_b), projected_all);

    let records = batches_to_rows(&full_b)
        .into_iter()
        .map(Record::Row)
        .collect();
    assert_eq!(all_recs, records);
    assert_three_way_ok(
        &ensure_lean_bin()?,
        &unit.to_request(
            Environment {
                inputs: vec![Input::RowsInput(0, records)],
                permutations: vec![],
                macs: vec![],
            },
            unit.context.export_enabled,
        ),
    )?;
    verify_live_vm_parquet_rename_union_and_fanout(&buf, &src_fields)?;
    Ok(())
}

struct MemSink(std::rc::Rc<std::cell::RefCell<Vec<ColumnBatch>>>);

impl dana_exec::vm::LiveSinkWriter for MemSink {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), dana_exec::vm::VmError> {
        if !batch.is_empty() {
            self.0.borrow_mut().push(batch.clone());
        }
        Ok(())
    }

    fn finish(self: Box<Self>) -> Result<(), dana_exec::vm::VmError> {
        Ok(())
    }
}

struct MemParquetHost<'a> {
    parquet_bytes: &'a [u8],
    sink_outs: Vec<std::rc::Rc<std::cell::RefCell<Vec<ColumnBatch>>>>,
}

impl dana_exec::vm::LiveHost for MemParquetHost<'_> {
    fn read_source(
        &self,
        _source_idx: usize,
        source: &Source,
        opt: &dana_exec::vm::optimize::ParquetScanOpt,
        callbacks: dana_exec::vm::SourceCallbacks<'_>,
    ) -> Result<(), dana_exec::vm::VmError> {
        let mut on_ok_cb = callbacks.on_ok;
        let mut on_bad_cb = callbacks.on_bad;
        let collect_ok = on_ok_cb.is_some();
        let collect_bad = on_bad_cb.is_some();
        let mut ok_fn = |b: ColumnBatch| -> Result<dana_exec::vm::PushFlow, String> {
            if let Some(f) = on_ok_cb.as_deref_mut() {
                return f(b).map_err(dana_exec::vm::VmError::into_message);
            }
            Ok(dana_exec::vm::PushFlow::Continue)
        };
        let mut bad_fn = |b: ColumnBatch| -> Result<(), String> {
            if let Some(f) = on_bad_cb.as_deref_mut() {
                f(b).map_err(dana_exec::vm::VmError::into_message)?;
            }
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok,
            collect_bad,
            on_ok: &mut ok_fn,
            on_bad: &mut bad_fn,
        };
        let mut cur = Cursor::new(self.parquet_bytes);
        stream_parquet_source(
            &mut cur,
            source,
            opt.projected_source_cols.as_deref(),
            &mut sinks,
        )
        .map_err(dana_exec::vm::VmError::Host)
    }

    fn open_sink(
        &mut self,
        sink_idx: usize,
    ) -> Result<Box<dyn dana_exec::vm::LiveSinkWriter>, dana_exec::vm::VmError> {
        Ok(Box::new(MemSink(std::rc::Rc::clone(
            &self.sink_outs[sink_idx],
        ))))
    }

    fn secret(&self, _key_name: &str) -> Option<std::rc::Rc<dana_exec::ffi::SecretBuf>> {
        None
    }
}

fn verify_live_vm_parquet_rename_union_and_fanout(
    parquet_bytes: &[u8],
    _src_fields: &[Field],
) -> Result<(), Box<dyn Error>> {
    let pol = dana_core::host::policy::parse_policy(
        b"
allow read file \"events.parquet\" []
",
    )
    .map_err(|e| e.to_string())?;
    let lock = dana_core::host::lock::parse_lock(
        b"
file \"events.parquet\" {
  row []
  order []
  id: bigint [person_id]
  grp: text [trusted]
  amt: bigint []
  note: text [trusted]
}
",
    )
    .map_err(|e| e.to_string())?;

    let rename_code = b"
schema Ev { id: Int grp: Text amt: Int note: Text }
source ev = file(\"events.parquet\") as Ev
pipeline p = ev.ok |> rename(renamed_amt: .amt) |> select(.grp, .renamed_amt) |> sort(asc(.grp), asc(.renamed_amt))
sink o = stdout from p
";
    let rename_unit = dana_core::frontend::check_source(rename_code, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;
    let rename_opt = optimize_parquet_read(&rename_unit.program, 0);
    assert_eq!(rename_opt.projected_source_cols, Some(vec![1, 2]));
    let s0 = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let mut host = MemParquetHost {
        parquet_bytes,
        sink_outs: vec![std::rc::Rc::clone(&s0)],
    };
    dana_exec::vm::execute_live_program(&rename_unit.program, &mut host, 4)
        .map_err(dana_exec::vm::VmError::into_message)?;
    assert_eq!(batches_to_rows(&s0.borrow()).len(), 20);

    let union_fanout_code = b"
schema Ev { id: Int grp: Text amt: Int note: Text }
source ev = file(\"events.parquet\") as Ev
pipeline base = ev.ok
pipeline b1 = base |> where(.id == 0)
pipeline b2 = base |> where(.id == 300)
pipeline u = b1 |> union(b2) |> select(.id) |> sort(asc(.id))
pipeline summed = base |> group_by(.grp) |> summarize(n: count(), tot: sum(.amt))
pipeline sup = summed |> suppress_small_groups(min: 5, distinct_by: .id)
pipeline unsup = summed |> where(.n >= 1) |> sort(asc(.grp))
sink o1 = stdout from u
sink o2 = stdout from sup
sink o3 = stdout from unsup
";
    let uf_unit = dana_core::frontend::check_source(union_fanout_code, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;
    let outs: Vec<_> = (0..3)
        .map(|_| std::rc::Rc::new(std::cell::RefCell::new(Vec::new())))
        .collect();
    let mut host2 = MemParquetHost {
        parquet_bytes,
        sink_outs: outs.clone(),
    };
    dana_exec::vm::execute_live_program(&uf_unit.program, &mut host2, 3)
        .map_err(dana_exec::vm::VmError::into_message)?;
    let u_rows = batches_to_rows(&outs[0].borrow());
    assert_eq!(u_rows.len(), 2);
    assert_eq!(u_rows[0][0].1, Payload::Int(0));
    assert_eq!(u_rows[1][0].1, Payload::Int(300));
    assert_eq!(batches_to_rows(&outs[1].borrow()).len(), 2);
    assert_eq!(batches_to_rows(&outs[2].borrow()).len(), 2);
    Ok(())
}
