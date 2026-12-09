#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::rel::eval_shuffle_checked;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, VmError, execute_live_program};
use dana_core::frontend::{
    BundleDiagnostic, Diagnostic, SourceBundle, SourceMap, TestSummary, check_bundle,
};
use dana_core::host::{lock::SchemaLock, policy::Policy};
use dana_core::ir::fixtures::reachable;
use dana_core::ir::{
    Assertion, Code, Destination, Environment, Fake, Input, MacEntry, Parsed, Payload, Program,
    Record, Sink, SinkTy, Source, TableTy, Test, Wire,
};
use dana_core::oracle::{
    admission::admit, fixtures::table, plan::Rows, scalar::eval_expr, sink::intent,
};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

pub enum FixtureBindings<'a> {
    Local(&'a [Fake]),
    Replay(&'a Environment),
}

struct FixtureHost<'a> {
    inputs: &'a [Option<[Rows; 2]>],
    outputs: Vec<Rc<RefCell<Rows>>>,
    bindings: FixtureBindings<'a>,
    batch_size: usize,
    test_mode: bool,
}

struct FixtureSink(Rc<RefCell<Rows>>);

impl LiveSinkWriter for FixtureSink {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        self.0.borrow_mut().extend(batch.to_rows());
        Ok(())
    }

    fn finish(self: Box<Self>) -> Result<(), VmError> {
        Ok(())
    }
}

impl LiveHost for FixtureHost<'_> {
    fn read_source(
        &self,
        index: usize,
        source: &Source,
        _: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        let Some([ok, bad]) = self.inputs.get(index).and_then(Option::as_ref) else {
            return Err(Code::Invalid.into());
        };
        if let Some(push) = callbacks.on_ok {
            for batch in ColumnBatch::from_rows(&source.ty.1.fields, ok, self.batch_size) {
                push(batch)?;
            }
        }
        if let Some(push) = callbacks.on_bad {
            let ty = source.ty.2.as_ref().ok_or(Code::Invalid)?;
            for batch in ColumnBatch::from_rows(&ty.fields, bad, self.batch_size) {
                push(batch)?;
            }
        }
        Ok(())
    }

    fn open_sink(&mut self, index: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        Ok(Box::new(FixtureSink(Rc::clone(&self.outputs[index]))))
    }

    fn secret(&self, name: &str) -> Option<Rc<SecretBuf>> {
        let FixtureBindings::Local(fakes) = self.bindings else {
            return None;
        };
        fakes.iter().find_map(|f| match f {
            Fake::Secret(key, value) if key == name => {
                Some(Rc::new(SecretBuf::new(value.as_bytes().to_vec())))
            }
            _ => None,
        })
    }

    fn macs(&self) -> Option<Rc<[MacEntry]>> {
        match self.bindings {
            FixtureBindings::Local(_) => None,
            FixtureBindings::Replay(env) => Some(Rc::from(env.macs.as_slice())),
        }
    }

    fn shuffle(
        &self,
        step: usize,
        batches: &[ColumnBatch],
        ty: &TableTy,
        batch_size: usize,
    ) -> Result<Vec<ColumnBatch>, VmError> {
        if self.test_mode {
            return Ok(batches.to_vec());
        }
        let FixtureBindings::Replay(env) = self.bindings else {
            return Err(Code::Invalid.into());
        };
        let len = batches.iter().map(|batch| batch.len).sum::<usize>();
        let mut schedules = env
            .permutations
            .iter()
            .filter(|(i, n, _)| *i == step && *n == len);
        let (_, _, permutation) = schedules.next().ok_or(Code::Invalid)?;
        if schedules.next().is_some() {
            return Err(Code::Invalid.into());
        }
        Ok(eval_shuffle_checked(batches, ty, permutation, batch_size)?)
    }
}

pub fn collect_fixture_outputs(
    p: &Program,
    inputs: &[Option<[Rows; 2]>],
    bindings: FixtureBindings<'_>,
    batch_size: usize,
    test_mode: bool,
) -> Parsed<Vec<Rows>> {
    let mut host = FixtureHost {
        inputs,
        outputs: p.sinks.iter().map(|_| Rc::default()).collect(),
        bindings,
        batch_size,
        test_mode,
    };
    execute_live_program(p, &mut host, batch_size).map_err(VmError::into_code)?;
    Ok(host.outputs.into_iter().map(|rows| rows.take()).collect())
}

pub fn observation_sink(p: &Program, step: usize) -> Sink {
    Sink {
        name: String::new(),
        ty: SinkTy(Destination::Stdout, p.plans[step].0.clone(), vec![]),
        plan: step,
    }
}

pub use dana_core::oracle::sink::intent as fixture_intent;

pub fn run_fixture(
    p: &Program,
    test: &Test,
    replay: Option<&Environment>,
    batch_size: usize,
) -> Parsed<()> {
    let mut inputs = vec![None; p.sources.len()];
    let mut supplied = replay.map(|env| env.inputs.iter());
    for (index, source) in p.sources.iter().enumerate() {
        let Some(expr_rows) = test.1.iter().find_map(|fake| match fake {
            Fake::Rows(i, rows) if *i == index => Some(rows),
            _ => None,
        }) else {
            continue;
        };
        let records: Vec<_> = table(expr_rows, &source.ty.1)?
            .into_iter()
            .map(Record::Row)
            .collect();
        if let Some(supplied) = &mut supplied {
            let Some(Input::RowsInput(i, actual)) = supplied.next() else {
                return Err(Code::Invalid);
            };
            if *i != index || *actual != records {
                return Err(Code::Invalid);
            }
        }
        inputs[index] = Some(admit(source, records.into_iter())?);
    }
    if supplied.is_some_and(|mut records| records.next().is_some())
        || replay.is_some_and(|env| {
            env.permutations
                .iter()
                .any(|(_, n, rows)| !rows.iter().copied().eq(0..*n))
        })
    {
        return Err(Code::Invalid);
    }

    let needed = reachable(p, test);
    let mut fixture = Program {
        tags: p.tags.clone(),
        sources: p.sources.clone(),
        plans: p.plans.clone(),
        sinks: vec![],
        tests: vec![],
    };
    let sinks = p.sinks.iter().filter(|s| needed.contains(&s.plan));
    fixture.sinks.extend(sinks.cloned());
    let sink_count = fixture.sinks.len();
    fixture
        .sinks
        .extend(test.2.iter().filter_map(|assertion| match assertion {
            Assertion::Equal(step, _) => Some(observation_sink(p, *step)),
            Assertion::Assert(_) => None,
        }));
    let bindings = replay.map_or(FixtureBindings::Local(&test.1), FixtureBindings::Replay);
    let outputs = collect_fixture_outputs(&fixture, &inputs, bindings, batch_size, true)?;
    for (idx, (sink, rows)) in fixture
        .sinks
        .iter()
        .zip(&outputs)
        .take(sink_count)
        .enumerate()
    {
        intent(idx, sink, rows)?;
    }

    let mut observed = outputs[sink_count..].iter();
    for assertion in &test.2 {
        let passed = match assertion {
            Assertion::Assert(e) => eval_expr(e, &[], &[])?.1 == Payload::Bool(true),
            Assertion::Equal(step, rows) => {
                observed.next().ok_or(Code::Invalid)? == &table(rows, &p.plans[*step].0)?
            }
        };
        if !passed {
            return Err(Code::Assertion);
        }
    }
    Ok(())
}

pub fn run_tests(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<TestSummary, Diagnostic> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    run_tests_bundle(&bundle, &BTreeMap::new(), policy, lock).map_err(|e| e.diagnostic)
}

pub fn run_tests_bundle(
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<TestSummary, BundleDiagnostic> {
    let unit = check_bundle(bundle, params, policy, lock)?;
    let p = &unit.program;
    let protected = !dana_core::ir::integrity::job_outcome(p).within(&vec![]);
    for test in &p.tests {
        run_fixture(p, test, None, DEFAULT_BATCH_SIZE).map_err(|code| {
            let message = if protected {
                "test execution failed (protected transcript withheld)".to_owned()
            } else {
                format!("test execution failed ({})", Wire::render(&code))
            };
            BundleDiagnostic {
                diagnostic: Diagnostic::new("E0301", None, message),
                sources: SourceMap::new(),
            }
        })?;
    }
    Ok(TestSummary {
        passed: p.tests.len(),
        protected,
    })
}
