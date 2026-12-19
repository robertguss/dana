#![forbid(unsafe_code)]

use crate::secret::SecretBuf;
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::rel::eval_shuffle_checked;
use crate::vm::{
    LiveHost, LiveSinkWriter, PushFlow, SourceCallbacks, VmError, execute_live_program,
};
use dana_core::frontend::{BundleDiagnostic, Diagnostic, SourceBundle, TestSummary, check_bundle};
use dana_core::host::{is_forbidden_scalar, lock::SchemaLock, policy::Policy, sanitize_display};
use dana_core::ir::fixtures::reachable;
use dana_core::ir::{
    Assertion, Code, Destination, Environment, Fake, Input, MacEntry, Parsed, Payload, Program,
    Record, Sink, SinkTy, Source, TableTy, Test, Value, Wire, hex,
};
use dana_core::oracle::{
    admission::admit, fixtures::table, plan::Rows, scalar::display, scalar::eval_expr, sink::intent,
};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::rc::Rc;

const MAX_DIFF_ROWS: usize = 10;
const MAX_RENDER_CELL_CHARS: usize = 256;
const MAX_DIFF_BYTES: usize = 32 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestFailure {
    pub test_idx: usize,
    pub title: String,
    pub assertion_idx: Option<usize>,
    pub kind: TestFailureKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TestFailureKind {
    BoolFalse,
    TableMismatch {
        step: usize,
        headers: Vec<String>,
        expected: Rows,
        actual: Rows,
    },
    Runtime {
        stage: &'static str,
        code: Code,
    },
}

impl TestFailure {
    #[must_use]
    pub fn into_code(&self) -> Code {
        match &self.kind {
            TestFailureKind::BoolFalse | TestFailureKind::TableMismatch { .. } => Code::Assertion,
            TestFailureKind::Runtime { code, .. } => *code,
        }
    }

    #[must_use]
    pub fn to_diagnostic(&self, span: Option<dana_core::frontend::Span>) -> Diagnostic {
        let title = sanitize_display(&self.title);
        match &self.kind {
            TestFailureKind::BoolFalse => {
                let idx = self.assertion_idx.map_or(1, |i| i + 1);
                Diagnostic::new(
                    "E0301",
                    span,
                    format!(
                        "test \"{title}\" assertion {idx} failed: boolean assertion evaluated to false"
                    ),
                )
            }
            TestFailureKind::TableMismatch {
                step,
                headers,
                expected,
                actual,
            } => {
                let idx = self.assertion_idx.map_or(1, |i| i + 1);
                let msg = format!(
                    "test \"{title}\" assertion {idx} failed: table mismatch at p{step} (expected {} row(s), got {} row(s))",
                    expected.len(),
                    actual.len()
                );
                let detail = render_table_diff(headers, expected, actual);
                Diagnostic::new("E0301", span, msg).with_detail(detail)
            }
            TestFailureKind::Runtime { stage, code } => {
                let rendered_code = Wire::render(code);
                let msg = match self.assertion_idx {
                    Some(i) => format!(
                        "test \"{title}\" assertion {} failed during {stage} stage ({rendered_code})",
                        i + 1
                    ),
                    None => {
                        format!("test \"{title}\" failed during {stage} stage ({rendered_code})")
                    }
                };
                Diagnostic::new("E0301", span, msg)
            }
        }
    }
}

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
                if push(batch)? == PushFlow::Done {
                    break;
                }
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
    run_fixture_detailed(p, 0, test, replay, batch_size).map_err(|f| f.into_code())
}

fn runtime_failure(
    test_idx: usize,
    title: &str,
    stage: &'static str,
    assertion_idx: Option<usize>,
    code: Code,
) -> Box<TestFailure> {
    Box::new(TestFailure {
        test_idx,
        title: title.to_owned(),
        assertion_idx,
        kind: TestFailureKind::Runtime { stage, code },
    })
}

fn prepare_fixture_inputs(
    p: &Program,
    test_idx: usize,
    test: &Test,
    replay: Option<&Environment>,
) -> Result<Vec<Option<[Rows; 2]>>, Box<TestFailure>> {
    let mut inputs = vec![None; p.sources.len()];
    let mut supplied = replay.map(|env| env.inputs.iter());
    for (index, source) in p.sources.iter().enumerate() {
        let Some(expr_rows) = test.1.iter().find_map(|fake| match fake {
            Fake::Rows(i, rows) if *i == index => Some(rows),
            _ => None,
        }) else {
            continue;
        };
        let records: Vec<_> = table(expr_rows, &source.ty.1)
            .map_err(|code| runtime_failure(test_idx, &test.0, "fixture", None, code))?
            .into_iter()
            .map(Record::Row)
            .collect();
        if let Some(supplied) = &mut supplied {
            let Some(Input::RowsInput(i, actual)) = supplied.next() else {
                return Err(runtime_failure(
                    test_idx,
                    &test.0,
                    "fixture",
                    None,
                    Code::Invalid,
                ));
            };
            if *i != index || *actual != records {
                return Err(runtime_failure(
                    test_idx,
                    &test.0,
                    "fixture",
                    None,
                    Code::Invalid,
                ));
            }
        }
        let admitted = admit(source, records.into_iter())
            .map_err(|code| runtime_failure(test_idx, &test.0, "fixture", None, code))?;
        inputs[index] = Some(admitted);
    }
    if supplied.is_some_and(|mut records| records.next().is_some())
        || replay.is_some_and(|env| {
            env.permutations
                .iter()
                .any(|(_, n, rows)| !rows.iter().copied().eq(0..*n))
        })
    {
        return Err(runtime_failure(
            test_idx,
            &test.0,
            "fixture",
            None,
            Code::Invalid,
        ));
    }
    Ok(inputs)
}

fn build_fixture_program(p: &Program, test: &Test) -> (Program, usize) {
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
    (fixture, sink_count)
}

fn verify_fixture_assertions(
    p: &Program,
    test_idx: usize,
    test: &Test,
    observed: &[Rows],
) -> Result<(), Box<TestFailure>> {
    let mut observed = observed.iter();
    for (assertion_idx, assertion) in test.2.iter().enumerate() {
        match assertion {
            Assertion::Assert(e) => {
                let val = eval_expr(e, &[], &[]).map_err(|code| {
                    runtime_failure(test_idx, &test.0, "assert", Some(assertion_idx), code)
                })?;
                if val.1 != Payload::Bool(true) {
                    return Err(Box::new(TestFailure {
                        test_idx,
                        title: test.0.clone(),
                        assertion_idx: Some(assertion_idx),
                        kind: TestFailureKind::BoolFalse,
                    }));
                }
            }
            Assertion::Equal(step, rows) => {
                let actual = observed.next().ok_or_else(|| {
                    runtime_failure(
                        test_idx,
                        &test.0,
                        "assert",
                        Some(assertion_idx),
                        Code::Invalid,
                    )
                })?;
                let expected = table(rows, &p.plans[*step].0).map_err(|code| {
                    runtime_failure(test_idx, &test.0, "assert", Some(assertion_idx), code)
                })?;
                if actual != &expected {
                    let headers = p.plans[*step]
                        .0
                        .fields
                        .iter()
                        .map(|f| f.name.clone())
                        .collect();
                    return Err(Box::new(TestFailure {
                        test_idx,
                        title: test.0.clone(),
                        assertion_idx: Some(assertion_idx),
                        kind: TestFailureKind::TableMismatch {
                            step: *step,
                            headers,
                            expected,
                            actual: actual.clone(),
                        },
                    }));
                }
            }
        }
    }
    Ok(())
}

pub fn run_fixture_detailed(
    p: &Program,
    test_idx: usize,
    test: &Test,
    replay: Option<&Environment>,
    batch_size: usize,
) -> Result<(), Box<TestFailure>> {
    let inputs = prepare_fixture_inputs(p, test_idx, test, replay)?;
    let (fixture, sink_count) = build_fixture_program(p, test);
    let bindings = replay.map_or(FixtureBindings::Local(&test.1), FixtureBindings::Replay);
    let outputs = collect_fixture_outputs(&fixture, &inputs, bindings, batch_size, true)
        .map_err(|code| runtime_failure(test_idx, &test.0, "pipeline", None, code))?;
    for (idx, (sink, rows)) in fixture
        .sinks
        .iter()
        .zip(&outputs)
        .take(sink_count)
        .enumerate()
    {
        intent(idx, sink, rows)
            .map_err(|code| runtime_failure(test_idx, &test.0, "sink", None, code))?;
    }
    verify_fixture_assertions(p, test_idx, test, &outputs[sink_count..])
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
    for (test_idx, test) in p.tests.iter().enumerate() {
        if let Err(failure) = run_fixture_detailed(p, test_idx, test, None, DEFAULT_BATCH_SIZE) {
            let span = failure
                .assertion_idx
                .and_then(|ai| {
                    unit.meta
                        .test_assertion_spans
                        .get(test_idx)
                        .and_then(|spans| spans.get(ai))
                        .copied()
                })
                .or_else(|| unit.meta.test_spans.get(test_idx).copied());
            return Err(BundleDiagnostic {
                diagnostic: failure.to_diagnostic(span),
                sources: unit.sources.clone(),
            });
        }
    }
    Ok(TestSummary {
        passed: p.tests.len(),
        protected,
    })
}

fn render_table_diff(headers: &[String], expected: &Rows, actual: &Rows) -> String {
    let mut out = String::new();
    let clean_headers: Vec<String> = headers.iter().map(|h| sanitize_display(h)).collect();
    let header_line = format!("headers: | {} |\n", clean_headers.join(" | "));
    let max_header_bytes = MAX_DIFF_BYTES / 4;
    if header_line.len() <= max_header_bytes {
        out.push_str(&header_line);
    } else {
        let mut end = max_header_bytes.saturating_sub(8);
        while end > 0 && !header_line.is_char_boundary(end) {
            end -= 1;
        }
        out.push_str(&header_line[..end]);
        out.push_str("... |\n");
    }
    let total = expected.len().max(actual.len());
    let mut shown = 0usize;
    let mut diffs = 0usize;
    let mut truncated_bytes = false;
    let footer_reserve = 64usize;
    for i in 0..total {
        let exp_row = expected.get(i);
        let act_row = actual.get(i);
        if exp_row == act_row {
            continue;
        }
        diffs += 1;
        if shown < MAX_DIFF_ROWS && !truncated_bytes {
            let block = format!(
                "row {}:\n  expected: {}\n  actual:   {}\n",
                i + 1,
                format_opt_row(exp_row),
                format_opt_row(act_row)
            );
            if out
                .len()
                .saturating_add(block.len())
                .saturating_add(footer_reserve)
                > MAX_DIFF_BYTES
            {
                let avail = MAX_DIFF_BYTES
                    .saturating_sub(out.len())
                    .saturating_sub(footer_reserve);
                if avail > 16 {
                    let mut end = avail;
                    while end > 0 && !block.is_char_boundary(end) {
                        end -= 1;
                    }
                    out.push_str(&block[..end]);
                    if !out.ends_with('\n') {
                        out.push('\n');
                    }
                }
                truncated_bytes = true;
            } else {
                out.push_str(&block);
                shown += 1;
            }
        }
    }
    if truncated_bytes {
        let _ = writeln!(out, "... (diff output truncated at 32 KiB)");
    } else if diffs > MAX_DIFF_ROWS {
        let _ = writeln!(
            out,
            "... ({} more differing row(s) omitted)",
            diffs - MAX_DIFF_ROWS
        );
    }
    if out.ends_with('\n') {
        out.pop();
    }
    out
}

fn format_opt_row(row: Option<&Vec<Value>>) -> String {
    match row {
        Some(cells) => {
            let parts: Vec<String> = cells.iter().map(format_diff_cell).collect();
            format!("| {} |", parts.join(" | "))
        }
        None => "(missing)".to_owned(),
    }
}

fn format_diff_cell(v: &Value) -> String {
    format_bounded_payload(&v.1)
}

pub(crate) fn format_bounded_payload(payload: &Payload) -> String {
    match payload {
        Payload::Text(s) => {
            let mut out = String::with_capacity(s.len().min(MAX_RENDER_CELL_CHARS) + 8);
            out.push('"');
            let mut truncated = false;
            for (count, ch) in s.chars().enumerate() {
                if count >= MAX_RENDER_CELL_CHARS {
                    truncated = true;
                    break;
                }
                match ch {
                    '\\' => out.push_str("\\\\"),
                    '"' => out.push_str("\\\""),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    c if c.is_control() || is_forbidden_scalar(c) => {
                        let _ = write!(out, "\\u{{{:04x}}}", c as u32);
                    }
                    c => out.push(c),
                }
            }
            if truncated {
                out.push_str("...");
            }
            out.push('"');
            out
        }
        Payload::Bytes(b) => {
            let max_bytes = MAX_RENDER_CELL_CHARS / 2;
            let slice = &b[..b.len().min(max_bytes)];
            if b.len() > max_bytes {
                format!("Bytes(\"{}...\")", hex(slice))
            } else {
                format!("Bytes(\"{}\")", hex(slice))
            }
        }
        other => {
            let clean = sanitize_display(&display(other));
            let mut out = String::new();
            for (idx, ch) in clean.chars().enumerate() {
                if idx >= MAX_RENDER_CELL_CHARS {
                    out.push_str("...");
                    break;
                }
                out.push(ch);
            }
            out
        }
    }
}
