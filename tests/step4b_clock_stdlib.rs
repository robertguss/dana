#![forbid(unsafe_code)]

use dana::base::{Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::lower::{LoweredProgram, lower_program};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sm = SourceMap::new();
    let id = sm.add_file("step4b.dana".to_owned(), source.to_owned());
    let module = parse_module(id, source).map_err(|diag| vec![diag])?;
    let resolved = resolve_module_in_dir(id, module, None, None, &mut sm)?;
    let checked = check_resolved(&resolved, &sm)?;
    lower_program(checked).map_err(|diag| vec![diag])
}

fn assert_both_engines(source: &str) {
    let program = compile(source).expect("module checks and lowers to Core");
    let cfg = RunConfig::default();
    let oracle = run_program_tests(&program.exec, None, &cfg);
    let vm = run_program_tests_vm(&program.exec, None, &cfg, &VmConfig::default());
    assert!(!oracle.is_empty());
    assert_eq!(oracle.len(), vm.len());
    for outcome in oracle.iter().chain(&vm) {
        assert!(outcome.passed, "{outcome:?}");
    }
}

#[test]
fn fixed_clocks_are_independent_and_convert_to_local_dates() {
    assert_both_engines(
        r#"
module FixedClock
use Clock

fn current(clock: Clock) : Timestamp
  clock.now()
end

test "independent clocks"
  a = Clock.fixed("2026-10-01T00:30:00Z")
  b = Clock.fixed("2027-01-02T14:30:00Z")
  assert current(a) == 2026-10-01T00:30:00Z
  assert current(b) == 2027-01-02T14:30:00Z
  assert a.today() == 2026-10-01
  assert a.today(tz: "America/New_York") == 2026-09-30
end
"#,
    );
}

#[test]
fn list_indexing_preserves_missing_values() {
    assert_both_engines(
        r#"
module ListLookup

test "index and last"
  xs = [1, none, 3]
  assert xs[0] == 1
  assert xs[1].none?
  assert xs[-1].none?
  assert xs[99].none?
  assert xs.last == 3
  var empty: List(Int) = []
  assert empty.last.none?
end
"#,
    );
}

#[test]
fn math_methods_use_float_arithmetic() {
    assert_both_engines(
        r#"
module MathFns
use Math

test "math"
  assert Math.sqrt(16.0) == 4.0
  assert Math.pow(3.0, 2.0) == 9.0
  assert Math.exp(0.0) == 1.0
  assert Math.ln(1.0) == 0.0
  assert Math.log10(100.0) == 2.0
  assert Math.min(7, 2) == 2
  assert Math.max(1.25, 2.25) == 2.25
end
"#,
    );
}

#[test]
fn list_callbacks_accept_inferred_parameters() {
    assert_both_engines(
        r#"
module ListCallbacks
use List

test "list transformations"
  xs = [1, 2, 3]
  assert xs.map(fn (x) x + 1 end).last == 4
  assert xs.filter(fn (x) x > 1 end).first == 2
  assert xs.fold(10, fn (total, x) total + x end) == 16
  assert xs.any?(fn (x) x == 2 end)
  assert not xs.all?(fn (x) x < 3 end)
  assert xs.concat([4, 5]).last == 5
  assert [].concat(xs).last == 3
  assert List.last(xs) == 3
  assert [1, 0].any?(fn (x) 9 / x > 0 end)
  assert not [1, 0].all?(fn (x) 9 / x < 0 end)
end
"#,
    );
}

#[test]
fn list_callbacks_preserve_sensitive_data_and_control_flow() {
    let source = r#"
module TaggedCallbacks

fn raise(xs: List(Int) [pii]) : List(Int) [pii]
  xs.map(fn (x) x + 1 end)
end

fn keep(xs: List(Int) [pii]) : List(Int) [pii]
  xs.filter(fn (x) x > 1 end)
end

fn total(xs: List(Int) [pii]) : Int [pii]
  xs.fold(0, fn (sum, x) sum + x end)
end

fn positive(xs: List(Int) [pii]) : Bool [pii]
  xs.all?(fn (x) x > 0 end)
end
"#;
    compile(source).expect("Core accepts tagged callbacks");

    let leak = source.replace(": Bool [pii]", ": Bool");
    let errors = compile(&leak).expect_err("callback result preserves sensitive tags");
    assert!(
        errors
            .iter()
            .any(|diag| diag.code() == dana::base::DiagCode::PrivacyError),
        "{errors:?}"
    );
}

#[test]
fn live_clock_uses_wall_time() {
    let source = r#"
module LiveClock

fn main(clock: Clock) : Int
  if clock.now() > 2020-01-01T00:00:00Z : 0 else: 1
end
"#;
    let program = compile(source).expect("live Clock capability checks");
    let cfg = RunConfig {
        live_io: true,
        ..RunConfig::default()
    };
    for run in [
        dana::runtime::run_exec_program(&program.exec, &cfg),
        dana::vm::run_exec_program_vm(&program.exec, &cfg, &VmConfig::default()),
    ] {
        assert!(
            matches!(run, dana::runtime::RunResult::Ok { exit_code: 0, .. }),
            "{run:?}"
        );
    }
}

#[test]
fn clock_today_errors_omit_sensitive_timezone_values() {
    let source = r#"
module ClockRedaction
use Clock

fn local_day(clock: Clock, zone: Text [pii]) : Date [pii]
  clock.today(tz: zone)
end

test "timezone errors are redacted"
  c = Clock.fixed("2026-10-01T00:30:00Z")
  _ = local_day(c, "Private/TimezoneFixture")
end
"#;
    let program = compile(source).expect("tagged timezone can flow into a tagged date");
    let cfg = RunConfig::default();
    let vm_cfg = VmConfig::default();
    for outcomes in [
        run_program_tests(&program.exec, None, &cfg),
        run_program_tests_vm(&program.exec, None, &cfg, &vm_cfg),
    ] {
        let [outcome] = outcomes.as_slice() else {
            panic!("expected one timezone test")
        };
        let message = outcome
            .message
            .as_deref()
            .expect("invalid timezone reported");
        assert!(!outcome.passed);
        assert!(message.contains("unknown IANA timezone"));
        assert!(!message.contains("Private/TimezoneFixture"));
    }
}
