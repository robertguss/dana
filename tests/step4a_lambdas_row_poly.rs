#![forbid(unsafe_code)]

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::lower::{LoweredProgram, lower_program};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sm = SourceMap::new();
    let id = sm.add_file("step4a.dana".to_owned(), source.to_owned());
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
fn typed_lambdas_capture_and_return_locally() {
    assert_both_engines(
        r#"
module TypedLambdas

fn apply(f: Fn(Text) -> Int, value: Text) : Int
  f(value)
end

fn absent() : (Fn(Int) -> Int)?
  none
end

fn outer() : Int
  prefix = "ab"
  cb = fn (x: Text) : Int
    return 1 if x == ""
    (prefix + x).len
  end
  assert cb("") == 1
  apply(cb, "c")
end

test "callbacks"
  assert outer() == 3
  assert apply(fn (x) x.len end, "xyz") == 3
  f = fn () : Text = "clock" end
  assert f() == "clock"
  assert apply(fn (text) : Int text.len end, "abc") == 3
  assert absent().none?
end
"#,
    );
}

#[test]
fn row_helpers_preserve_distinct_schemas() {
    assert_both_engines(
        r#"
module RowHelpers

fn keep(rows: Table(active: Bool, ..R)) : Table(active: Bool, ..R)
  rows |> where(.active)
end

fn forward(rows: Table(active: Bool, ..R))
  rows |> keep()
end

test "distinct call sites"
  names = table
    | name | active |
    | "A"  | true   |
    | "B"  | false  |
  end
  scores = table
    | active | score |
    | true   | none  |
    | true   | 3     |
  end
  assert forward(names).first!.name == "A"
  assert keep(scores).count() == 2
  assert keep(scores).first!.score.none?
end
"#,
    );
}

#[test]
fn row_instantiation_preserves_sensitive_extras() {
    let error = compile(
        r#"
module TaggedRows

schema Input
  active: Bool
  email: Text [pii]
end

fn keep(rows: Table(active: Bool, ..R)) : Table(active: Bool, ..R)
  rows |> where(.active)
end

fn leak(rows: Table(Input)) : Text
  keep(rows).first!.email
end
"#,
    )
    .expect_err("tagged extra column cannot escape");
    assert!(
        error
            .iter()
            .any(|diag| diag.code() == DiagCode::PrivacyError),
        "{error:?}"
    );
}

#[test]
fn closure_parameter_tags_are_contravariant() {
    assert_both_engines(
        r#"
module CallbackTags

fn call(f: Fn(Text) -> Int) : Int
  f("abc")
end

test "public caller can pass a closure that accepts sensitive parameters"
  assert call(fn (x: Text [pii]) 3 end) == 3
end
"#,
    );
}
