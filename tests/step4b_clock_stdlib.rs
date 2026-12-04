#![forbid(unsafe_code)]

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::core::text::{parse_program, print_program};
use dana::lower::{LoweredProgram, lower_program};
use dana::oracle::{ExitStatus, World, run_program};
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
  rows = table
    | n     |
    | 9.0e0 |
  end
  computed = rows |> derive(root: Math.sqrt(.n), floor: Math.max(.n, 10.0))
  assert computed.first!.root == 3.0e0
  assert computed.first!.floor == 10.0e0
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
        assert_eq!(outcomes.len(), 1);
        let outcome = &outcomes[0];
        let message = outcome
            .message
            .as_deref()
            .expect("invalid timezone reported");
        assert!(!outcome.passed);
        assert!(message.contains("unknown IANA timezone"));
        assert!(!message.contains("Private/TimezoneFixture"));
    }
}

#[test]
fn map_operations_and_iteration() {
    assert_both_engines(
        r#"
module MapOperations

use Map

test "read, update and iterate"
  base = {b: 2, a: 1}
  assert base.size == 2
  assert Map.size(base) == 2
  assert base.has("b")
  assert not Map.has(base, "missing")
  assert base.keys == ["b", "a"]
  assert Map.values(base) == [2, 1]
  changed = Map.insert(base, "b", 30)
  assert changed["b"] == 30
  assert base["b"] == 2
  removed = changed.remove("a")
  assert removed.keys() == ["b"]
  merged = Map.merge(removed, {c: 7, b: 40})
  assert merged["b"] == 40
  assert merged.values() == [7, 40]
  var total = 0
  for (key, value) in merged
    if key == "b"
      total = total + value
    end
  end
  assert total == 40
  assert {}.insert(1, "one")[1] == "one"
  assert Map.merge({}, merged) == merged
  assert merged.merge({}) == merged
  assert {}.values.empty?
end
"#,
    );
}

#[test]
fn list_reverse_slice_and_sort() {
    assert_both_engines(
        r#"
module ListOperations

use List

test "reorder and slice"
  xs = [3, 1, 2, 1]
  assert xs.reverse == [1, 2, 1, 3]
  assert List.reverse(xs) == xs.reverse()
  assert xs.slice(1, 2) == [1, 2]
  assert List.slice(xs, 2, 99) == [2, 1]
  assert xs.slice(99, 2).empty?
  assert xs.slice(0, -1).empty?
  assert xs.slice(-1, 2) == [3, 1]
  assert xs.sort == [1, 1, 2, 3]
  assert List.sort(["b", "a"]) == ["a", "b"]
  var empty: List(Int) = []
  assert empty.sort().empty?
  assert empty.reverse().empty?
end
"#,
    );
}

#[test]
fn collection_order_and_membership_keep_sensitive_tags() {
    for body in [
        "m = {(rows.first!.key): 1}\n  m.has(1)",
        "xs = [rows.first!.key, 1]\n  xs.sort.size == 2",
        "xs = [1, 2]\n  xs.slice(rows.first!.key, 1).empty?",
    ] {
        let source = format!(
            "module Privacy\nschema Input\n  key: Int [pii]\nend\nfn leaks(rows: Table(Input)) : Bool\n  {body}\nend\n"
        );
        let diagnostics = compile(&source).expect_err("sensitive output must be rejected");
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code() == DiagCode::PrivacyError),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn text_and_typed_json_work_in_scalar_and_row_expressions() {
    assert_both_engines(
        r#"
module TextAndJson
use Text as Strings

test "text and JSON"
  assert Strings.split("a::b::", "::") == ["a", "b", ""]
  assert "a\r\nb\n".lines() == ["a", "b"]
  assert Strings.lines("a\r") == ["a\r"]
  assert "é".split("") == ["", "é", ""]
  assert Strings.replace("ababa", "ab", "x") == "xxa"
  assert "éaβ".index_of("β") == 2
  assert Strings.index_of("é", "z").none?
  assert "é".pad_left(4, "ab") == "abaé"
  assert "é".pad_right(3) == "é  "
  assert Strings.pad_right("é", 4, "ab") == "éaba"
  payload = "{\"a\":[{\"n\":-12,\"amount\":1.25,\"flux\":1e2,\"active\":true,\"s\":\"12\"}]}"
  assert payload.json_int("$.a[0].n") == -12
  assert payload.json_decimal("a[0].amount") == 1.25
  assert payload.json_float("a[0].flux") == 1e2
  assert payload.json_bool("a[0].active") == true
  assert payload.json_text("a[0].s") == payload.json_get("a[0].s")
  assert payload.json_int("a[0].s").none?
  assert payload.json_bool("a[1].active").none?
  assert "{".json_float("$").none?
  assert "9223372036854775808".json_int("$").none?
  assert "1.5".json_int("$").none?
  assert "100e-2".json_int("$") == 1
  assert "1e-19".json_decimal("$").none?
  assert "1e309".json_float("$").none?
  rows = table
    | json    | label |
    | payload | "é"   |
  end
  out = rows |> where(.json.json_bool("a[0].active") ?? false) |> derive(n: .json.json_int("a[0].n"), label: Strings.pad_right(.label, 3, "."))
  assert out.first!.n == -12
  assert out.first!.label == "é.."
end
"#,
    );
}

#[test]
fn calendar_formats_and_arithmetic_work_in_scalar_and_row_expressions() {
    assert_both_engines(
        r#"
module Calendar
use Date
use Timestamp

test "dates and timestamps"
  day = Date.parse("29/02/2024", "%d/%m/%Y") ?? 1970-01-01
  assert day == 2024-02-29
  assert Date.month(day) == 2
  assert Date.day(day) == 29
  assert Date.format(day, "%F") == "2024-02-29"
  assert day.month == 2
  assert day.day == 29
  assert day.format("%Y.%m.%d") == "2024.02.29"
  assert Date.parse("29/02/2023", "%d/%m/%Y").none?
  assert Date.parse("2024", "%Y").none?
  assert day + 1.days == 2024-03-01
  assert day - 2024-03-01 == (-1).days
  instant = Timestamp.parse("1969-12-31 23:59:59.500000+0000", "%Y-%m-%d %H:%M:%S.%f%z") ?? 1970-01-01T00:00:00Z
  assert instant.epoch_seconds == -1
  assert instant.format("%Y-%m-%d %% %H:%M:%S.%f %z") == "1969-12-31 % 23:59:59.500000 +0000"
  assert Timestamp.epoch_seconds(instant) == -1
  assert Timestamp.format(instant, "%F") == "1969-12-31"
  assert Timestamp.parse("2024-02-29 99:00:00", "%Y-%m-%d %H:%M:%S").none?
  assert Timestamp.parse("1970-01-01T01:00:00+01:00", "%FT%T%:z") == 1970-01-01T00:00:00Z
  assert Date.parse("2024-02-29 trailing", "%F").none?
  assert Date.parse("2024-02-29", "%F %").none?
  rows = table
    | raw          |
    | "2024.02.29" |
  end
  out = rows |> derive(day: (Date.parse(.raw, "%Y.%m.%d") ?? 1970-01-01) + 1.days)
  assert out.first!.day == 2024-03-01
end
"#,
    );
}

#[test]
fn new_calls_enforce_arity_and_argument_types() {
    for body in [
        r#"Text.split("one")"#,
        r#""one".pad_left("wide", ".")"#,
        r#"Date.parse(1, "%Y")"#,
        r#"1.json_int("$.n")"#,
    ] {
        let result = compile(&format!(
            "module Invalid\nuse Date\nuse Text\nfn value()\n  {body}\nend\n"
        ));
        assert!(result.is_err(), "{body}");
    }
    let err =
        compile("module Invalid\nuse Date\nuse Text\nfn value()\n  Date.parse(1, \"%Y\")\nend\n")
            .expect_err("argument should fail surface checking");
    assert!(err.iter().any(|diag| diag.code() == DiagCode::TypeError));
}

#[test]
fn typed_json_preserves_tags_on_payloads_and_paths() {
    for source in [
        r#"
module PrivateJson

fn disclose(text: Text [pii]) : Int?
  text.json_int("$")
end
"#,
        r#"
module PrivatePath

schema Record
  payload: Text
  path: Text [pii]
end

fn disclose(rows: Table(Record)) : Int?
  (rows |> derive(n: .payload.json_int(.path))).first!.n
end
"#,
    ] {
        let errors = compile(source).expect_err("tagged extractor result cannot escape");
        assert!(
            errors
                .iter()
                .any(|diag| diag.code() == DiagCode::PrivacyError),
            "{errors:?}"
        );
    }
}

#[test]
fn new_operations_execute_after_core_wire_round_trip() {
    let program = compile(
        r##"
module CoreScalarStdlib
use Text
use Date
use Timestamp

fn main(console: Console) : Int
  pieces = Text.split("α|β|", "|")
  payload = "{\"value\":2.5,\"ok\":true}"
  n = payload.json_decimal("$.value") ?? 0.0
  d = Date.parse("29/02/2024", "%d/%m/%Y") ?? 1970-01-01
  ts = Timestamp.parse("1969-12-31 23:59:59.5", "%F %T.%f") ?? 1970-01-01T00:00:00Z
  got = payload.json_text("$.ok") ?? "missing"
  console.print("#{pieces.first!} #{n == 2.5} #{(d + 1.days).format("%F")} #{ts.epoch_seconds} #{got}")
  0
end
"##,
    )
    .expect("module checks and lowers to Core");
    let core = program.verified_core.expect("verified Core");
    let decoded = parse_program(&print_program(&core)).expect("wire decodes");
    let report = run_program(10_000, &decoded, World::default()).expect("Core evaluates");
    assert_eq!(report.status, ExitStatus::Ok);
    assert_eq!(report.stdout, ["α true 2024-03-01 -1 true"]);
}
