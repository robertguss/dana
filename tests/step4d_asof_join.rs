#![forbid(unsafe_code)]

use dana::base::{Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::lower::{LoweredProgram, lower_program};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sm = SourceMap::new();
    let id = sm.add_file("step4d.dana".to_owned(), source.to_owned());
    let module = parse_module(id, source).map_err(|diag| vec![diag])?;
    let resolved = resolve_module_in_dir(id, module, None, None, &mut sm)?;
    let checked = check_resolved(&resolved, &sm)?;
    lower_program(checked).map_err(|diag| vec![diag])
}

#[test]
fn asof_join_preserves_left_order_and_selects_directional_matches() {
    let source = r#"
module AsOf

test "grouped and ungrouped, both directions"
  left_rows = table
    | ts | k   | id |
    | 8  | "a" | 1  |
    | 3  | "b" | 2  |
    | 1  | "a" | 3  |
    | 8  | "a" | 4  |
    | 2  | "c" | 5  |
  end
  right_rows = table
    | ts | k   | value |
    | 9  | "a" | 90    |
    | 7  | "a" | 70    |
    | 3  | "b" | 30    |
    | 7  | "a" | 71    |
  end

  backward = left_rows |> asof_join(right_rows, on: .ts, by: [.k])
  forward = left_rows |> asof_join(right_rows, on: .ts, by: [.k], direction: :forward)
  assert backward == table
    | ts | k   | id | value |
    | 8  | "a" | 1  | 70    |
    | 3  | "b" | 2  | 30    |
    | 1  | "a" | 3  | none  |
    | 8  | "a" | 4  | 70    |
    | 2  | "c" | 5  | none  |
  end
  assert forward == table
    | ts | k   | id | value |
    | 8  | "a" | 1  | 90    |
    | 3  | "b" | 2  | 30    |
    | 1  | "a" | 3  | 70    |
    | 8  | "a" | 4  | 90    |
    | 2  | "c" | 5  | none  |
  end

  right_time = right_rows |> drop(.k)
  assert (left_rows |> asof_join(right_time, on: .ts)).first!.value == 70
end
"#;
    assert_exec_engines(source);
}

fn assert_exec_engines(source: &str) {
    let program = compile(source).expect("as-of join checks and lowers to Core");
    assert_eq!(program.formal_tier(), "core-v1.0-lean-verified");
    let cfg = RunConfig::default();
    let oracle = run_program_tests(&program.exec, None, &cfg);
    let vm_cfg = VmConfig {
        batch_size: 2,
        ..VmConfig::default()
    };
    let vm = run_program_tests_vm(&program.exec, None, &cfg, &vm_cfg);
    assert_eq!(oracle.len(), 1);
    assert_eq!(vm.len(), 1);
    for outcome in oracle.iter().chain(&vm) {
        assert!(outcome.passed, "{outcome:?}");
    }
}

#[test]
fn asof_join_handles_sorted_partitions_and_nullable_dates() {
    assert_exec_engines(
        r#"
module AsOfNulls

test "nullable date times and partition keys"
  left_rows = table
    | ts         | k    | second |
    | 2026-01-01 | "a"  | 1      |
    | 2026-01-01 | none | 1      |
    | 2026-01-03 | "a"  | 2      |
    | 2026-01-04 | "a"  | 1      |
    | none       | "a"  | 1      |
  end
  right_rows = table
    | ts         | k    | second | payload |
    | 2026-01-02 | none | 1      | 42      |
    | 2026-01-02 | "a"  | 1      | 10      |
    | 2026-01-02 | "a"  | 1      | 11      |
    | 2026-01-03 | "a"  | 2      | none    |
    | 2026-01-04 | "a"  | 1      | 12      |
  end
  matched = left_rows |> asof_join(right_rows, on: .ts, by: [.k, .second], direction: :forward)
  assert matched == table
    | ts         | k    | second | payload |
    | 2026-01-01 | "a"  | 1      | 10      |
    | 2026-01-01 | none | 1      | 42      |
    | 2026-01-03 | "a"  | 2      | none    |
    | 2026-01-04 | "a"  | 1      | 12      |
    | none       | "a"  | 1      | none    |
  end
  empty_right = right_rows |> limit(0)
  assert (left_rows |> asof_join(empty_right, on: .ts, by: [.k, .second])).first!.payload.none?
end
"#,
    );
}

#[test]
fn asof_join_rejects_invalid_keys_and_arguments() {
    for (call, reason) in [
        ("asof_join(right_rows, by: [.k])", "requires `on:"),
        (
            "asof_join(right_rows, on: .k)",
            "same Int, Date, or Timestamp",
        ),
        (
            "asof_join(right_rows, on: .ts, by: [.ts])",
            "duplicate asof_join key",
        ),
        (
            "asof_join(right_rows, on: .ts, by: [.mismatch])",
            "matching equatable types",
        ),
        (
            "asof_join(right_rows, on: .ts, direction: :nearest)",
            "requires :backward or :forward",
        ),
        (
            "asof_join(right_rows, on: .ts, by: [7])",
            "list of .column selectors",
        ),
        (
            "asof_join(right_rows, on: .ts, by: [.k, .other])",
            "must exist in both tables",
        ),
        (
            "asof_join(right_rows, on: .ts, by: [.k])",
            "overlapping non-key join columns",
        ),
    ] {
        let source = format!(
            r#"
module BadAsOf

schema Left
  ts: Int
  k: Text
  mismatch: Int
end

schema Right
  ts: Int
  k: Text
  mismatch: Text
end

fn probe(left_rows: Table(Left), right_rows: Table(Right))
  left_rows |> {call}
end
"#
        );
        let diagnostics = compile(&source).expect_err(call);
        assert!(
            diagnostics.iter().any(|d| d.message().contains(reason)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn asof_join_taints_selected_payload_after_matching_columns_are_dropped() {
    for (left_match, right_match, prep) in [
        ("ts: Int [pii]\n  k: Text", "ts: Int\n  k: Text", ""),
        ("ts: Int\n  k: Text", "ts: Int [pii]\n  k: Text", ""),
        ("ts: Int\n  k: Text", "ts: Int\n  k: Text [pii]", ""),
        (
            "ts: Int\n  k: Text",
            "ts: Int\n  k: Text",
            "|> sort_by(.secret_order) |> drop(.secret_order)",
        ),
        (
            "ts: Int\n  k: Text",
            "ts: Int\n  k: Text",
            "|> where(.secret_order > 0) |> drop(.secret_order)",
        ),
    ] {
        let source = format!(
            r#"
module PrivateAsOf

schema Left
  {left_match}
end

schema Right
  {right_match}
  secret_order: Int [pii]
  payload: Int
end

fn emit(left_rows: Table(Left), right_rows: Table(Right), console: Console)
  ordered = right_rows {prep}
  joined = left_rows |> asof_join(ordered, on: .ts, by: [.k]) |> select(.payload)
  console.print_table(joined)
end
"#
        );
        let diagnostics = compile(&source).expect_err("selected payload depends on sensitive data");
        assert!(
            diagnostics.iter().any(|d| d.code().as_str() == "E0202"),
            "{diagnostics:?}"
        );
    }
}
