#![forbid(unsafe_code)]

use dana::base::{Diagnostic, SourceMap};
use dana::check::check_module;
use dana::lower::{LoweredProgram, lower_program};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

fn check(body: &str) -> Result<(), Vec<Diagnostic>> {
    let source = format!(
        "module GrainTest\nfn check_orders(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int))\n{body}\nend\n"
    );
    compile(&source).map(|_| ())
}

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sources = SourceMap::new();
    let file = sources.add_file("grain.dana", source);
    let module = parse_module(file, source).map_err(|diagnostic| vec![diagnostic])?;
    lower_program(check_module(file, module, None, &sources)?)
        .map_err(|diagnostic| vec![diagnostic])
}

#[test]
fn aggregation_respects_join_grain() {
    for invalid in [
        "orders |> join_many(lines, on: .id) |> summarize(total: sum(.total + .tax))",
        "orders |> join_many(lines, on: .id) |> derive(scaled: .total * 2) |> summarize(total: sum(.scaled))",
        "(orders |> join_many(lines, on: .id)).sum(.total)",
        "orders |> full_join(lines, on: .id) |> summarize(total: sum(.tax))",
        "orders |> full_join(lines, on: .id) |> summarize(total: sum(.total))",
        "orders |> cross_join(lines |> select(.tax)) |> summarize(total: sum(.tax))",
        "orders |> group_by(.id) |> summarize(avg: mean(.total)) |> summarize(avg: mean(.avg))",
    ] {
        let errors = check(invalid).expect_err(invalid);
        assert_eq!(errors[0].code().as_str(), "E0205", "{errors:?}");
    }
    for valid in [
        "orders |> join_many(lines, on: .id) |> summarize(total: sum(.tax), pairs: count())",
        "orders |> join_many(lines, on: .id) |> summarize(total: sum(.total * .tax))",
        "(orders |> join_many(lines, on: .id) |> dedupe_by(.id)).sum(.total)",
        "orders |> cross_join(lines |> select(tax: .tax) |> limit(1)) |> summarize(total: sum(.total))",
    ] {
        let result = check(valid);
        assert!(result.is_ok(), "{valid}: {result:?}");
    }
}

#[test]
fn full_join_uses_the_opposite_input_key() {
    let program = r#"
module KeyedGrain

schema Lines
  id: Int
  tax: Int
  key .id
end

fn total(orders: Table(id: Int, total: Int), lines: Table(Lines))
  (orders |> full_join(lines, on: .id)).sum(.total)
end
"#;
    compile(program).expect("the right key preserves left grain");
    let invalid = program.replace(
        "  key .id
",
        "",
    );
    let errors = compile(&invalid).expect_err("full join with no right key");
    assert_eq!(errors[0].code().as_str(), "E0205", "{errors:?}");
}

#[test]
fn declared_key_is_checked_when_a_structural_table_is_passed() {
    let source = r#"
module KeyedGrain

schema Lines
  id: Int
  tax: Int
  key .id
end

fn total(orders: Table(id: Int, total: Int), lines: Table(Lines))
  (orders |> full_join(lines, on: .id)).sum(.total)
end

test "unique rows"
  orders = table
    | id | total |
    | 1  | 10    |
  end
  lines = table
    | id | tax |
    | 1  | 1   |
    | 2  | 2   |
  end
  assert total(orders, lines) == 10
end

test "duplicate rows"
  orders = table
    | id | total |
    | 1  | 10    |
  end
  lines = table
    | id | tax |
    | 1  | 1   |
    | 1  | 2   |
  end
  assert total(orders, lines) == 10
end
"#;
    let program = compile(source).expect("compile keyed function and tests");
    let config = RunConfig::default();
    let oracle = run_program_tests(&program.exec, None, &config);
    let vm = run_program_tests_vm(&program.exec, None, &config, &VmConfig::default());
    for results in [oracle, vm] {
        assert_eq!(results.len(), 2);
        assert_eq!(results.iter().filter(|result| result.passed).count(), 1);
        let failure = results
            .iter()
            .find(|result| !result.passed)
            .expect("duplicate check");
        assert!(
            failure
                .message
                .as_deref()
                .is_some_and(|msg| msg.contains("unique")),
            "{failure:?}"
        );
    }
}

#[test]
fn mean_does_not_restore_fanned_out_grain() {
    let source = r#"
module MeanGrain

fn check_orders(orders: Table(id: Int, total: Float), lines: Table(id: Int, tax: Float))
  orders
    |> join_many(lines |> group_by(.id) |> summarize(avg: mean(.tax)), on: .id)
    |> summarize(total: sum(.total * (.avg ?? 0.0)))
end
"#;
    let errors = compile(source).expect_err("a mean does not restore current row grain");
    assert_eq!(errors[0].code().as_str(), "E0205", "{errors:?}");
}
