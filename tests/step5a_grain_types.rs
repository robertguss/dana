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

#[test]
fn renamed_and_derived_columns_retain_grain() {
    for invalid in [
        "orders |> join_many(lines, on: .id) |> rename(revenue: .total) |> summarize(result: sum(.revenue))",
        "orders |> join_many(lines, on: .id) |> derive(unit: 1) |> derive(scaled: .total * .unit) |> summarize(result: sum(.scaled))",
        "orders |> join_many(lines, on: .id) |> derive(unit: 1, scaled: .total * .unit) |> summarize(result: sum(.scaled))",
        "orders |> join_many(lines, on: .id) |> pivot_longer(cols: [.total, .tax], names_to: \"metric\", values_to: \"value\") |> summarize(result: sum(.value))",
        "orders |> join_many(lines, on: .id) |> window(avg: rolling_mean(.total, rows: 2), order: .id) |> summarize(result: sum(.avg))",
        "orders |> group_by(.id) |> summarize(avg: mean(.total)) |> summarize(result: sum(.avg))",
    ] {
        let errors = check(invalid).expect_err(invalid);
        assert_eq!(errors[0].code().as_str(), "E0205", "{invalid}: {errors:?}");
    }
    for valid in [
        "orders |> join_many(lines, on: .id) |> rename(revenue: .tax) |> summarize(result: sum(.revenue))",
        "orders |> join_many(lines, on: .id) |> derive(rate: .tax, scaled: .total * .rate) |> summarize(result: sum(.scaled))",
    ] {
        check(valid).expect(valid);
    }
}

#[test]
fn closure_application_and_loop_carried_values_keep_grain() {
    let cases = [
        r#"
module Grain
fn total(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int)) : Int
  f = fn(t: Table(id: Int, total: Int, tax: Int)) : Int
    t.sum(.total)
  end
  f(orders |> join_many(lines, on: .id))
end
"#,
        r#"
module Grain
fn total(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int)) : Int
  var rows = orders
  for i in [1, 2]
    rows = rows |> join_many(lines, on: .id) |> select(.id, .total)
  end
  rows.sum(.total)
end
"#,
        r#"
module Grain
fn total(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int), n: Int) : Int
  if n <= 0
    orders.sum(.total)
  else
    total(orders |> join_many(lines, on: .id) |> select(.id, .total), lines, n - 1)
  end
end
"#,
    ];
    for source in cases {
        let errors = compile(source).expect_err("grain must survive control flow");
        assert_eq!(errors[0].code().as_str(), "E0205", "{source}: {errors:?}");
        let fixed = source.replace("join_many(lines, on: .id)", "join_one(lines, on: .id)");
        compile(&fixed).expect("non-fanned inputs remain valid");
    }
}

#[test]
fn invalid_unique_promises_are_surface_diagnostics() {
    for key in ["", ".id, .id"] {
        let source = format!(
            "module Grain\nfn keyed(rows: Table(id: Int))\n  promise unique({key})\n  rows\nend\n"
        );
        let errors = compile(&source).expect_err("invalid uniqueness promise");
        assert_eq!(
            errors[0].code(),
            dana::base::DiagCode::TypeError,
            "{errors:?}"
        );
        assert!(errors[0].primary().is_some());
    }
    compile("module Grain\nfn keyed(rows: Table(id: Int))\n  promise unique(.id)\n  rows\nend\n")
        .expect("valid uniqueness promise");
}

#[test]
fn core_schema_keys_are_checked_by_both_verifiers() {
    let source = "module Grain\nschema Rows\n  id: Int\n  key .id\nend\n";
    let checked = compile(source).expect("keyed schema");
    let mut program = checked.verified_core.expect("Core program");
    let file = std::env::temp_dir().join(format!("dana-grain-schema-{}.core", std::process::id()));
    let danacore =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build/bin/danacore");
    for (keys, valid) in [
        (vec![vec!["id".to_owned()]], true),
        (vec![vec![]], false),
        (vec![vec!["id".to_owned(), "id".to_owned()]], false),
        (vec![vec!["absent".to_owned()]], false),
    ] {
        program.schemas[0].keys = keys;
        assert_eq!(dana::core::check_program(&program).is_ok(), valid);
        std::fs::write(&file, dana::core::print_program(&program)).expect("Core wire");
        let output = std::process::Command::new(&danacore)
            .arg("check")
            .arg(&file)
            .output()
            .expect("built danacore");
        assert_eq!(
            output.status.success(),
            valid,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    std::fs::remove_file(file).expect("remove fixture");
}

#[test]
fn row_polymorphic_grain_diagnostics_point_to_the_aggregate() {
    let source = r#"
module Grain
fn total(rows: Table(total: Int, ..R)) : Int
  rows.sum(.total)
end
fn audited(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int)) : Int
  total(orders |> join_many(lines, on: .id))
end
"#;
    let errors = compile(source).expect_err("fanned grain at instantiated call");
    assert_eq!(errors[0].code().as_str(), "E0205");
    let span = errors[0].primary().expect("aggregate span").span;
    assert_eq!(&source[span.start as usize..span.end as usize], "sum");
    compile(&source.replace("join_many", "join_one")).expect("grain-preserving join works");
}

#[test]
fn promised_keys_survive_table_value_bindings() {
    let source = r#"
module Grain
fn by_id(lines: Table(id: Int, tax: Int))
  promise unique(.id)
  lines
end
fn revenue(orders: Table(id: Int, total: Int), lines: Table(id: Int, tax: Int)) : Int
  alias = by_id(lines)
  (orders |> full_join(alias, on: .id)).sum(.total)
end
"#;
    compile(source).expect("the checked key survives the return and local binding");
    let invalid = source.replace("  promise unique(.id)\n", "");
    assert_eq!(
        compile(&invalid).expect_err("unverified right key")[0]
            .code()
            .as_str(),
        "E0205"
    );
}

#[test]
fn unnest_does_not_clear_existing_fanout() {
    let source = r#"
module Grain
fn measure(orders: Table(id: Int, labels: Text), lines: Table(id: Int, tax: Int))
  orders
    |> join_many(lines, on: .id)
    |> unnest_split(.labels, sep: ",")
    |> summarize(bytes: sum(.labels.len))
end
"#;
    let errors = compile(source).expect_err("splitting repeated labels does not restore grain");
    assert_eq!(errors[0].code().as_str(), "E0205", "{errors:?}");
    compile(&source.replace("join_many", "join_one"))
        .expect("freshly expanded values are additive");
}
