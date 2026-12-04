#![forbid(unsafe_code)]

use std::fs;
use std::process::Command;

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::core::{parse_program, print_program, print_report};
use dana::lower::{LoweredProgram, lower_program};
use dana::oracle::{ExitStatus, World, run_program};
use dana::runtime::{RunConfig, RunResult, run_exec_program};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_core_program_vm, run_exec_program_vm};

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sources = SourceMap::new();
    let id = sources.add_file("arg_extrema.dana", source);
    let module = parse_module(id, source).map_err(|diag| vec![diag])?;
    let resolved = resolve_module_in_dir(id, module, None, None, &mut sources)?;
    let checked = check_resolved(&resolved, &sources)?;
    lower_program(checked).map_err(|diag| vec![diag])
}

#[test]
fn arg_extrema_agree_across_engines() -> Result<(), String> {
    let lowered = compile(
        r##"
module ArgExtrema

fn main(console: Console) : Int
  vals = table
    | team | value       | ord  | tie |
    | "A"  | "first-min" | 1    | 2   |
    | "B"  | "ignored"   | none | 0   |
    | "A"  | "next-min"  | 1    | 1   |
    | "A"  | none        | 9    | 1   |
    | "A"  | "next-max"  | 9    | 2   |
    | "C"  | "small"     | 6    | 2   |
    | "C"  | "big"       | 8    | 1   |
    | "A"  | "ignored"   | none | 0   |
  end
  groups = vals |> group_by(.team)
    |> summarize(low: arg_min(.value, by: .ord), high: arg_max(.value, by: .ord))
  a = (groups |> where(.team == "A")).first!
  b = (groups |> where(.team == "B")).first!
  c = (groups |> where(.team == "C")).first!
  a_low = a.low ?? "none"
  a_high = a.high ?? "none"
  b_low = b.low ?? "none"
  b_high = b.high ?? "none"
  c_low = c.low ?? "none"
  c_high = c.high ?? "none"
  console.print("A:#{a_low}:#{a_high}")
  console.print("B:#{b_low}:#{b_high}")
  console.print("C:#{c_low}:#{c_high}")
  sorted = vals |> where(.team == "A") |> sort_by(.tie)
    |> derive(key: .ord ?? 100)
    |> summarize(low: arg_min(.value, by: .key) ?? "none")
  console.print(sorted.first!.low)
  empty = vals |> where(false) |> summarize(picked: arg_max(.value, by: .ord))
  console.print(empty.first!.picked ?? "empty")
  0
end
"##,
    )
    .expect("arg extrema compile");
    let core = lowered.verified_core.expect("arg extrema lower to Core");
    let wire = print_program(&core);
    assert_eq!(
        print_program(&parse_program(&wire).expect("Core decoder")),
        wire
    );
    let oracle = run_program(100_000, &core, World::default()).expect("Core oracle");
    assert_eq!(oracle.status, ExitStatus::Ok, "{oracle:?}");
    let expected = [
        "A:first-min:none",
        "B:none:none",
        "C:small:big",
        "next-min",
        "empty",
    ];
    assert_eq!(oracle.stdout, expected);
    let vm = VmConfig {
        batch_size: 2,
        parallel_threshold_rows: 2,
        max_threads: Some(2),
        ..VmConfig::default()
    };
    assert_eq!(
        run_core_program_vm(100_000, &core, World::default(), &vm).expect("Core VM"),
        oracle
    );
    let cfg = RunConfig::default();
    for result in [
        run_exec_program(&lowered.exec, &cfg),
        run_exec_program_vm(&lowered.exec, &cfg, &vm),
    ] {
        let RunResult::Ok {
            exit_code, stdout, ..
        } = result
        else {
            return Err(format!("{result:?}"));
        };
        assert_eq!(exit_code, 0);
        assert_eq!(stdout, expected);
    }

    let binary = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/formal/.lake/build/bin/danacore"
    );
    let wire_path =
        std::env::temp_dir().join(format!("dana-arg-extrema-{}.core", std::process::id()));
    fs::write(&wire_path, wire).expect("write Core program");
    let run = Command::new(binary).arg("run").arg(&wire_path).output();
    let check = Command::new(binary).arg("check").arg(&wire_path).output();
    fs::remove_file(wire_path).expect("remove Core program");
    let check = check.expect("run Lean checker via make formal");
    assert!(check.status.success(), "{check:?}");
    assert_eq!(String::from_utf8_lossy(&check.stdout).trim(), "ok");
    let run = run.expect("run Lean evaluator via make formal");
    assert!(run.status.success(), "{run:?}");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        print_report(&oracle).trim()
    );
    Ok(())
}

#[test]
fn arg_extrema_keep_key_value_row_and_order_tags_after_suppression() {
    for (field, op) in [
        ("val", ""),
        ("ord", ""),
        ("include", " |> where(.include)"),
        ("sort_key", " |> sort_by(.sort_key)"),
    ] {
        let annotation = |name| if name == field { " [pii]" } else { "" };
        for aggregate in ["arg_min", "arg_max"] {
            let source = format!(
                "module Privacy\nschema Input\n  val: Text{}\n  ord: Int{}\n  include: Bool{}\n  sort_key: Int{}\nend\n\nfn leak(rows: Table(Input), console: Console)\n  out = rows{op} |> summarize(picked: {aggregate}(.val, by: .ord)) |> suppress_small_groups(min: 5)\n  console.print(out.first!.picked ?? \"\")\nend\n",
                annotation("val"),
                annotation("ord"),
                annotation("include"),
                annotation("sort_key")
            );
            let diags = compile(&source).expect_err("aggregate result retains sensitivity");
            assert!(
                diags.iter().any(|d| d.code() == DiagCode::PrivacyError),
                "{diags:?}"
            );
        }
    }
}

#[test]
fn arg_extrema_require_an_ordered_by_column() {
    for args in [
        ".val",
        ".val, wrong: .ord",
        ".val, by: .missing",
        ".val, by: 1",
        ".val, by: .ord, by: .ord",
        ".val, by: .unorderable",
    ] {
        let source = format!(
            "module BadArg\nschema Input\n  val: Text\n  ord: Int\n  unorderable: Bytes\nend\nfn invalid(rows: Table(Input))\n  rows |> summarize(extreme: arg_min({args}))\nend\n"
        );
        let diags = compile(&source).expect_err("invalid arg_min call");
        assert!(
            diags.iter().any(|d| d.code() == DiagCode::TypeError),
            "{diags:?}"
        );
    }
}

#[test]
fn arg_extrema_stay_local_for_database_sources() -> Result<(), String> {
    use dana::core::{AggOp, ColSpec, ScalarTy, SortDir, TableTy};
    use dana::db::SqlDialect;
    use dana::plan::{SplitPlan, split_exec_plan_pushdown};
    use dana::runtime::{ExecAggItem, ExecAggOp, ExecExpr, ExecPlan, ExecProgram, ExecRowExpr};

    for dir in [SortDir::Asc, SortDir::Desc] {
        let plan = ExecPlan::Summarize {
            input: Box::new(ExecPlan::SourceDB {
                cap: Box::new(ExecExpr::Var("db".into())),
                table_name: "scores".into(),
                schema: TableTy {
                    cols: vec![
                        ColSpec {
                            name: "val".into(),
                            ty: ScalarTy::Text,
                            ..ColSpec::default()
                        },
                        ColSpec {
                            name: "ord".into(),
                            ty: ScalarTy::Int,
                            ..ColSpec::default()
                        },
                    ],
                    ..TableTy::default()
                },
            }),
            aggs: vec![ExecAggItem {
                name: "picked".into(),
                op: ExecAggOp::Core(AggOp::ArgExtremum {
                    by: "ord".into(),
                    dir,
                }),
                arg: Some(ExecRowExpr::Col("val".into())),
            }],
            distinct_key: None,
        };
        for dialect in [SqlDialect::Sqlite, SqlDialect::Postgres] {
            let split =
                split_exec_plan_pushdown(&plan, &ExecProgram::default(), "db", dialect, None);
            let SplitPlan::Hybrid {
                pushdown,
                local_suffix,
                ..
            } = split
            else {
                return Err(format!("{dialect:?} {dir:?}: {split:?}"));
            };
            assert!(matches!(local_suffix, ExecPlan::Summarize { .. }));
            assert!(!pushdown.sql.contains("GROUP BY"), "{}", pushdown.sql);
            assert!(pushdown.out_schema.find_col("ord").is_some());
        }
    }
    Ok(())
}
