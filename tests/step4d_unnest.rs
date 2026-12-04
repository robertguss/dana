#![forbid(unsafe_code)]

use dana::base::{DiagCode, SourceMap, render_diagnostic};
use dana::check::check_module;
use dana::core::text::{parse_program, print_program};
use dana::lower::lower_program;
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

#[test]
fn expands_text_and_json_in_input_order_on_both_engines() -> Result<(), String> {
    let source = r#"
module Expand

test "split preserves empty fields and copies the remaining columns"
  rows = table
    | id | value      | keep  |
    | 1  | "a::::b::" | true  |
    | 2  | none       | true  |
    | 3  | "ignore"   | false |
    | 4  | ""         | true  |
  end
  parts = rows |> where(.keep) |> unnest_split(.value, sep: "::")
  assert parts.count() == 5
  assert parts.first!.value == "a"
  assert (parts |> limit(2) |> where(.value == "")).count() == 1
  assert (parts |> where(.id == 1 and .value == "")).count() == 2
  assert (parts |> where(.id == 4 and .value == "")).count() == 1
  assert (parts |> where(.value == "b")).first!.id == 1
end

test "json arrays explode and malformed, missing, and non-array cells emit no rows"
  rows = table
    | id | value                                    |
    | 1  | "[\"a\\n\",1e-02,true,null,{\"b\":2,\"a\":[0]}]" |
    | 2  | "[]"                                     |
    | 3  | "{\"a\":1}"                              |
    | 4  | "[\"invalid\",]"                         |
    | 5  | none                                     |
    | 6  | "[\"last\"]"                            |
  end
  parts = rows |> unnest_json_array(.value)
  assert parts.count() == 6
  assert parts.first!.value == "a\n"
  assert (parts |> where(.value == "1e-02")).first!.id == 1
  assert (parts |> where(.value == "true")).first!.id == 1
  assert (parts |> where(.value == "null")).first!.id == 1
  assert (parts |> where(.value == "{\"b\":2,\"a\":[0]}")).first!.id == 1
  assert (parts |> where(.id == 6)).first!.value == "last"
end
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("expand.dana".to_owned(), source.to_owned());
    let ast = parse_module(file, source).map_err(|d| render_diagnostic(&d, &sm))?;
    let checked = check_module(file, ast, None, &sm).map_err(|ds| {
        ds.iter()
            .map(|d| render_diagnostic(d, &sm))
            .collect::<String>()
    })?;
    let lowered = lower_program(checked).map_err(|d| render_diagnostic(&d, &sm))?;
    let core = lowered
        .verified_core
        .as_ref()
        .ok_or("missing verified Core")?;
    let wire = print_program(core);
    assert_eq!(
        print_program(&parse_program(&wire).map_err(|e| e.to_string())?),
        wire
    );
    let cfg = RunConfig::default();
    let vm_cfg = VmConfig {
        batch_size: 2,
        ..VmConfig::default()
    };
    let oracle = run_program_tests(&lowered.exec, None, &cfg);
    let vm = run_program_tests_vm(&lowered.exec, None, &cfg, &vm_cfg);
    assert_eq!(oracle.len(), 2);
    assert_eq!(vm.len(), oracle.len());
    for outcome in oracle.iter().chain(&vm) {
        assert!(outcome.passed, "{}: {:?}", outcome.name, outcome.message);
    }
    Ok(())
}

#[test]
fn rejects_invalid_arguments_and_blocks_sensitive_cardinality() {
    for (pipeline, observation, code) in [
        (
            "rows |> unnest_split(.value, sep: \"\")",
            "parts.count()",
            DiagCode::TypeError,
        ),
        (
            "rows |> unnest_split(.value, sep: sep)",
            "parts.count()",
            DiagCode::TypeError,
        ),
        (
            "rows |> unnest_json_array(.id)",
            "parts.count()",
            DiagCode::TypeError,
        ),
        (
            "rows |> unnest_json_array(.absent)",
            "parts.count()",
            DiagCode::TypeError,
        ),
        (
            "rows |> unnest_split(.value, sep: \",\") |> select(.id)",
            "parts.count()",
            DiagCode::PrivacyError,
        ),
        (
            "rows |> unnest_json_array(.value) |> select(.id)",
            "parts.count()",
            DiagCode::PrivacyError,
        ),
        (
            "rows |> sort_by(.value) |> unnest_split(.visible, sep: \",\") |> select(.id)",
            "parts.first!.id",
            DiagCode::PrivacyError,
        ),
    ] {
        let src = format!(
            r#"
module Expand
schema Input
  id: Int
  value: Text [pii]
  visible: Text
end
fn main(rows: Table(Input), console: Console)
  sep = ","
  parts = {pipeline}
  console.print({observation})
end
"#
        );
        let mut sm = SourceMap::new();
        let file = sm.add_file("expand.dana".to_owned(), src.clone());
        let ast = parse_module(file, &src).expect("valid test syntax");
        let diagnostics =
            check_module(file, ast, None, &sm).expect_err("pipeline must be rejected");
        assert!(
            diagnostics.iter().any(|d| d.code() == code),
            "{pipeline}: {:?}",
            diagnostics
                .iter()
                .map(|d| render_diagnostic(d, &sm))
                .collect::<Vec<_>>(),
        );
    }
}
