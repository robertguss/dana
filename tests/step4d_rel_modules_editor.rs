#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use dana::base::{Diagnostic, SourceMap};
use dana::check::{check_resolved, resolve_module_in_dir};
use dana::lower::{LoweredProgram, lower_program};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::{format_module, parse_module};
use dana::vm::{VmConfig, run_program_tests_vm};

fn compile(source: &str, directory: Option<&Path>) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sm = SourceMap::new();
    let id = sm.add_file("step4d.dana".to_owned(), source.to_owned());
    let module = parse_module(id, source).map_err(|diag| vec![diag])?;
    let resolved = resolve_module_in_dir(id, module, directory, None, &mut sm)?;
    let checked = check_resolved(&resolved, &sm)?;
    lower_program(checked).map_err(|diag| vec![diag])
}

fn check_both(program: &LoweredProgram) {
    let cfg = RunConfig::default();
    let oracle = run_program_tests(&program.exec, None, &cfg);
    let vm = run_program_tests_vm(&program.exec, None, &cfg, &VmConfig::default());
    assert!(!oracle.is_empty());
    assert_eq!(oracle.len(), vm.len());
    for outcome in oracle.iter().chain(&vm) {
        assert!(outcome.passed, "{outcome:?}");
    }
}

struct Modules(PathBuf);

impl Modules {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "dana-step4d-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).expect("test fixture directory");
        Self(path)
    }

    fn put(&self, name: &str, src: &str) {
        fs::write(self.0.join(name), src).expect("write test module");
    }
}

impl Drop for Modules {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn qualified_and_selective_imports_resolve_private_names_locally() {
    let modules = Modules::new();
    modules.put(
        "alpha.dana",
        r#"
module Alpha
expose value

struct Hidden
  measure: Int
end

enum Flag
  Active
end

fn value() : Int
  flag = Active
  case flag
    Active: Hidden(measure: 3).measure
  end
end
"#,
    );
    modules.put(
        "beta.dana",
        r#"
module Beta
expose value

struct Hidden
  label: Text
end

enum Flag
  Active
end

fn value() : Text
  flag = Active
  case flag
    Active: Hidden(label: "b").label
  end
end
"#,
    );
    let root = r#"
module App
use Alpha as A
use Beta.{value}

test "private types belong to their own file"
  assert A.value() == 3
  assert value() == "b"
end
"#;
    check_both(&compile(root, Some(&modules.0)).expect("aliased and selective imports check"));

    let private = root.replace("A.value() == 3", "A.Hidden(measure: 3).measure == 3");
    assert!(compile(&private, Some(&modules.0)).is_err());
    let missing_use = "module App\nfn report()\n  Report.new(\"missing import\")\nend\n";
    let errors = compile(missing_use, None).expect_err("namespace requires a use declaration");
    assert!(
        errors
            .iter()
            .any(|error| format!("{error:?}").contains("requires an explicit"))
    );
}

#[test]
fn left_many_and_cross_join_preserve_multiplicity() {
    let source = r#"
module Relational

test "join verbs"
  left = table
    | id |
    | 1  |
    | 2  |
  end
  right = table
    | id | label |
    | 1  | "A"   |
    | 1  | "B"   |
  end
  joined = left |> left_join_many(right, on: .id)
  assert joined.count() == 3
  assert (joined |> where(.id == 2)).first!.label.none?
  labels = right |> select(.label)
  assert (left |> cross_join(labels)).count() == 4
end
"#;
    check_both(&compile(source, None).expect("join verbs lower to verified Core"));
}

#[test]
fn union_by_name_aligns_and_widens_columns() {
    let source = r#"
module NamedUnion

test "union by name"
  first = table
    | id | label |
    | 1  | "A"   |
  end
  second = table
    | amount | id |
    | 10     | 2  |
  end
  rows = first |> union_by_name(second)
  assert rows.count() == 2
  assert rows.first!.amount.none?
  assert (rows |> where(.id == 2)).first!.label.none?
end
"#;
    check_both(&compile(source, None).expect("name-aligned union lowers to verified Core"));
}

#[test]
fn import_formatting_and_editor_files_match_dana() {
    let source = "module App\nuse M {f}\nuse N as Alias\n";
    let mut sm = SourceMap::new();
    let id = sm.add_file("app.dana".to_owned(), source.to_owned());
    let module = parse_module(id, source).expect("both import forms parse");
    let formatted = format_module(&module);
    assert!(formatted.contains("use M.{f}"));
    assert!(formatted.contains("use N as Alias"));

    let extension = include_str!("../editors/vscode/package.json");
    let grammar = include_str!("../editors/vscode/syntaxes/dana.tmLanguage.json");
    let config = include_str!("../editors/vscode/language-configuration.json");
    for text in [extension, grammar, config] {
        dana::formats::json::parse_json(text).expect("editor file is valid JSON");
    }
    assert!(extension.contains("\".dana\""));
    assert!(grammar.contains("source.dana"));
    assert!(config.contains("\"lineComment\": \"#\""));
}

#[test]
fn full_join_keeps_unmatched_rows_and_shared_keys() {
    let source = r#"
module FullJoin

test "full join"
  l = table
    | id | name |
    | 1  | "A"  |
    | 2  | "B"  |
  end
  r = table
    | id | value |
    | 2  | 10    |
    | 3  | 20    |
  end
  out = l |> full_join(r, on: .id)
  assert out.count() == 3
  assert (out |> where(.id == 1)).first!.value.none?
  assert (out |> where(.id == 3)).first!.name.none?
  assert (out |> where(.id == 2)).first!.value == 10
end
"#;
    check_both(&compile(source, None).expect("outer join lowers to verified Core"));
}

#[test]
fn string_agg_preserves_order_and_skips_missing_values() {
    let source = r#"
module StringAggregate

test "aggregate values in stable row order"
  rows = table
    | label |
    | "B"   |
    | none  |
    | "A"   |
  end
  out = rows |> summarize(labels: string_agg(.label, sep: ", "))
  assert out.first!.labels == "B, A"
end
"#;
    check_both(&compile(source, None).expect("string aggregate lowers to verified Core"));
}

#[test]
fn formatting_preserves_escaped_header_characters() {
    let source = "module Headers\nschema Entry\n  id: Int from \"A\\u{200B}B\"\nend\n";
    let mut sm = SourceMap::new();
    let id = sm.add_file("headers.dana".to_owned(), source.to_owned());
    let formatted = format_module(&parse_module(id, source).unwrap());
    assert!(formatted.contains(r#"from "A\u{200b}B""#));
    assert!(parse_module(id, &formatted).is_ok());
}

#[test]
fn imported_row_helpers_and_aliased_schemas_share_the_caller_pipeline() {
    let modules = Modules::new();
    modules.put(
        "orders.dana",
        r#"module Orders
expose Row, keep

schema Row
  id: Int from "Order ID"
  active: Bool
end

schema Hidden
  id: Int
end

fn keep(rows: Table(active: Bool, ..R)) : Table(active: Bool, ..R)
  rows |> where(.active)
end
"#,
    );
    let source = r#"module App
use Orders as Input
use Files

fn read(files: ReadFiles) : Result(Table(Input.Row), Text)
  (rows, bad) = try files.read_csv("orders.csv", as: Input.Row)
  Ok(rows |> Input.keep())
end

test "the imported helper keeps extra columns"
  files = Files.in_memory({"orders.csv": "Order ID,active\n3,true\n5,false\n"})
  rows = try read(files.read_only)
  assert rows.count() == 1
  assert rows.first!.id == 3
end
"#;
    check_both(&compile(source, Some(&modules.0)).expect("an exposed schema is visible"));
    let private = source.replace("as: Input.Row", "as: Input.Hidden");
    let errors = compile(&private, Some(&modules.0)).expect_err("private schema cannot be read");
    assert!(
        errors
            .iter()
            .any(|error| format!("{error:?}").contains("unknown or private schema"))
    );
}

#[test]
fn string_agg_retains_sensitive_input_order() {
    let source = r#"
module OrderedAggregate

schema Input
  label: Text
  priority: Int [pii]
end

fn publish(rows: Table(Input)) : Text?
  summary = rows |> sort_by(.priority) |> summarize(labels: string_agg(.label, sep: ", "))
  summary.first!.labels
end
"#;
    let errors =
        compile(source, None).expect_err("ordering by a sensitive column taints the result");
    assert!(
        errors
            .iter()
            .any(|error| error.code() == dana::base::DiagCode::PrivacyError)
    );
}
