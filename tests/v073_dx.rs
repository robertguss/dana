//! Integration tests for Dana v0.7.3 DX & testability improvements:
//! 1. `assert` diagnostics show line numbers, source snippet, and public `(left: ..., right: ...)` values
//!    while evaluating LHS/RHS once and redacting sensitive `[pii]` comparisons.
//! 2. `Console.fake().printed_tables` captures both `Table` and `DynamicTable` (`crosstab`/`pivot`).
//! 3. `Files.fake_writer(...)` & `Files.in_memory(...).read_write(...)` capture `.written_files` and `.written_paths`.
//! 4. `DB.fake_write_table(...)` supports end-to-end `WriteTable` upsert testing with `.upsert_count` and `.row_count`.

use std::path::PathBuf;

use dana::base::{DiagCode, SourceMap, render_diagnostic};
use dana::check::{check_resolved, parse_policy};
use dana::lower::lower_program;
use dana::runtime::{RunConfig, RunResult, TestOutcome, run_exec_program, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_exec_program_vm, run_program_tests_vm};

fn compile_source(
    name: &str,
    src: &str,
    policy_src: Option<&str>,
) -> Result<dana::lower::LoweredProgram, String> {
    let mut sm = SourceMap::new();
    let policy = match policy_src {
        Some(ps) => {
            let pfid = sm.add_file("dana.policy".to_string(), ps.to_string());
            Some(
                parse_policy(pfid, ps)
                    .map_err(|d| format!("policy error:\n{}", render_diagnostic(&d, &sm)))?,
            )
        }
        None => None,
    };
    let fid = sm.add_file(name.to_string(), src.to_string());
    let module = parse_module(fid, src)
        .map_err(|d| format!("parse error:\n{}", render_diagnostic(&d, &sm)))?;
    let resolved =
        dana::check::resolve_module_in_dir(fid, module, None, policy, &mut sm).map_err(|ds| {
            let rendered: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
            format!("resolve error:\n{rendered}")
        })?;
    let checked = check_resolved(&resolved, &sm).map_err(|ds| {
        let rendered: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
        format!("check error:\n{rendered}")
    })?;
    lower_program(checked).map_err(|d| format!("lower error:\n{}", render_diagnostic(&d, &sm)))
}

fn check_source_errors(src: &str) -> Result<Vec<dana::base::Diagnostic>, String> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("err_case.dana".to_string(), src.to_string());
    let module = parse_module(fid, src)
        .map_err(|d| format!("parse error:\n{}", render_diagnostic(&d, &sm)))?;
    let resolved =
        dana::check::resolve_module_in_dir(fid, module, None, None, &mut sm).map_err(|ds| {
            let rendered: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
            format!("resolve error:\n{rendered}")
        })?;
    match check_resolved(&resolved, &sm) {
        Ok(_) => Err("expected check error, but check succeeded".to_string()),
        Err(ds) => Ok(ds),
    }
}

fn assert_both_engines_pass(
    src: &str,
    policy_src: Option<&str>,
    min_tests: usize,
) -> Result<(), String> {
    let lowered = compile_source("v073_dx_case.dana", src, policy_src)?;
    let cfg = RunConfig::default();
    let oracle_outcomes: Vec<TestOutcome> = run_program_tests(&lowered.exec, None, &cfg);
    let vm_outcomes: Vec<TestOutcome> =
        run_program_tests_vm(&lowered.exec, None, &cfg, &VmConfig::default());

    assert!(
        oracle_outcomes.len() >= min_tests,
        "expected >= {min_tests} tests, got {}",
        oracle_outcomes.len()
    );
    assert_eq!(oracle_outcomes.len(), vm_outcomes.len());

    for (o, v) in oracle_outcomes.iter().zip(vm_outcomes.iter()) {
        assert!(o.passed, "oracle test `{}` failed: {:?}", o.name, o.message);
        assert!(v.passed, "vm test `{}` failed: {:?}", v.name, v.message);
    }
    Ok(())
}

#[test]
fn assert_diagnostics_include_line_snippet_and_left_right_once() -> Result<(), String> {
    let src = r#"
module AssertDx

fn eq_int_fail() : Int
  a = 1
  b = 2
  assert a == b
  0
end

fn ne_text_fail() : Int
  s = "alpha"
  assert s != "alpha"
  0
end

fn lt_int_fail() : Int
  n = 9
  assert n < 5
  0
end

fn tbl_eq_fail() : Int
  t1 = table
    | k   | v |
    | "a" | 1 |
  end
  t2 = table
    | k   | v |
    | "a" | 2 |
  end
  assert t1 == t2
  0
end

fn ping(console: Console) : Int
  console.print("ping")
  1
end

fn main(console: Console) : Int
  assert ping(console) == 2
  0
end

test "assert int eq"
  assert eq_int_fail() == 0
end

test "assert text ne"
  assert ne_text_fail() == 0
end

test "assert int lt"
  assert lt_int_fail() == 0
end

test "assert table eq"
  assert tbl_eq_fail() == 0
end
"#;
    let lowered = compile_source("assert_dx.dana", src, None)?;
    let cfg = RunConfig::default();

    for engine in ["vm", "oracle"] {
        let outcomes = if engine == "vm" {
            run_program_tests_vm(&lowered.exec, None, &cfg, &VmConfig::default())
        } else {
            run_program_tests(&lowered.exec, None, &cfg)
        };
        assert_eq!(outcomes.len(), 4);
        for o in &outcomes {
            assert!(!o.passed, "{engine}: test `{}` should have failed", o.name);
        }
        let m0 = outcomes[0].message.as_deref().unwrap_or("");
        assert!(m0.contains("at line 7:"), "{engine} eq: {m0}");
        assert!(m0.contains("a == b"), "{engine} eq: {m0}");
        assert!(m0.contains("(left: 1, right: 2)"), "{engine} eq: {m0}");

        let m1 = outcomes[1].message.as_deref().unwrap_or("");
        assert!(m1.contains("at line 13:"), "{engine} ne: {m1}");
        assert!(m1.contains("s != \"alpha\""), "{engine} ne: {m1}");
        assert!(
            m1.contains("(left: \"alpha\", right: \"alpha\")"),
            "{engine} ne: {m1}"
        );

        let m2 = outcomes[2].message.as_deref().unwrap_or("");
        assert!(m2.contains("at line 19:"), "{engine} lt: {m2}");
        assert!(m2.contains("n < 5"), "{engine} lt: {m2}");
        assert!(m2.contains("(left: 9, right: 5)"), "{engine} lt: {m2}");

        let m3 = outcomes[3].message.as_deref().unwrap_or("");
        assert!(m3.contains("at line 32:"), "{engine} tbl: {m3}");
        assert!(m3.contains("t1 == t2"), "{engine} tbl: {m3}");
        assert!(
            m3.contains("(left:") && m3.contains("right:"),
            "{engine} tbl: {m3}"
        );

        // Side-effecting call on LHS of `assert ping(console) == 2` must run strictly once.
        let run_res = if engine == "vm" {
            run_exec_program_vm(&lowered.exec, &cfg, &VmConfig::default())
        } else {
            run_exec_program(&lowered.exec, &cfg)
        };
        match run_res {
            RunResult::Stopped { bug, stdout, .. } => {
                assert_eq!(
                    stdout,
                    vec!["ping".to_string()],
                    "{engine} ping side effect ran >1 times"
                );
                assert!(
                    bug.message.contains("at line 42:"),
                    "{engine}: {}",
                    bug.message
                );
                assert!(
                    bug.message.contains("(left: 1, right: 2)"),
                    "{engine}: {}",
                    bug.message
                );
            }
            other => return Err(format!("{engine} expected Stopped, got {other:?}")),
        }
    }
    Ok(())
}

#[test]
fn assert_diagnostics_redact_sensitive_pii_comparisons() -> Result<(), String> {
    let src = r#"
module AssertPii
use Files

schema Person
  email: Text [pii]
end

fn main(files: ReadFiles) : Int
  (rows, _) = try files.read_csv("people.csv", as: Person)
  first_email = rows.first!.email
  assert first_email == "other@example.com"
  0
end

test "pii assert omits left/right values"
  files = Files.in_memory({"people.csv": "email\nsecret@example.com\n"}).read_only
  assert main(files) == 0
end
"#;
    let lowered = compile_source("assert_pii.dana", src, None)?;
    let cfg = RunConfig::default();

    for engine in ["vm", "oracle"] {
        let outcomes = if engine == "vm" {
            run_program_tests_vm(&lowered.exec, None, &cfg, &VmConfig::default())
        } else {
            run_program_tests(&lowered.exec, None, &cfg)
        };
        assert_eq!(outcomes.len(), 1);
        assert!(!outcomes[0].passed, "{engine} should fail");
        let msg = outcomes[0].message.as_deref().unwrap_or("");
        assert!(msg.contains("at line 12:"), "{engine}: {msg}");
        assert!(
            !msg.contains("secret@example.com"),
            "{engine} leaked PII value: {msg}"
        );
        assert!(
            !msg.contains("(left:"),
            "{engine} printed left/right for PII assert: {msg}"
        );
    }
    Ok(())
}

#[test]
fn console_fake_printed_tables_captures_table_and_crosstab_dynamic_table() -> Result<(), String> {
    let src = r#"
module ConsoleTablesDx
use Console

fn main(console: Console) : Int
  rows = table
    | region  | quarter | revenue |
    | "North" | "Q1"    | 100.00  |
    | "North" | "Q2"    | 150.00  |
    | "South" | "Q1"    |  80.00  |
  end
  summary = rows
    |> group_by(.region)
    |> summarize(total: sum(.revenue))
    |> sort_by(.region)
  ct = rows |> crosstab(rows: .region, cols: .quarter, values: .revenue, fill: 0.00)

  console.print_table(summary)
  console.print_table(ct)
  0
end

test "printed_tables captures both Table and crosstab DynamicTable"
  console = Console.fake()
  assert main(console) == 0
  assert console.printed_lines.size == 2
  assert console.printed_tables.size == 2
end
"#;
    assert_both_engines_pass(src, None, 1)
}

#[test]
fn files_fake_writer_and_mem_read_write_capture_written_outputs() -> Result<(), String> {
    let src = r#"
module FilesWriterDx
use Report
use Files

schema Sale
  item: Text
  amount: Decimal
end

schema SaleSummary
  item: Text
  total: Decimal
end

fn main(src: ReadFiles, dst: WriteFiles("out/")) : Int
  (rows, _) = try src.read_csv("in/sales.csv", as: Sale)
  summary = rows |> group_by(.item) |> summarize(total: sum(.amount)) |> sort_by(.item)
  try dst.write_csv("summary.csv", summary)
  try dst.write_jsonl("rows.jsonl", summary)
  try dst.write_text("note.txt", "first")
  try dst.write_text("note.txt", "second")
  rep = Report.new("Sales") |> add_table(summary)
  try dst.write_markdown("report.md", rep)
  0
end

test "Files.fake_writer records written_files and written_paths only"
  files = Files.in_memory({"in/sales.csv": "item,amount\npen,1.50\npen,2.50\n"}).read_only
  out = Files.fake_writer("out/")
  assert main(files, out) == 0
  assert out.written_paths.size == 4
  assert out.written_files["out/note.txt"] == Some("second")
  assert out.written_files["in/sales.csv"] == None
  assert out.written_files["out/summary.csv"].some?
  assert out.written_files["out/rows.jsonl"].some?
  assert out.written_files["out/report.md"].some?
end

test "in_memory.read_write shares fixtures without polluting written_files"
  mem = Files.in_memory({"in/sales.csv": "item,amount\nbook,10.00\nbook,2.50\n"})
  reader = mem.read_only
  out = mem.read_write("out/")
  assert main(reader, out) == 0
  assert out.written_paths.size == 4
  assert out.written_files["in/sales.csv"] == None
  (roundtrip, _) = try reader.read_csv("out/summary.csv", as: SaleSummary)
  assert roundtrip.count() == 1
  assert roundtrip.first!.total == 12.50
end
"#;
    assert_both_engines_pass(src, None, 2)?;

    // IFC negative test: fake_writer without `allows: [pii]` must still fail type-check on PII writes.
    let pii_err_src = r#"
module FilesWriterPiiErr

schema SecretRow
  email: Text [pii]
end

fn sink(rows: Table(SecretRow), out: WriteFiles("out/")) : Int
  try out.write_csv("leak.csv", rows)
  0
end
"#;
    let diags = check_source_errors(pii_err_src)?;
    assert!(
        diags
            .iter()
            .any(|d| matches!(d.code(), DiagCode::PrivacyError | DiagCode::CapabilityError)),
        "expected IFC error, got {diags:?}"
    );
    Ok(())
}

#[test]
fn db_fake_write_table_tracks_upserts_and_initial_rows_under_policy() -> Result<(), String> {
    let policy_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("dana.policy");
    let policy_src =
        std::fs::read_to_string(&policy_path).map_err(|e| format!("read dana.policy: {e}"))?;

    let src = r#"
module FakeWriteTableDx
use Files
use DB

schema MetricRow
  tag: Text
  metric_id: Text
  val: Int
end

fn main(files: ReadFiles, w: WriteTable(AuditDB, "ledger_runs")) : Int
  (batch, _) = try files.read_csv("in/batch.csv", as: MetricRow)
  try w.upsert(batch, key: .metric_id)
  0
end

test "DB.fake_write_table handles non-col-0 keys, initial rows, and idempotency under policy"
  seed = table
    | tag | metric_id | val |
    | "x" | "m1"      | 10  |
  end
  files = Files.in_memory({"in/batch.csv": "tag,metric_id,val\nx,m1,20\ny,m2,30\n"}).read_only
  w = DB.fake_write_table(AuditDB, "ledger_runs", initial: seed)
  assert main(files, w) == 0
  assert w.upsert_count == 1
  assert w.row_count == 2
  assert main(files, w) == 0
  assert w.upsert_count == 2
  assert w.row_count == 2
end
"#;
    assert_both_engines_pass(src, Some(&policy_src), 1)
}
