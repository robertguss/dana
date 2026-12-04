use std::error::Error;

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::{CheckedProgram, check_resolved, resolve_module_in_dir};
use dana::core::syntax::Literal;
use dana::lower::{LoweredProgram, lower_program};
use dana::oracle::{ExitStatus, World, run_program};
use dana::runtime::ir::ExecExpr;
use dana::runtime::{RunConfig, RunResult, run_exec_program};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_core_program_vm, run_exec_program_vm};

type TestResult = Result<(), Box<dyn Error>>;

fn try_check_and_lower(src: &str) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("step1_reg.dana".to_string(), src.to_string());
    let parsed = parse_module(fid, src).map_err(|d| vec![d])?;
    let resolved = resolve_module_in_dir(fid, parsed, None, None, &mut sm)?;
    check_resolved(&resolved, &sm)
}

fn check_errs(src: &str) -> Result<Vec<Diagnostic>, String> {
    match try_check_and_lower(src) {
        Ok(checked) => match lower_program(checked) {
            Ok(_) => {
                Err("expected diagnostic error, but program checked and lowered cleanly".into())
            }
            Err(d) => Ok(vec![d]),
        },
        Err(ds) => Ok(ds),
    }
}

fn assert_ok_both_engines(src: &str) -> TestResult {
    let lowered = lower_checked_source(src)?;
    let ora = run_exec_program(&lowered.exec, &RunConfig::default());
    let vm = run_exec_program_vm(&lowered.exec, &RunConfig::default(), &VmConfig::default());
    match (ora, vm) {
        (RunResult::Ok { stdout: o, .. }, RunResult::Ok { stdout: v, .. }) => {
            assert_eq!(o, v);
        }
        other => return Err(format!("unexpected execution outcome: {other:?}").into()),
    }
    Ok(())
}

fn lower_checked_source(src: &str) -> Result<LoweredProgram, String> {
    let checked = try_check_and_lower(src).map_err(|ds| format!("check error: {ds:?}"))?;
    lower_program(checked).map_err(|d| format!("lower error: {d:?}"))
}

#[test]
fn type_mismatches_in_returns_calls_vars_and_branches_are_rejected() -> TestResult {
    let bad_programs = [
        (
            "return_mismatch",
            "module M\nfn bad() : Int\n  \"not_an_int\"\nend\n",
        ),
        (
            "arg_mismatch",
            "module M\nfn take(x: Int) : Int\n  x\nend\nfn bad() : Int\n  take(\"nope\")\nend\n",
        ),
        (
            "var_decl_mismatch",
            "module M\nfn bad() : Int\n  var x: Int = \"nope\"\n  0\nend\n",
        ),
        (
            "var_reassign_mismatch",
            "module M\nfn bad() : Int\n  var x = 1\n  x = \"nope\"\n  x\nend\n",
        ),
        (
            "if_inline_mismatch",
            "module M\nfn bad() : Int\n  if true: 1 else: \"nope\"\nend\n",
        ),
        (
            "if_block_mismatch",
            "module M\nfn bad() : Int\n  if true\n    1\n  else\n    \"nope\"\n  end\nend\n",
        ),
    ];

    for (label, src) in bad_programs {
        let errs = check_errs(src)?;
        assert!(
            errs.iter().any(|d| d.code() == DiagCode::TypeError),
            "{label}: expected TypeError, got {errs:?}"
        );
    }
    Ok(())
}

#[test]
fn container_and_order_tag_laundering_rejected_and_tagged_containers_accepted() -> TestResult {
    let leaks = [
        (
            "list_launder",
            "module M\nfn leak(x: Text [pii]) : List(Text)\n  [x]\nend\n",
        ),
        (
            "map_launder",
            "module M\nfn leak(x: Text [pii]) : Map(Text, Text)\n  {\"k\": x}\nend\n",
        ),
        (
            "tuple_launder",
            "module M\nfn leak(x: Text [pii]) : (Text, Int)\n  (x, 1)\nend\n",
        ),
        (
            "chart_launder",
            "module M\nschema R\n  k: Text [pii]\n  n: Int\nend\nfn leak(t: Table(R)) : Chart\n  t |> chart_bar(x: .k, y: .n, title: \"C\")\nend\n",
        ),
        (
            "report_launder",
            "module M\nuse Report\nschema R\n  k: Text [pii]\nend\nfn leak(t: Table(R)) : Report\n  Report.new(\"R\") |> add_table(t)\nend\n",
        ),
        (
            "profile_launder",
            "module M\nschema R\n  k: Text [pii]\nend\nfn leak(t: Table(R)) : Profile\n  filtered = t |> where(.k == \"x\")\n  filtered.profile()\nend\n",
        ),
        (
            "dynamic_table_launder",
            "module M\nschema R\n  r: Text [pii]\n  c: Text\n  v: Int\nend\nfn leak(t: Table(R)) : DynamicTable\n  t |> crosstab(rows: .r, cols: .c, values: .v)\nend\n",
        ),
        (
            "sort_order_launder",
            "module M\nschema R\n  id: Int\n  ssn: Text [pii]\nend\nfn leak(t: Table(R)) : Table(id: Int)\n  t |> sort_by(.ssn) |> select(.id)\nend\n",
        ),
        (
            "union_order_launder",
            "module M\nschema R\n  id: Int\n  ssn: Text [pii]\nend\nfn leak(a: Table(id: Int), b: Table(R)) : Table(id: Int)\n  (b |> sort_by(.ssn) |> select(.id)) |> union(a)\nend\n",
        ),
        (
            "join_order_launder",
            "module M\nschema L\n  id: Int\nend\nschema R\n  id: Int\n  ssn: Text [pii]\nend\nfn leak(l: Table(L), r: Table(R)) : Table(id: Int)\n  l |> join_one(r |> sort_by(.ssn), on: .id) |> select(.id)\nend\n",
        ),
    ];

    for (label, src) in leaks {
        let errs = check_errs(src).map_err(|e| format!("{label}: {e}"))?;
        assert!(
            errs.iter().any(|d| d.code() == DiagCode::PrivacyError),
            "{label}: expected PrivacyError, got {errs:?}"
        );
    }

    let ok_src = r#"module OkContainers
use Report

schema Sec
  id: Int
  ssn: Text [pii]
  n: Int
end

fn take_list(xs: List(Text) [pii]) : List(Text) [pii]
  xs
end

fn make_map(s: Text [pii]) : Map(Text, Text) [pii]
  {"k": s}
end

fn make_pair(s: Text [pii]) : (Text, Int) [pii]
  (s, 1)
end

fn make_report_attr(t: Table(Sec)) : Report [pii]
  Report.new("R") |> add_table(t)
end

fn make_report_allow(t: Table(Sec)) : Report(allows: [pii])
  Report.new("R") |> add_table(t)
end

fn make_chart_allow(t: Table(Sec)) : Chart(allows: [pii])
  t |> chart_bar(x: .ssn, y: .n, title: "C")
end

fn make_profile_allow(t: Table(Sec)) : Profile(allows: [pii])
  filtered = t |> where(.ssn == "111")
  filtered.profile()
end

fn make_dyn_allow(t: Table(Sec)) : DynamicTable(allows: [pii])
  t |> crosstab(rows: .ssn, cols: .ssn, values: .n)
end

fn main(console: Console) : Int
  _ = take_list(["a"])
  _ = make_map("b")
  _ = make_pair("c")
  t = table
    | id | ssn   | n |
    | 1  | "111" | 5 |
  end
  _ = make_report_attr(t)
  _ = make_report_allow(t)
  _ = make_chart_allow(t)
  _ = make_profile_allow(t)
  _ = make_dyn_allow(t)
  console.print("ok")
  0
end
"#;
    assert_ok_both_engines(ok_src)
}

#[test]
fn heterogeneous_containers_and_unbound_row_tails_rejected() -> TestResult {
    let bad = [
        (
            "hetero_list",
            "module M\nfn f() : Int\n  xs = [1, \"two\"]\n  xs.len\nend\n",
        ),
        (
            "hetero_map_val",
            "module M\nfn f() : Int\n  m = {\"a\": 1, \"b\": \"two\"}\n  m.len\nend\n",
        ),
        (
            "hetero_map_key",
            "module M\nfn f() : Int\n  m = {1: \"a\", \"b\": \"c\"}\n  m.len\nend\n",
        ),
        (
            "bad_append",
            "module M\nfn f() : Int\n  xs = [1].append(\"two\")\n  xs.len\nend\n",
        ),
        (
            "bad_map_index",
            "module M\nfn f() : Int?\n  m = {\"a\": 1}\n  m[42]\nend\n",
        ),
        (
            "unbound_row_tail",
            "module M\nfn f(t: Table(id: Int, ..R)) : Table(id: Int, ..S)\n  t\nend\n",
        ),
        (
            "distinct_real_secrets_rejected",
            "module M\nfn bad(s: Secret(\"alpha\")) : Secret(\"beta\")\n  s\nend\n",
        ),
    ];

    for (label, src) in bad {
        let errs = check_errs(src)?;
        assert!(
            errs.iter().any(|d| d.code() == DiagCode::TypeError),
            "{label}: expected TypeError, got {errs:?}"
        );
    }
    Ok(())
}

#[test]
fn core_pipeline_shapes_and_bucket_copy_no_longer_fail_with_e0301() -> TestResult {
    // Exercise Core extraction, not just agreement between executable engines.
    let valid_core_pipelines = r#"module NoE0301

schema Sale
  grp: Text
  metric: Text
  day: Date
  amt: Int
end

fn pipelines(s1: Table(Sale), s2: Table(Sale)) : Int
  g = s1 |> group_by(.grp) |> where(.grp != "")
  r = s1 |> group_by(.grp) |> summarize(n: count()) |> redact(.grp)
  u = (s1 |> group_by(.grp) |> summarize(n: count())) |> union(s2 |> select(.grp) |> derive(n: 1))
  g.count() + r.count() + u.count()
end

fn main() : Int
  t1 = table
    | grp | metric | day        | amt |
    | "a" | "x"    | 2026-01-01 | 10  |
  end
  t2 = table
    | grp | metric | day        | amt |
    | "b" | "x"    | 2026-01-02 | 20  |
  end
  pipelines(t1, t2)
end
"#;
    let lowered = lower_checked_source(valid_core_pipelines)?;
    assert!(
        lowered.verified_core.is_some(),
        "{:?}",
        lowered.outside_core_reason
    );
    assert_exit_both_engines(&lowered.exec, 4);

    // Non-Text `redact` must fail in typechecking as E0201 (not Core IR E0301).
    let non_text_redact = r#"module NonTextRedact
schema R
  n: Int
end
fn bad(t: Table(R)) : Table(R)
  t |> redact(.n)
end
"#;
    let redact_errs = check_errs(non_text_redact)?;
    assert!(
        redact_errs
            .iter()
            .all(|d| d.code() != DiagCode::CoreVerifyError)
    );
    assert!(redact_errs.iter().any(|d| d.code() == DiagCode::TypeError));

    // Copying a bucketed column via `derive(b2: .b)` must NOT inherit `bucketed = true`,
    // so `suppress_small_groups` keeps its [pii] tag and blocks unapproved public export.
    let bucket_copy_leak = r#"module BucketCopyLeak
schema R
  age: Int [pii]
  score: Int
end
fn leak(t: Table(R)) : Table(b2: Text, n: Int)
  t |> derive(b: bucket(.age, cuts: [18], labels: ["young", "old"]))
    |> derive(b2: .b)
    |> group_by(.b2)
    |> summarize(n: count())
    |> suppress_small_groups(min: 5)
end
"#;
    let bucket_errs = check_errs(bucket_copy_leak)?;
    assert!(
        bucket_errs
            .iter()
            .all(|d| d.code() != DiagCode::CoreVerifyError)
    );
    assert!(
        bucket_errs
            .iter()
            .any(|d| d.code() == DiagCode::PrivacyError)
    );
    Ok(())
}

fn assert_exit_both_engines(exec: &dana::runtime::ir::ExecProgram, expected: i64) {
    let cfg = RunConfig::default();
    for run in [
        run_exec_program(exec, &cfg),
        run_exec_program_vm(exec, &cfg, &VmConfig::default()),
    ] {
        assert!(
            matches!(run, RunResult::Ok { exit_code, .. } if exit_code == expected),
            "expected exit {expected}, got {run:?}",
        );
    }
}

fn assert_all_engines_stdout(lowered: &LoweredProgram, expected_stdout: &str) -> TestResult {
    let core = lowered
        .verified_core
        .as_ref()
        .ok_or("expected verified_core for Core IR v1.0")?;
    let ora_core = run_program(4096, core, World::default()).map_err(|e| format!("{e:?}"))?;
    let vm_core = run_core_program_vm(4096, core, World::default(), &VmConfig::default())
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(ora_core.status, ExitStatus::Ok, "{ora_core:?}");
    assert_eq!(vm_core, ora_core);
    assert_eq!(ora_core.stdout, vec![expected_stdout.to_string()]);

    let cfg = RunConfig::default();
    for run in [
        run_exec_program(&lowered.exec, &cfg),
        run_exec_program_vm(&lowered.exec, &cfg, &VmConfig::default()),
    ] {
        match run {
            RunResult::Ok {
                exit_code, stdout, ..
            } => {
                assert_eq!(exit_code, 0);
                assert_eq!(stdout, vec![expected_stdout.to_string()]);
            }
            other => return Err(format!("expected RunResult::Ok, got {other:?}").into()),
        }
    }
    Ok(())
}

#[test]
fn group_metadata_survives_self_assignment() -> TestResult {
    let src = r#"module M
fn main() : Int
  t = table
    | dept | amt |
    | "A"  | 1   |
    | "B"  | 2   |
  end
  var grouped = t |> group_by(.dept)
  grouped = grouped
  (grouped |> summarize(n: count())).count()
end
"#;
    let lowered = lower_checked_source(src)?;
    assert_exit_both_engines(&lowered.exec, 2);
    Ok(())
}

#[test]
fn aligned_relational_operators_enter_core_with_engine_parity() -> TestResult {
    let cases = [
        (
            "fill_gaps",
            "t |> group_by(.day) |> summarize(n: count()) |> fill_gaps(.day, every: 1.days, fill: {n: 0})",
            3,
        ),
        (
            "fill_gaps_unfilled",
            "t |> fill_gaps(.day) |> where((.amt ?? 0) == 8)",
            1,
        ),
        (
            "pivot_wider",
            "t |> group_by(.grp, .metric) |> summarize(n: sum(.amt)) |> pivot_wider(names_from: .metric, values_from: .n, columns: [\"x\"], fill: 0)",
            2,
        ),
        ("window", "t |> window(rn: row_number(), order: .day)", 2),
    ];
    for (label, pipeline, expected) in cases {
        let src = format!(
            r##"module M
fn main(console: Console) : Int
  t = table
    | day        | grp | metric | amt |
    | 2026-01-01 | "B" | "x"    | 4   |
    | 2026-01-03 | "A" | "x"    | 8   |
  end
  r = {pipeline}
  console.print("#{{r.count()}}")
  0
end
"##
        );
        let lowered = lower_checked_source(&src)?;
        assert!(
            lowered.verified_core.is_some(),
            "{label}: expected verified_core, got {:?}",
            lowered.outside_core_reason
        );
        assert!(lowered.outside_core_reason.is_none());
        assert_all_engines_stdout(&lowered, &expected.to_string())?;
    }
    Ok(())
}

#[test]
fn constructor_labels_verify_in_core_and_corrupted_ir_fails_core_verify() -> TestResult {
    let src = r#"module M
struct Holder
  value: Text [pii]
end
fn holder(v: Text [pii]) : Holder
  Holder(value: v)
end
"#;
    let mut checked = try_check_and_lower(src).map_err(|ds| format!("{ds:?}"))?;
    let lowered = lower_program(checked.clone()).map_err(|d| format!("{d:?}"))?;
    assert!(
        lowered.verified_core.is_some(),
        "expected verified_core, got {:?}",
        lowered.outside_core_reason
    );
    assert!(lowered.outside_core_reason.is_none());

    let fun = checked
        .exec
        .funs
        .iter_mut()
        .find(|f| f.name == "holder")
        .ok_or("missing holder")?;
    let ctor = fun.body.clone();
    fun.body = ExecExpr::IfE {
        cond: Box::new(ExecExpr::Lit(Literal::Unit)),
        then_br: Box::new(ctor.clone()),
        else_br: Box::new(ctor),
    };
    let err = lower_program(checked)
        .err()
        .ok_or("Core error was downgraded")?;
    assert_eq!(err.code(), DiagCode::CoreVerifyError);
    Ok(())
}

#[test]
fn structural_type_and_privacy_checks_cover_container_boundaries() -> TestResult {
    let sources = [
        r#"module M
schema Source
  left: Int [pii]
  right: Int
end
schema Dest
  left: Int
  right: Int [pii]
end
fn convert(items: List(Table(Source))) : List(Table(Dest))
  items
end
"#,
        r#"module M
fn collect(flag: Bool, v: Text [pii]) : List(Text)
  var xs = ["public"]
  if flag
    xs = [v]
  end
  xs
end
"#,
        r#"module M
fn collect(v: Text [pii]) : List(Text)
  var xs = ["public"]
  for _ in [1]
    xs = [v]
  end
  xs
end
"#,
        r#"module M
schema R [pii]
  id: Int
end
fn summarize_ranks(t: Table(R)) : Table(rn: Int, n: Int)
  t |> window(rn: row_number(), order: .id)
    |> group_by(.rn)
    |> summarize(n: count())
    |> suppress_small_groups(min: 5)
end
"#,
    ];
    for src in sources {
        let errors = try_check_and_lower(src)
            .err()
            .ok_or("surface checker accepted invalid labels")?;
        assert!(
            errors.iter().any(|d| d.code() == DiagCode::PrivacyError),
            "{errors:?}"
        );
    }
    let errors = check_errs(
        r#"module M
fn rename(s: Secret("__FakeSecret")) : Secret("Named")
  s
end
"#,
    )?;
    assert!(errors.iter().any(|d| d.code() == DiagCode::TypeError));
    Ok(())
}

#[test]
fn contextual_coercions_preserve_existing_values() -> TestResult {
    let src = r#"module M
fn pick(flag: Bool, value: Int?) : Int?
  if flag
    7
  else
    value
  end
end
fn missing() : Int?
  n = none
  n
end
fn empty() : Map(Text, Int)
  m = {}
  m
end
fn main() : Int
  (pick(true, Some(3)) ?? 0) + (pick(false, Some(3)) ?? 0) + (missing() ?? 5) + (empty()["x"] ?? 6)
end
"#;
    let lowered = lower_checked_source(src)?;
    assert_exit_both_engines(&lowered.exec, 21);
    Ok(())
}

#[test]
fn nested_list_label_widening_verifies_in_core() -> TestResult {
    let src = r#"module M
fn widen() : List(Int) [pii]
  xs = [1]
  xs
end
fn main(console: Console) : Int
  _ = widen()
  console.print("0")
  0
end
"#;
    let lowered = lower_checked_source(src)?;
    assert!(
        lowered.verified_core.is_some(),
        "expected verified_core, got {:?}",
        lowered.outside_core_reason
    );
    assert!(lowered.outside_core_reason.is_none());
    assert_all_engines_stdout(&lowered, "0")
}

#[test]
fn declassify_clears_containers_and_db_table_error_does_not_cascade() -> TestResult {
    let declass_src = r##"module DeclassContainers
schema PiiSrc
  email: Text [pii]
end
fn take_pub_list(xs: List(Text)) : List(Text)
  xs
end
fn take_pub_pair(p: (Text, Int)) : (Text, Int)
  p
end
fn approve_containers(s: Text [pii], dc: Declassify(allows: [pii])) : (List(Text), (Text, Int))
  pub_xs = take_pub_list(dc.approve([s], reason: "approved test export"))
  pub_pair = take_pub_pair(dc.approve((s, 7), reason: "approved test export"))
  (pub_xs, pub_pair)
end
fn main(dc: Declassify(allows: [pii]), console: Console) : Int
  t = table
    | email               |
    | "alice@example.com" |
  end
  (pub_xs, pub_pair) = approve_containers(t.first!.email, dc)
  (_pa, pb) = pub_pair
  console.print("#{pub_xs.len}:#{pb}")
  0
end
"##;
    assert_ok_both_engines(declass_src)?;

    let missing_schema_src = r#"module DbCascade
fn main(db: ReadDB(App)) : Int
  n = db.table(NoSuchSchema) |> where(.a > 1) |> select(.a) |> count_check_unused()
  0
end
"#;
    let missing_clean = missing_schema_src.replace(" |> count_check_unused()", "");
    let errs = check_errs(&missing_clean)?;
    assert_eq!(
        errs.len(),
        1,
        "expected a single SchemaError without cascades, got {errs:?}"
    );
    assert_eq!(errs[0].code(), DiagCode::SchemaError);
    Ok(())
}
