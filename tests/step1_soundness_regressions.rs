use std::error::Error;

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::{CheckedProgram, check_resolved, resolve_module_in_dir};
use dana::lower::lower_program;
use dana::runtime::{RunConfig, RunResult, run_exec_program};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_exec_program_vm};

type TestResult<T = ()> = Result<T, Box<dyn Error>>;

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
    let checked = try_check_and_lower(src).map_err(|ds| format!("check error: {ds:?}"))?;
    let lowered = lower_program(checked).map_err(|d| format!("lower error: {d:?}"))?;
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
            "module M\nschema R\n  k: Text [pii]\nend\nfn leak(t: Table(R)) : Report\n  Report.new(\"R\") |> add_table(t)\nend\n",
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
fn heterogeneous_containers_and_row_rest_rejected() -> TestResult {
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
            "row_rest_rejected",
            "module M\nfn f(t: Table(id: Int, ..R)) : Int\n  t.count()\nend\n",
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
    // All former E0301 shapes must check, lower, and run identically without E0301.
    let valid_core_pipelines = r#"module NoE0301

schema Sale
  grp: Text
  metric: Text
  day: Date
  amt: Int
  ssn: Text [pii]
end

struct Holder
  email: Text [pii]
end

enum TagVal
  Tagged(v: Text [pii])
  Empty
end

fn mk_holder(s: Text [pii]) : Holder
  Holder(email: s)
end

fn mk_enum(s: Text [pii]) : TagVal
  Tagged(s)
end

fn pipelines(s1: Table(Sale), s2: Table(Sale)) : Int
  g = s1 |> group_by(.grp) |> where(.grp != "")
  w = s1 |> group_by(.grp) |> summarize(n: count()) |> window(rn: row_number())
  r = s1 |> group_by(.grp) |> summarize(n: count()) |> redact(.grp)
  f = s1 |> group_by(.day) |> summarize(n: count()) |> fill_gaps(.day, every: 1.days, fill: { n: 0 })
  p = s1 |> group_by(.grp, .metric) |> summarize(n: count()) |> pivot_wider(names_from: .metric, values_from: .n, columns: ["x"], fill: 0)
  u = (s1 |> group_by(.grp) |> summarize(n: count())) |> union(s2 |> select(.grp) |> derive(n: 1))
  _ = g.count() + w.count() + r.count() + f.count() + p.count() + u.count()
  0
end

fn main(console: Console) : Int
  _ = mk_holder("a@b")
  _ = mk_enum("c@d")
  t1 = table
    | grp | metric | day        | amt | ssn   |
    | "a" | "x"    | 2026-01-01 | 10  | "111" |
  end
  t2 = table
    | grp | metric | day        | amt | ssn   |
    | "b" | "x"    | 2026-01-02 | 20  | "222" |
  end
  res = pipelines(t1, t2)
  console.print("res=#{res}")
  0
end
"#;
    assert_ok_both_engines(valid_core_pipelines)?;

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
    |> suppress_small_groups(min_size: 5)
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
