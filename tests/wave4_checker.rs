use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use dana::base::{DiagCode, SourceMap};
use dana::check::{CheckedProgram, check_module, check_resolved, resolve_module_in_dir};
use dana::core::check::{CheckErrorKind, check_program};
use dana::core::syntax::{LTy, TagSet, Ty};
use dana::lower::lower_program;
use dana::syntax::parse_module;

type TestResult<T = ()> = Result<T, Box<dyn Error>>;

const TIER_VERIFIED_SRC: &str = r#"module Tier

schema Item
  id: Int
  name: Text
end

fn main(console: Console) : Int
  items = table
    | id | name |
    | 1  | "a"  |
    | 2  | "b"  |
  end
  kept = items |> where(.id > 1) |> select(.name)
  console.print("kept rows")
  console.print_table(kept)
  0
end
"#;

const TIER_TAGGED_TRY_SRC: &str = r#"module TaggedTry

schema Orders
  region: Text
  email: Text [pii]
  amount_cents: Int
end

fn main(files: ReadFiles, console: Console) : Result(Int, Text)
  (orders, _bad) = try files.read_csv("orders.csv", as: Orders)
  by_region = orders |> group_by(.region) |> summarize(rev: sum(.amount_cents))
  console.print_table(by_region)
  Ok(0)
end
"#;

const TIER_EXPORT_SRC: &str = r#"module ExportData

schema Row
  id: Int
  score: Int
end

fn main(out: WriteFiles("out/")) : Result(Int, Text)
  t = table
    | id | score |
    | 1  | 10    |
    | 2  | 20    |
  end
  try out.write_parquet("data.parquet", t)
  Ok(0)
end
"#;

fn tier_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("dana_w4_tier_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn tier_stdout(dir: &Path, args: &[&str]) -> Result<String, Box<dyn Error>> {
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(dir)
        .args(args)
        .output()?;
    Ok(String::from_utf8(out.stdout)?)
}

fn tier_json_field(json: &str, key: &str) -> Option<String> {
    let rest = json.split_once(&format!("\"{key}\":\""))?.1;
    Some(rest.split_once('"')?.0.to_string())
}

fn tier_checked(src: &str) -> Result<CheckedProgram, Box<dyn Error>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("tier.dana".to_string(), src.to_string());
    let module = parse_module(fid, src).map_err(|d| d.message().to_string())?;
    let resolved =
        resolve_module_in_dir(fid, module, None, None, &mut sm).map_err(|ds| format!("{ds:?}"))?;
    Ok(check_resolved(&resolved, &sm).map_err(|ds| format!("{ds:?}"))?)
}

#[test]
fn check_explain_and_run_report_the_tier_and_the_first_construct_outside_core() -> TestResult {
    let dir = tier_dir("check")?;
    fs::write(dir.join("verified.dana"), TIER_VERIFIED_SRC)?;
    fs::write(
        dir.join("interp.dana"),
        TIER_VERIFIED_SRC.replace("\"kept rows\"", "\"kept #{kept.count()} rows\""),
    )?;

    let verified = tier_stdout(&dir, &["check", "--json", "verified.dana"])?;
    assert_eq!(
        tier_json_field(&verified, "formal_tier").as_deref(),
        Some("core-v0.1-lean-verified"),
        "{verified}"
    );
    assert!(
        verified.contains("\"outside_core_reason\":null"),
        "{verified}"
    );
    assert!(
        verified.starts_with(
            "[{\"code\":\"tier\",\"severity\":\"info\",\"message\":\"core-v0.1-lean-verified\",\"file\":\"verified.dana\","
        ),
        "{verified}"
    );

    let interp = tier_stdout(&dir, &["check", "--json", "interp.dana"])?;
    assert_eq!(
        tier_json_field(&interp, "formal_tier").as_deref(),
        Some("surface-checked"),
        "{interp}"
    );
    assert!(
        tier_json_field(&interp, "outside_core_reason")
            .is_some_and(|r| r.contains("interpolation")),
        "{interp}"
    );

    assert_eq!(
        tier_stdout(&dir, &["check", "verified.dana", "interp.dana"])?,
        "verified.dana: core-v0.1-lean-verified\n\
         interp.dana: surface-checked (outside Core IR v0.1: string interpolation of a non-`Text` value)\n"
    );
    assert!(
        tier_stdout(&dir, &["explain", "interp.dana"])?.starts_with(
            "verification tier: surface-checked (outside Core IR v0.1: string interpolation of a non-`Text` value)\n"
        )
    );
    let run = tier_stdout(&dir, &["run", "--json", "verified.dana"])?;
    assert_eq!(
        tier_json_field(&run, "formal_tier").as_deref(),
        Some("core-v0.1-lean-verified"),
        "{run}"
    );
    Ok(())
}

#[test]
fn every_example_reports_a_tier_and_surface_checked_ones_say_why() -> TestResult {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut seen = 0;
    for sub in ["examples", "examples/wts"] {
        for entry in fs::read_dir(root.join(sub))? {
            let path = entry?.path();
            if path.extension().is_none_or(|ext| ext != "dana") {
                continue;
            }
            let json = tier_stdout(root, &["check", "--json", &path.display().to_string()])?;
            let tier = tier_json_field(&json, "formal_tier").unwrap_or_default();
            let has_reason =
                tier_json_field(&json, "outside_core_reason").is_some_and(|r| !r.is_empty());
            assert!(
                (tier == "surface-checked" && has_reason)
                    || (tier == "core-v0.1-lean-verified" && !has_reason),
                "{}: {json}",
                path.display()
            );
            seen += 1;
        }
    }
    assert!(seen > 0, "no example was checked");
    Ok(())
}

#[test]
fn core_rejection_is_e0301_naming_the_function_with_its_span() -> TestResult {
    let mut checked = tier_checked(TIER_VERIFIED_SRC)?;
    let main_span = checked
        .spans
        .iter()
        .find(|(id, _, _)| id == "main")
        .map(|(_, _, span)| *span);
    assert!(main_span.is_some());
    for f in &mut checked.exec.funs {
        if f.name == "main" {
            f.ret = LTy::new(Ty::Bool, TagSet::empty());
        }
    }

    let rejected = check_program(&checked.exec.try_to_core_program()?)
        .err()
        .ok_or("Core accepted the altered signature")?;
    assert_eq!(rejected.kind, CheckErrorKind::Other);
    assert_eq!(rejected.function.as_deref(), Some("main"));

    let diag = lower_program(checked)
        .err()
        .ok_or("lowering accepted the altered signature")?;
    assert_eq!(diag.code(), DiagCode::CoreVerifyError);
    assert!(
        diag.message().contains("function `main`") && diag.message().contains("compiler defect"),
        "{}",
        diag.message()
    );
    assert_eq!(diag.primary().map(|label| label.span), main_span);

    let tagged_try = tier_checked(TIER_TAGGED_TRY_SRC)?
        .exec
        .try_to_core_program()?;
    check_program(&tagged_try).map_err(|e| {
        format!("Core 1.0 should accept try/case on Result carrying tagged table columns: {e}")
    })?;

    // Actual flow taint (branching on a scalar [pii] flag before a public jump/sink) stays rejected.
    let mut scalar_flow = tier_checked(TAGGED_SINK_SRC)?;
    clear_console_allows(&mut scalar_flow);
    let rejected = check_program(&scalar_flow.exec.try_to_core_program()?)
        .err()
        .ok_or("Core accepted a scalar [pii] value printed to an untagged console")?;
    assert_eq!(rejected.kind, CheckErrorKind::Flow);
    assert_eq!(rejected.function.as_deref(), Some("show"));
    Ok(())
}

#[test]
fn attestation_receipt_tier_equals_check_tier() -> TestResult {
    let dir = tier_dir("attest")?;
    fs::write(dir.join("attest.key"), "11".repeat(32))?;
    fs::write(dir.join("export.dana"), TIER_EXPORT_SRC)?;
    tier_stdout(
        &dir,
        &[
            "run",
            "--attest",
            "--attest-key",
            "attest.key",
            "export.dana",
        ],
    )?;
    let receipt =
        fs::read_to_string(dir.join("out/data.parquet.dana-receipt.json"))?.replace("\\\"", "\"");
    let check = tier_stdout(&dir, &["check", "--json", "export.dana"])?;
    let check_tier = tier_json_field(&check, "formal_tier");
    assert!(check_tier.is_some(), "{check}");
    assert_eq!(
        tier_json_field(&receipt, "formal_tier"),
        check_tier,
        "{receipt}"
    );
    Ok(())
}

const EVENTS_CSV: &str = "id,placed_at,day,n\n\
1,2026-11-02T02:15:00Z,2026-11-02,5\n\
2,2026-01-17T06:15:00Z,2026-01-17,\n";

fn events_module(body: &str) -> String {
    format!(
        "module Cmp\n\n\
         schema Ev\n  id: Int\n  placed_at: Timestamp\n  day: Date\n  n: Int?\nend\n\n\
         fn main(files: ReadFiles, console: Console) : Result(Int, Text)\n  \
         (ev, _bad) = try files.read_csv(\"ev.csv\", as: Ev)\n{body}  Ok(0)\nend\n"
    )
}

fn type_errors(src: &str) -> TestResult<Vec<(String, String)>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave4.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| format!("parse error: {d:?}"))?;
    let Err(diags) = check_module(fid, module, None, &sm) else {
        return Err("expected a type error, but checking succeeded".into());
    };
    let mut found = Vec::new();
    for d in &diags {
        if d.code() != DiagCode::TypeError {
            return Err(format!("expected only E0201, got {diags:?}").into());
        }
        let span = d.primary().ok_or("type error without a span")?.span;
        let spanned = src
            .get(span.start as usize..span.end as usize)
            .ok_or("span outside the source")?;
        found.push((spanned.to_string(), d.hints().join("\n")));
    }
    Ok(found)
}

fn events_dir(tag: &str) -> TestResult<PathBuf> {
    let dir = std::env::temp_dir().join(format!("dana_wave4_checker_{tag}_{}", std::process::id()));
    if dir.exists() {
        fs::remove_dir_all(&dir)?;
    }
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("ev.csv"), EVENTS_CSV)?;
    Ok(dir)
}

fn dana(dir: &Path, args: &[&str]) -> TestResult<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(dir)
        .args(args)
        .output()?)
}

#[test]
fn filed_wrong_rows_program_is_rejected_at_each_operator() -> TestResult {
    let src = events_module(
        "  a = ev |> where(.placed_at > \"2026-06-01\")\n  \
         b = ev |> where(.id == \"1\")\n  \
         console.print(\"a=#{a.count()} b=#{b.count()} all=#{ev.count()}\")\n",
    );
    let errors = type_errors(&src)?;
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert_eq!(errors[0].0, ">");
    assert!(errors[0].1.contains("`2026-06-01T00:00:00Z`"), "{errors:?}");
    assert_eq!(errors[1].0, "==");
    assert!(errors[1].1.contains("without quotes: `1`"), "{errors:?}");
    Ok(())
}

#[test]
fn date_column_against_quoted_text_suggests_the_unquoted_literal() -> TestResult {
    let src = events_module("  hits = ev |> where(.day >= \"2026-06-01\")\n");
    let errors = type_errors(&src)?;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].0, ">=");
    assert!(
        errors[0]
            .1
            .contains("`Date` literal without quotes: `2026-06-01`"),
        "{errors:?}"
    );
    Ok(())
}

#[test]
fn instant_query_reports_operand_mismatch_as_a_type_error() -> TestResult {
    let dir = events_dir("query")?;
    for (pipeline, hint) in [
        (
            "|> where(.placed_at > \"2026-06-01\")",
            "`2026-06-01T00:00:00Z`",
        ),
        ("|> where(.placed_at > 2026-06-01)", ".date_in_tz("),
        ("|> where(.id == \"1\")", "without quotes: `1`"),
        ("|> where(.id and true)", "`Bool`"),
        ("|> where(.n > 1)", "??"),
    ] {
        let out = dana(&dir, &["q", "ev.csv", pipeline])?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{pipeline} succeeded");
        assert!(stderr.contains("error[E0201]"), "{pipeline}: {stderr}");
        assert!(!stderr.contains("E0301"), "{pipeline}: {stderr}");
        assert!(stderr.contains(hint), "{pipeline}: {stderr}");
    }
    let out = dana(
        &dir,
        &["q", "ev.csv", "|> where(.n == 5)", "--format", "csv"],
    )?;
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout).lines().count(), 2);
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn matching_operands_return_the_june_row_on_both_engines() -> TestResult {
    let dir = events_dir("run")?;
    let src = events_module(
        "  a = ev |> where(.placed_at > 2026-06-01T00:00:00Z)\n  \
         b = ev |> where(.placed_at.date_in_tz(\"UTC\") > 2026-06-01)\n  \
         c = ev |> where(.n == 5)\n  \
         console.print(\"a=#{a.count()} b=#{b.count()} c=#{c.count()}\")\n",
    );
    fs::write(dir.join("cmp.dana"), src)?;
    for args in [&["run", "cmp.dana"][..], &["run", "--oracle", "cmp.dana"]] {
        let out = dana(&dir, args)?;
        assert!(out.status.success(), "{args:?}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "a=1 b=1 c=1\n");
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn scalar_equality_rejects_mismatched_operands_only() -> TestResult {
    let errors = type_errors(
        "module S\n\nfn main(console: Console) : Int\n  b = 1 == \"a\"\n  \
         if b\n    console.print(\"y\")\n  end\n  0\nend\n",
    )?;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].0, "==");

    let accepted = "module S\n\nfn f() : Result(Int, Text)\n  Ok(1)\nend\n\n\
                    fn main(console: Console) : Int\n  xs = [1, 2]\n  \
                    opt = Some(1)\n  \
                    if opt == 1 and opt != none and [] != xs and Error(\"x\") != f()\n    \
                    console.print(\"y\")\n  end\n  0\nend\n";
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave4_ok.dana", accepted.to_string());
    let module = parse_module(fid, accepted).map_err(|d| format!("parse error: {d:?}"))?;
    check_module(fid, module, None, &sm).map_err(|ds| format!("check error: {ds:?}"))?;
    Ok(())
}

#[test]
fn print_table_rejects_a_tuple_argument() -> TestResult {
    let src = "module Pt\n\nschema Ev\n  id: Int\nend\n\n\
               fn main(files: ReadFiles, console: Console) : Result(Int, Text)\n  \
               (a, b) = try files.read_csv(\"ev.csv\", as: Ev)\n  \
               console.print_table((a, b))\n  Ok(0)\nend\n";
    let errors = type_errors(src)?;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].0, "(a, b)");
    Ok(())
}

fn sales_module(body: &str) -> String {
    format!(
        "module Sales\n\n\
         schema Sale\n  region: Text\n  amount: Int\n  email: Text [pii]\nend\n\n\
         schema Rate\n  region: Text\n  pct: Int\nend\n\n\
         fn pick(sales: Table(Sale), rates: Table(Rate))\n  {body}\nend\n"
    )
}

fn checker_errors(src: &str) -> TestResult<Vec<(String, String, String)>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("suggest.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| format!("parse error: {d:?}"))?;
    let Err(diags) = check_module(fid, module, None, &sm) else {
        return Err("expected a checker error, but checking succeeded".into());
    };
    let mut found = Vec::new();
    for d in &diags {
        let span = d.primary().ok_or("checker error without a span")?.span;
        let spanned = src
            .get(span.start as usize..span.end as usize)
            .ok_or("span outside the source")?;
        found.push((
            d.message().to_string(),
            spanned.to_string(),
            d.hints().join("\n"),
        ));
    }
    Ok(found)
}

#[test]
fn unknown_column_suggests_the_nearest_column_name() -> TestResult {
    for (body, hint) in [
        ("sales |> where(.amout > 5)", "did you mean `.amount`?"),
        ("sales |> select(.amuont)", "did you mean `.amount`?"),
        ("sales |> sort_by(.amout)", "did you mean `.amount`?"),
        (
            "sales |> group_by(.regon) |> summarize(n: count())",
            "did you mean `.region`?",
        ),
        (
            "sales |> join_many_to_one(rates, on: .regon)",
            "did you mean `.region`?",
        ),
        ("sales |> where(.zzz > 5)", ""),
    ] {
        let errors = checker_errors(&sales_module(body))?;
        let first = errors.first().ok_or("no checker error")?;
        assert_eq!(first.2, hint, "{body}: {errors:?}");
        assert!(
            errors.iter().all(|e| !e.0.contains("Unit")),
            "{body}: {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn unknown_verb_points_at_the_verb_and_suggests_a_dana_verb() -> TestResult {
    for (verb, hint) in [
        ("sumarize", "did you mean `summarize`?"),
        ("filter", "did you mean `where`?"),
        ("mutate", "did you mean `derive`?"),
        ("order_by", "did you mean `sort_by` or `sort_desc`?"),
        ("arrange", "did you mean `sort_by` or `sort_desc`?"),
        ("sort", "did you mean `sort_by` or `sort_desc`?"),
        ("head", "did you mean `limit`?"),
        ("take", "did you mean `limit`?"),
        ("agg", "did you mean `summarize`?"),
        ("aggregate", "did you mean `summarize`?"),
        ("frobnicate", ""),
    ] {
        let errors = checker_errors(&sales_module(&format!("sales |> {verb}(.amount > 1)")))?;
        assert_eq!(errors.len(), 1, "{verb}: {errors:?}");
        assert_eq!(
            errors[0],
            (
                format!("unknown table pipeline verb `{verb}`"),
                verb.to_string(),
                hint.to_string()
            ),
        );
    }
    Ok(())
}

#[test]
fn single_quoted_text_gets_the_double_quote_hint() -> TestResult {
    let src = sales_module("sales |> where(.region == 'East')");
    let mut sm = SourceMap::new();
    let fid = sm.add_file("quote.dana", src.clone());
    let Err(diag) = parse_module(fid, &src) else {
        return Err("a single-quoted string parsed".into());
    };
    assert_eq!(diag.code(), DiagCode::LexError);
    assert_eq!(diag.message(), "unexpected character `'`");
    assert_eq!(diag.hints(), ["text literals use double quotes"]);
    Ok(())
}

#[test]
fn join_on_a_key_named_alike_on_both_sides_names_the_key_and_the_fix() -> TestResult {
    let join_module = |right_col: &str, join: &str| {
        format!(
            "module JoinMsg\n\n\
             schema A\n  id: Int\n  v: Text\nend\n\n\
             schema B\n  id: Int\n  {right_col}: Text\nend\n\n\
             fn pair(a: Table(A), b: Table(B))\n  a |> {join}\nend\n"
        )
    };
    let key_message = "join key `.id` is on both sides: `left.id == right.id` keeps both `id` columns, which collide";
    let key_hint = "write `on: .id` to keep one `id` column, or pass `suffixes: (\"_left\", \"_right\")` to keep both";

    let errors = checker_errors(&join_module("y", "join_many(b, on: left.id == right.id)"))?;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].0, key_message);
    assert_eq!(errors[0].2, key_hint);

    let errors = checker_errors(&join_module("v", "join_many(b, on: left.id == right.id)"))?;
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert_eq!(errors[0].0, key_message);
    assert!(
        errors[1]
            .0
            .starts_with("overlapping non-key join column(s): v;"),
        "{errors:?}"
    );

    for fix in [
        "join_many(b, on: .id)",
        "join_many(b, on: left.id == right.id, suffixes: (\"_left\", \"_right\"))",
    ] {
        let src = join_module("y", fix);
        let mut sm = SourceMap::new();
        let fid = sm.add_file("join_fix.dana", src.clone());
        let module = parse_module(fid, &src).map_err(|d| format!("parse error: {d:?}"))?;
        check_module(fid, module, None, &sm).map_err(|ds| format!("{fix}: {ds:?}"))?;
    }
    Ok(())
}

#[test]
fn suggestion_for_a_tagged_column_names_the_column_and_no_cell_value() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dana_wave4_suggest_{}", std::process::id()));
    if dir.exists() {
        fs::remove_dir_all(&dir)?;
    }
    fs::create_dir_all(&dir)?;
    fs::write(
        dir.join("people.csv"),
        "region,email\nEast,ada@example.com\nWest,bob@example.com\n",
    )?;
    let shown = dana(&dir, &["q", "people.csv", "|> limit(1)"])?;
    assert!(
        String::from_utf8_lossy(&shown.stdout).contains("[REDACTED:pii]"),
        "{shown:?}"
    );
    let out = dana(&dir, &["q", "people.csv", "|> where(.emial == \"x\")"])?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{out:?}");
    assert!(
        stderr.contains("= hint: did you mean `.email`?"),
        "{stderr}"
    );
    assert!(!stderr.contains("example.com"), "{stderr}");
    assert!(out.stdout.is_empty(), "{out:?}");
    fs::remove_dir_all(&dir)?;
    Ok(())
}

const ORDERS_MIN_CSV: &str = "order_id,email,region,amount_cents\n\
1,a@example.com,East,100\n\
2,b@example.com,West,250\n\
3,c@example.com,East,50\n";

const PII_MIN_SRC: &str = r#"module PiiMin

schema Orders
  order_id: Int
  email: Text [pii]
  region: Text
  amount_cents: Int
end

fn main(files: ReadFiles, console: Console) : Result(Int, Text)
  (orders, _bad) = try files.read_csv("orders_min.csv", as: Orders)
  by_region = orders |> group_by(.region) |> summarize(rev: sum(.amount_cents))
  console.print_table(by_region)
  Ok(0)
end
"#;

const TAGGED_SINK_SRC: &str = "module Sink\n\n\
fn show(label: Text [pii], console: Console(allows: [pii])) : Int\n  \
console.print(label)\n  0\nend\n";

#[test]
fn tagged_read_through_try_or_case_runs_surface_checked_on_both_engines() -> TestResult {
    let dir = tier_dir("tagged_read")?;
    fs::write(dir.join("orders_min.csv"), ORDERS_MIN_CSV)?;
    let case_src = PII_MIN_SRC.replace(
        "try files.read_csv(\"orders_min.csv\", as: Orders)",
        "case files.read_csv(\"orders_min.csv\", as: Orders)\n    \
         Ok(parsed): parsed\n    Error(failure):\n      return Error(failure)\n  end",
    );
    assert_ne!(case_src, PII_MIN_SRC);
    for (file, src) in [
        ("pii_min.dana", PII_MIN_SRC.to_string()),
        ("pii_case.dana", case_src),
        ("no_pii.dana", PII_MIN_SRC.replace(" [pii]", "")),
    ] {
        fs::write(dir.join(file), src)?;
        for args in [&["run", file][..], &["run", "--oracle", file]] {
            let out = dana(&dir, args)?;
            assert!(out.status.success(), "{args:?}: {out:?}");
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                "| region | rev |\n| ------ | --- |\n| East   | 150 |\n| West   | 250 |\n",
                "{args:?}"
            );
        }
        let json = tier_stdout(&dir, &["check", "--json", file])?;
        let tier = tier_json_field(&json, "formal_tier");
        let reason = tier_json_field(&json, "outside_core_reason");
        assert!(
            matches!(
                tier.as_deref(),
                Some("core-v0.1-lean-verified" | "core-v1.0-lean-verified")
            ),
            "{file}: {json}"
        );
        assert_eq!(reason, None, "{file}: {json}");
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn core_rejections_outside_the_tagged_branch_rule_stay_e0301() -> TestResult {
    let mut tagged_try = tier_checked(PII_MIN_SRC)?;
    for f in &mut tagged_try.exec.funs {
        for (_, lty) in &mut f.params {
            lty.tags = TagSet::singleton("undeclared");
        }
    }
    let rejected = check_program(&tagged_try.exec.try_to_core_program()?)
        .err()
        .ok_or("Core accepted an undeclared tag in a signature")?;
    assert_eq!(rejected.kind, CheckErrorKind::Other);
    assert_eq!(rejected.function.as_deref(), Some("main"));
    assert_eq!(
        lower_program(tagged_try).err().map(|d| d.code()),
        Some(DiagCode::CoreVerifyError)
    );

    let mut sink = tier_checked(TAGGED_SINK_SRC)?;
    clear_console_allows(&mut sink);
    let rejected = check_program(&sink.exec.try_to_core_program()?)
        .err()
        .ok_or("Core accepted a tagged value at a sink that allows no tags")?;
    assert_eq!(rejected.kind, CheckErrorKind::Flow);
    assert_eq!(rejected.function.as_deref(), Some("show"));
    assert_eq!(
        lower_program(sink).err().map(|d| d.code()),
        Some(DiagCode::CoreVerifyError)
    );
    Ok(())
}

fn clear_console_allows(checked: &mut CheckedProgram) {
    for f in &mut checked.exec.funs {
        for (_, lty) in &mut f.params {
            if matches!(lty.ty, Ty::Console(_)) {
                lty.ty = Ty::Console(TagSet::empty());
            }
        }
    }
}

#[test]
fn tagged_column_at_a_table_sink_stays_e0301_in_a_function_with_a_tagged_read() -> TestResult {
    let prints_tagged_column = PII_MIN_SRC
        .replace("console: Console)", "console: Console(allows: [pii]))")
        .replace(
            "console.print_table(by_region)",
            "console.print_table(orders)",
        );
    let mut leak = tier_checked(&prints_tagged_column)?;
    clear_console_allows(&mut leak);
    let rejected = check_program(&leak.exec.try_to_core_program()?)
        .err()
        .ok_or("Core printed a tagged column on a console that allows no tags")?;
    assert_eq!(rejected.kind, CheckErrorKind::Other);
    assert_eq!(rejected.function.as_deref(), Some("main"));
    assert_eq!(
        lower_program(leak).err().map(|d| d.code()),
        Some(DiagCode::CoreVerifyError)
    );
    Ok(())
}

const GROUPED_RESULT_SRC: &str = r#"module GroupedResult

schema Order
  region: Text
  amount_cents: Int
end

fn by_region(orders: Table(Order))
  orders |> group_by(.region)
end

fn main(console: Console) : Int
  orders = table
    | region | amount_cents |
    | "East" | 100          |
    | "West" | 250          |
    | "East" | 50           |
  end
  console.print_table(by_region(orders) |> summarize(rev: sum(.amount_cents)))
  0
end
"#;

#[test]
fn grouped_table_returned_by_a_function_is_summarised_by_its_caller_on_both_engines() -> TestResult
{
    let dir = tier_dir("grouped_result")?;
    fs::write(dir.join("grouped.dana"), GROUPED_RESULT_SRC)?;
    for args in [
        &["run", "grouped.dana"][..],
        &["run", "--oracle", "grouped.dana"],
    ] {
        let out = dana(&dir, args)?;
        assert!(out.status.success(), "{args:?}: {out:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "| region | rev |\n| ------ | --- |\n| East   | 150 |\n| West   | 250 |\n",
            "{args:?}"
        );
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn instant_query_and_trace_run_the_filed_group_by_pipeline() -> TestResult {
    let dir = tier_dir("grouped_instant")?;
    fs::write(dir.join("orders_min.csv"), ORDERS_MIN_CSV)?;

    let grouped = dana(&dir, &["q", "orders_min.csv", "|> group_by(.region)"])?;
    assert!(grouped.status.success(), "{grouped:?}");
    assert!(
        String::from_utf8_lossy(&grouped.stdout).contains("(3 rows, 4 cols)"),
        "{grouped:?}"
    );

    let pipeline = "|> group_by(.region) |> summarize(rev: sum(.amount_cents))";
    let query = dana(&dir, &["q", "orders_min.csv", pipeline, "--format", "csv"])?;
    assert_eq!(
        String::from_utf8_lossy(&query.stdout),
        "region,rev\nEast,150\nWest,250\n"
    );
    let trace = dana(&dir, &["trace", "orders_min.csv", pipeline])?;
    assert!(trace.status.success(), "{trace:?}");
    let waterfall = String::from_utf8_lossy(&trace.stdout);
    assert!(
        waterfall.contains("| 1 | group_by(.region) | 3 | +0 |"),
        "{waterfall}"
    );
    assert!(
        waterfall.contains("| 2 | summarize(rev: sum(.amount_cents)) | 2 | -1 |"),
        "{waterfall}"
    );
    fs::remove_dir_all(&dir)?;
    Ok(())
}

const REGIONS_CSV: &str = "region,amount_cents\nEast,100\nNorth,75\nEast,50\nWest,250\n";

const AFTER_SUMMARIZE: [(&str, &str); 6] = [
    ("where(.n > 1)", "region,n\nEast,2\n"),
    ("select(.n)", "n\n2\n1\n1\n"),
    ("drop(.n)", "region\nEast\nNorth\nWest\n"),
    (
        "rename(orders: .n)",
        "region,orders\nEast,2\nNorth,1\nWest,1\n",
    ),
    (
        "derive(twice: .n * 2)",
        "region,n,twice\nEast,2,4\nNorth,1,2\nWest,1,2\n",
    ),
    ("distinct(.n)", "region,n\nEast,2\nNorth,1\n"),
];

fn after_summarize_module(verb: &str) -> String {
    format!(
        "module AfterSummarize\n\n\
         schema Order\n  region: Text\n  amount_cents: Int\nend\n\n\
         fn shaped(orders: Table(Order))\n  \
         orders |> group_by(.region) |> summarize(n: count()) |> {verb}\nend\n\n\
         fn main(console: Console) : Int\n  \
         orders = table\n    \
         | region  | amount_cents |\n    \
         | \"East\"  | 100          |\n    \
         | \"North\" | 75           |\n    \
         | \"East\"  | 50           |\n    \
         | \"West\"  | 250          |\n  \
         end\n  \
         console.print_table(shaped(orders))\n  0\nend\n"
    )
}

fn printed_table_as_csv(stdout: &str) -> String {
    stdout
        .lines()
        .filter(|line| !line.starts_with("| -"))
        .map(|line| {
            let cells: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
            cells.join(",") + "\n"
        })
        .collect()
}

#[test]
fn table_verb_after_summarize_is_a_function_result_on_both_engines() -> TestResult {
    let dir = tier_dir("after_summarize_fn")?;
    for (verb, rows) in AFTER_SUMMARIZE {
        fs::write(dir.join("shaped.dana"), after_summarize_module(verb))?;
        for args in [
            &["run", "shaped.dana"][..],
            &["run", "--oracle", "shaped.dana"],
        ] {
            let out = dana(&dir, args)?;
            assert!(out.status.success(), "{verb} {args:?}: {out:?}");
            assert_eq!(
                printed_table_as_csv(&String::from_utf8_lossy(&out.stdout)),
                rows,
                "{verb} {args:?}"
            );
        }
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn table_verb_after_summarize_runs_as_an_instant_query() -> TestResult {
    let dir = tier_dir("after_summarize_q")?;
    fs::write(dir.join("regions.csv"), REGIONS_CSV)?;
    let query = |pipeline: &str| dana(&dir, &["q", "regions.csv", pipeline, "--format", "csv"]);
    for (verb, rows) in AFTER_SUMMARIZE {
        let out = query(&format!(
            "|> group_by(.region) |> summarize(n: count()) |> {verb}"
        ))?;
        assert!(out.status.success(), "{verb}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), rows, "{verb}");
    }
    let still_grouped =
        query("|> group_by(.region) |> where(.amount_cents > 60) |> summarize(n: count())")?;
    assert_eq!(
        String::from_utf8_lossy(&still_grouped.stdout),
        "region,n\nEast,1\nNorth,1\nWest,1\n"
    );
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn suppress_small_groups_must_follow_summarize_directly() -> TestResult {
    let verbs = AFTER_SUMMARIZE.iter().map(|(verb, _)| *verb);
    for verb in std::iter::once("sort_by(.n)").chain(verbs) {
        let errors = checker_errors(&sales_module(&format!(
            "sales |> group_by(.region) |> summarize(n: count()) |> {verb} \
             |> suppress_small_groups(min: 5)"
        )))?;
        assert_eq!(errors.len(), 1, "{verb}: {errors:?}");
        assert_eq!(
            errors[0].0,
            "`suppress_small_groups` requires a summarized table (after `summarize(...)`)",
            "{verb}"
        );
    }
    Ok(())
}
