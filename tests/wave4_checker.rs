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
fn every_example_reports_a_tier_and_a_reason() -> TestResult {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut seen = 0;
    for sub in ["examples", "examples/wts"] {
        for entry in fs::read_dir(root.join(sub))? {
            let path = entry?.path();
            if path.extension().is_none_or(|ext| ext != "dana") {
                continue;
            }
            let json = tier_stdout(root, &["check", "--json", &path.display().to_string()])?;
            assert!(
                tier_json_field(&json, "formal_tier").is_some_and(|t| !t.is_empty()),
                "{}: {json}",
                path.display()
            );
            assert!(
                tier_json_field(&json, "outside_core_reason").is_some_and(|r| !r.is_empty()),
                "{}: {json}",
                path.display()
            );
            seen += 1;
        }
    }
    assert_eq!(seen, 13);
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
    let rejected = check_program(&tagged_try)
        .err()
        .ok_or("Core accepted a jump out of a branch on a tagged payload")?;
    assert_eq!(rejected.kind, CheckErrorKind::Flow);
    assert_eq!(rejected.function.as_deref(), Some("main"));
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
fn row_operand_mismatches_name_the_fix() -> TestResult {
    for (predicate, operator, hint) in [
        (".placed_at > 2026-06-01", ">", ".date_in_tz("),
        (
            ".day >= \"2026-06-01\"",
            ">=",
            "`Date` literal without quotes: `2026-06-01`",
        ),
        (".id and true", "and", "`Bool`"),
        (".n > 1", ">", "??"),
    ] {
        let src = events_module(&format!("  hits = ev |> where({predicate})\n"));
        let errors = type_errors(&src)?;
        assert_eq!(errors.len(), 1, "{predicate}: {errors:?}");
        assert_eq!(errors[0].0, operator, "{predicate}");
        assert!(errors[0].1.contains(hint), "{predicate}: {errors:?}");
    }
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
