use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use dana::base::{DiagCode, SourceMap};
use dana::check::{CheckedProgram, check_resolved, resolve_module_in_dir};
use dana::core::check::{CheckErrorKind, check_program};
use dana::core::syntax::{LTy, TagSet, Ty};
use dana::lower::lower_program;
use dana::syntax::parse_module;

type TestResult = Result<(), Box<dyn Error>>;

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
