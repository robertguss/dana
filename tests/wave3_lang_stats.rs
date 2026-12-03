use std::time::Instant;

use dana::base::SourceMap;
use dana::check::{check_resolved_with_lock, resolve_module_in_dir};
use dana::formats::regex::{Regex, json_get_path};
use dana::lower::lower_program;
use dana::runtime::{RunConfig, RunResult, run_exec_program};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_exec_program_vm};

type TestResult = Result<(), String>;

#[test]
fn linear_time_regex_redos_proof_json_get_and_oracle_vm_parity() -> TestResult {
    // 1. ReDoS-proof linear-time Thompson NFA: `(a+)+b` on 5,000 'a's completes in milliseconds
    let re = Regex::compile("(a+)+b")?;
    let evil = "a".repeat(5_000);
    let t0 = Instant::now();
    assert!(!re.is_match(&evil));
    assert!(
        t0.elapsed().as_millis() < 500,
        "Thompson NFA must not backtrack exponentially"
    );

    let email_re = Regex::compile("^([a-z0-9_]+)@([a-z]+\\.[a-z]+)$")?;
    assert_eq!(
        email_re.extract_group("alice_42@example.com", 1).as_deref(),
        Some("alice_42")
    );
    assert_eq!(
        email_re.extract_group("alice_42@example.com", 2).as_deref(),
        Some("example.com")
    );
    assert_eq!(
        Regex::compile("[0-9]+")?.replace_all("order 123 item 456", "N"),
        "order N item N"
    );

    // 2. JSONPath extraction
    let js = r#"{"user":{"name":"Ada","scores":[10,20,30]}}"#;
    assert_eq!(json_get_path(js, "$.user.name").as_deref(), Some("Ada"));
    assert_eq!(json_get_path(js, "$.user.scores[1]").as_deref(), Some("20"));
    assert_eq!(json_get_path(js, "$.user.missing"), None);

    // 3. Oracle + VM parity for `.matches?`, `.regex_extract`, `.regex_replace`, `.json_get`
    let src = r##"module Wave33Demo

fn main(console: Console) : Int
  s = "order-42"
  ok = s.matches?("^order-[0-9]+$")
  num = s.regex_extract("order-([0-9]+)", 1) ?? "0"
  clean = s.regex_replace("[0-9]+", "X")
  j = "{\"k\":\"ok\"}"
  jv = j.json_get("$.k") ?? "none"
  t = table
    | id | amount | raw |
    | 1  | 10     | "a-1" |
    | 2  | -5     | "b-2" |
  end
  f = t |> where(.raw.matches?("^[a-z]-[0-9]$"))
  console.print("#{ok}|#{num}|#{clean}|#{jv}|#{f.count()}")
  0
end
"##;
    let mut sm = SourceMap::new();
    let fid = sm.add_file("w33.dana".to_string(), src.to_string());
    let parsed = parse_module(fid, src).map_err(|d| d.message().to_string())?;
    let resolved = resolve_module_in_dir(fid, parsed, None, None, &mut sm)
        .map_err(|ds| ds[0].message().to_string())?;
    let checked =
        check_resolved_with_lock(&resolved, &sm, None).map_err(|ds| ds[0].message().to_string())?;
    let lowered = lower_program(checked).map_err(|d| d.message().to_string())?;

    let cfg = RunConfig::default();
    let ora = run_exec_program(&lowered.exec, &cfg);
    let vm = run_exec_program_vm(&lowered.exec, &cfg, &VmConfig::default());
    match (ora, vm) {
        (RunResult::Ok { stdout: o, .. }, RunResult::Ok { stdout: v, .. }) => {
            assert_eq!(o, v);
            assert_eq!(o, vec!["true|42|order-X|ok|2"]);
        }
        other => return Err(format!("unexpected run result: {other:?}")),
    }
    Ok(())
}
