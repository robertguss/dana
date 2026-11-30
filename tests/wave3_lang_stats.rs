use std::time::Instant;

use dana::base::SourceMap;
use dana::check::{check_resolved_with_lock, resolve_module_in_dir};
use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use dana::formats::regex::{Regex, json_get_path};
use dana::lower::lower_program;
use dana::oracle::value::{TableRow, TableVal, Val};
use dana::runtime::{RunConfig, RunResult, run_exec_program};
use dana::stats::phase2::{anova_oneway, chi_square_independence, wilcoxon_signed_rank};
use dana::syntax::{format_module, parse_module};
use dana::vm::rel_ext::{
    AsofDir, anti_join_tables, asof_join_tables, pivot_wider_table, semi_join_tables,
    union_by_name_tables,
};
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

    // 3. Oracle + VM parity for `.matches?`, `.regex_extract`, `.regex_replace`, `.json_get` + `Table(..., ..R)` syntax
    let src = r##"module Wave33Demo

fn keep_positive(t: Table(amount: Int, ..R)) : Table(amount: Int, ..R)
  t |> where(.amount > 0)
end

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
    let formatted = format_module(&parsed);
    assert!(formatted.contains("..R"));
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

#[test]
fn relational_and_stats_phase2_operators() -> TestResult {
    let left = TableVal {
        cols: vec![
            ColSpec {
                name: "id".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "ts".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows: vec![
            TableRow {
                cells: vec![Val::Int(BigInt::from(1)), Val::Int(BigInt::from(10))],
                group_meta: None,
            },
            TableRow {
                cells: vec![Val::Int(BigInt::from(2)), Val::Int(BigInt::from(25))],
                group_meta: None,
            },
            TableRow {
                cells: vec![Val::Int(BigInt::from(3)), Val::Int(BigInt::from(40))],
                group_meta: None,
            },
        ],
    };
    let right = TableVal {
        cols: vec![
            ColSpec {
                name: "id".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "ts".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "price".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows: vec![
            TableRow {
                cells: vec![
                    Val::Int(BigInt::from(1)),
                    Val::Int(BigInt::from(8)),
                    Val::Int(BigInt::from(100)),
                ],
                group_meta: None,
            },
            TableRow {
                cells: vec![
                    Val::Int(BigInt::from(2)),
                    Val::Int(BigInt::from(20)),
                    Val::Int(BigInt::from(200)),
                ],
                group_meta: None,
            },
        ],
    };

    assert_eq!(anti_join_tables(&left, &right, "id")?.rows.len(), 1);
    assert_eq!(semi_join_tables(&left, &right, "id")?.rows.len(), 2);
    let asof = asof_join_tables(&left, &right, None, "ts", AsofDir::Backward)?;
    assert_eq!(asof.rows.len(), 3);
    let stacked = union_by_name_tables(&[left.clone(), right.clone()])?;
    assert_eq!(stacked.rows.len(), 5);
    assert_eq!(stacked.cols.len(), 3);

    // pivot_wider
    let long = TableVal {
        cols: vec![
            ColSpec {
                name: "id".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "metric".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "val".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows: vec![
            TableRow {
                cells: vec![
                    Val::Int(BigInt::from(1)),
                    Val::Text("a".to_string()),
                    Val::Int(BigInt::from(10)),
                ],
                group_meta: None,
            },
            TableRow {
                cells: vec![
                    Val::Int(BigInt::from(1)),
                    Val::Text("b".to_string()),
                    Val::Int(BigInt::from(20)),
                ],
                group_meta: None,
            },
        ],
    };
    let wide = pivot_wider_table(&long, "id", "metric", "val")?;
    assert_eq!(wide.rows.len(), 1);
    assert_eq!(wide.cols.len(), 3);

    // Stats Phase 2: Wilcoxon, Chi-Square, One-Way ANOVA
    let w = wilcoxon_signed_rank(
        &[10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 22.0, 24.0],
        &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0],
    )?;
    assert!(w.p_value < 0.05);

    let chi = chi_square_independence(&[vec![50.0, 10.0], vec![10.0, 50.0]])?;
    assert!(chi.chi_square > 50.0 && chi.p_value < 0.001);

    let anova = anova_oneway(&[
        vec![1.0, 2.0, 3.0, 2.0],
        vec![10.0, 11.0, 12.0, 11.0],
        vec![20.0, 21.0, 22.0, 21.0],
    ])?;
    assert!(anova.f_stat > 100.0 && anova.p_value < 0.001);
    Ok(())
}
