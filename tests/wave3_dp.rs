use dana::base::FileId;
use dana::check::parse_policy;
use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use dana::oracle::value::{TableRow, TableVal, Val};
use dana::stats::dp::{PrivacyBudget, dp_count, dp_mean, dp_sum, suppress_l_diverse};

type TestResult = Result<(), String>;

#[test]
fn differential_privacy_budget_accounting_secret_guard_and_l_diversity() -> TestResult {
    // 1. Policy directives: `budget_ceiling` & `min_l_diversity`
    let pol = parse_policy(
        FileId(0),
        "version 1\nmin_group_size 5\nmin_l_diversity 3\nbudget_ceiling 1.5\n",
    )
    .map_err(|d| d.message().to_string())?;
    assert_eq!(pol.min_l_diversity, Some(3));
    assert_eq!(pol.dp_epsilon_ceiling_micros, Some(1_500_000));

    // 2. DP count, sum, mean with OpenSSL CSPRNG Laplace noise & strict budget exhaustion
    let mut rows = Vec::new();
    for i in 1..=200i64 {
        rows.push(TableRow {
            cells: vec![
                Val::Text(if i <= 100 { "north" } else { "south" }.to_string()),
                Val::Text(if i <= 100 {
                    // Homogeneous sensitive diagnosis in `north` (l = 1 < 2 -> suppressed!)
                    "flu".to_string()
                } else {
                    format!("cond_{}", i % 4)
                }),
                Val::Int(BigInt::from(50 + (i % 50))),
            ],
            group_meta: None,
        });
    }
    let tv = TableVal {
        cols: vec![
            ColSpec {
                name: "region".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "diagnosis".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::singleton("health"),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "bill".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::singleton("pii"),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows,
    };

    let mut budget = PrivacyBudget::new(1.5, 1e-6)?;
    let (cnt, cnt_tags) = dp_count(&tv, &mut budget, 0.5)?;
    assert!(cnt_tags.is_empty());
    assert!((cnt - 200.0).abs() < 40.0, "dp_count way off: {cnt}");

    let (sum, sum_tags) = dp_sum(&tv, "bill", 0.0, 200.0, &mut budget, 0.5)?;
    assert!(sum_tags.is_empty());
    assert!(
        sum > 5_000.0 && sum < 25_000.0,
        "dp_sum out of plausible range: {sum}"
    );

    let (mean, mean_tags) = dp_mean(&tv, "bill", 0.0, 200.0, &mut budget, 0.5)?;
    assert!(mean_tags.is_empty());
    assert!((0.0..=200.0).contains(&mean));

    // Budget is now exhausted (1.5 / 1.5 spent) -> next release MUST fail closed!
    assert!(dp_count(&tv, &mut budget, 0.1).is_err());

    let audit = budget.render_audit_lines();
    assert_eq!(audit.len(), 3);
    assert!(audit[0].starts_with("[AUDIT:dp mechanism=dp_count"));

    // 3. `[secret]` column can NEVER be declassified via DP
    let secret_tv = TableVal {
        cols: vec![ColSpec {
            name: "api_key".to_string(),
            ty: ScalarTy::Int,
            tags: TagSet::singleton("secret"),
            bucketed: false,
            agg_kind: AggKind::Raw,
        }],
        rows: vec![TableRow {
            cells: vec![Val::Int(BigInt::from(1))],
            group_meta: None,
        }],
    };
    let mut fresh_budget = PrivacyBudget::new(5.0, 0.0)?;
    assert!(dp_sum(&secret_tv, "api_key", 0.0, 10.0, &mut fresh_budget, 1.0).is_err());

    // 4. l-diversity drops homogeneous `north` (100 rows, l=1) and keeps diverse `south` (100 rows, l=4)
    let (l_tv, suppressed) = suppress_l_diverse(&tv, &["region"], "diagnosis", 5, 3)?;
    assert_eq!(suppressed, 100);
    assert_eq!(l_tv.rows.len(), 100);
    Ok(())
}
