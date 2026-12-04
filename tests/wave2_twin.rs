use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;

use dana::formats::crypto::{sha256, to_hex_lower};
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::twin::{
    ColMarginal, FkSpec, TwinExtractOpts, TwinOutputFormat, TwinSynthOpts,
    extract_multi_table_profile, synthesize_twin,
};
use dana::oracle::value::{render_public_val, unwrap_numeric_float};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w21_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn pearson(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len().min(ys.len()) as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    num / (dx2 * dy2).sqrt()
}

#[test]
fn twin_preserves_copula_correlation_fk_coherence_and_leaks_zero_pii() -> TestResult {
    let dir = temp_dir("copula");
    let mut cust_csv = String::from("id,email,ssn,tier,income,spend\n");
    let mut real_secrets = Vec::new();
    for i in 1..=60 {
        let email = format!("real_person_{i}@realcorp.org");
        let ssn = format!("123-{:02}-{:04}", (i % 80) + 10, 1000 + i);
        real_secrets.push(email.clone());
        real_secrets.push(ssn.clone());
        let tier = if i <= 2 {
            "ultra_rare_vip"
        } else if i % 2 == 0 {
            "gold"
        } else {
            "silver"
        };
        let income = 30_000 + i * 1_500;
        let spend = (income as f64 * 0.25 + ((i % 5) as f64) * 150.0) as i64;
        cust_csv.push_str(&format!("{i},{email},{ssn},{tier},{income},{spend}\n"));
    }
    let cust_path = dir.join("customers.csv");
    fs::write(&cust_path, &cust_csv).map_err(|e| e.to_string())?;

    let mut ord_csv = String::from("order_id,customer_id,amount\n");
    for j in 1..=120 {
        let cid = ((j - 1) % 60) + 1;
        let amt = 50 + ((j * 7) % 500) * 20;
        ord_csv.push_str(&format!("{j},{cid},{amt}\n"));
    }
    let ord_path = dir.join("orders.csv");
    fs::write(&ord_path, &ord_csv).map_err(|e| e.to_string())?;

    let c_loaded = load_instant_source(
        &cust_path.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;
    let o_loaded = load_instant_source(
        &ord_path.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;

    let profile = extract_multi_table_profile(
        &[
            ("customers".to_string(), c_loaded.table.clone()),
            ("orders".to_string(), o_loaded.table.clone()),
        ],
        &TwinExtractOpts {
            min_group_size: 5,
            // Keep this fidelity fixture's perturbations small; wave4 exercises
            // much stronger noise independently of synthesis fidelity.
            epsilon: Some(20.0),
            explicit_fks: vec![FkSpec {
                child_table: "orders".to_string(),
                child_col: "customer_id".to_string(),
                parent_table: "customers".to_string(),
                parent_col: "id".to_string(),
            }],
        },
    )?;

    // Rare category `ultra_rare_vip` (count 2 < min_group_size 5) must NOT appear in profile
    let tier_col = profile.tables[0]
        .cols
        .iter()
        .find(|c| c.name == "tier")
        .ok_or("missing tier col")?;
    if let ColMarginal::Categorical { categories } = &tier_col.marginal {
        assert!(
            categories.iter().all(|(k, _)| k != "ultra_rare_vip"),
            "rare category below min_group_size leaked into profile: {categories:?}"
        );
    } else {
        return Err("expected Categorical marginal for tier".to_string());
    }

    let sqlite_out = dir.join("twin.db");
    let res = synthesize_twin(
        &profile,
        &sqlite_out,
        &TwinSynthOpts {
            seed: 77,
            row_override: Some(200),
            format: TwinOutputFormat::Sqlite,
            ..TwinSynthOpts::default()
        },
    )?;

    assert!(
        res.manifest_json
            .contains("\"zero_real_sensitive_records\":true")
    );
    assert!(res.manifest_json.contains("\"epsilon\":20"));
    assert_eq!(
        res.tables,
        [("customers".to_string(), 200), ("orders".to_string(), 200)]
    );
    let read_back = |table: &str| {
        load_instant_source(
            &format!("{}::{table}", sqlite_out.display()),
            &dir,
            &InstantLoadOpts::default(),
        )
        .map(|loaded| loaded.table.to_table_val())
    };
    let syn_cust = &read_back("customers")?;
    let syn_ord = &read_back("orders")?;
    assert_eq!((syn_cust.rows.len(), syn_ord.rows.len()), (200, 200));

    // Check synthesized emails use @example.invalid
    let email_idx = syn_cust
        .cols
        .iter()
        .position(|c| c.name == "email")
        .unwrap();
    for r in &syn_cust.rows {
        let val = render_public_val(&r.cells[email_idx]);
        assert!(val.ends_with("@example.invalid"), "unexpected email: {val}");
    }

    // Check Gaussian copula preserved strong income <-> spend correlation
    let inc_idx = syn_cust
        .cols
        .iter()
        .position(|c| c.name == "income")
        .unwrap();
    let spd_idx = syn_cust
        .cols
        .iter()
        .position(|c| c.name == "spend")
        .unwrap();
    let incs: Vec<f64> = syn_cust
        .rows
        .iter()
        .filter_map(|r| unwrap_numeric_float(&r.cells[inc_idx]))
        .collect();
    let spds: Vec<f64> = syn_cust
        .rows
        .iter()
        .filter_map(|r| unwrap_numeric_float(&r.cells[spd_idx]))
        .collect();
    let r_corr = pearson(&incs, &spds);
    assert!(
        r_corr > 0.65,
        "Gaussian copula should preserve strong income<->spend correlation, got r={r_corr:.3}"
    );

    // The source has zero fanout variance. With equal generated table sizes,
    // every customer should have exactly one order, with no sampling variance.
    let pk_idx = syn_cust.cols.iter().position(|c| c.name == "id").unwrap();
    let fk_idx = syn_ord
        .cols
        .iter()
        .position(|c| c.name == "customer_id")
        .unwrap();
    let mut parent_ids: HashSet<String> = syn_cust
        .rows
        .iter()
        .map(|r| render_public_val(&r.cells[pk_idx]))
        .collect();
    for r in &syn_ord.rows {
        let cid = render_public_val(&r.cells[fk_idx]);
        assert!(
            parent_ids.remove(&cid),
            "unknown or repeated order.customer_id={cid}"
        );
    }
    assert!(
        parent_ids.is_empty(),
        "some generated customers have no orders"
    );

    // Also verify Parquet bundle output
    let pq_dir = dir.join("twin_parquet");
    let pq_res = synthesize_twin(
        &profile,
        &pq_dir,
        &TwinSynthOpts {
            seed: 99,
            row_override: Some(50),
            format: TwinOutputFormat::Parquet,
            ..TwinSynthOpts::default()
        },
    )?;
    assert!(pq_dir.join("customers.parquet").is_file());
    assert!(pq_dir.join("orders.parquet").is_file());
    assert!(pq_res.manifest_path.is_file());

    let csv_dir = dir.join("twin_csv");
    let csv_res = synthesize_twin(
        &profile,
        &csv_dir,
        &TwinSynthOpts {
            seed: 99,
            row_override: Some(5000),
            format: TwinOutputFormat::Csv,
            ..TwinSynthOpts::default()
        },
    )?;
    let artifacts = [
        pq_dir.join("customers.parquet"),
        pq_dir.join("orders.parquet"),
        csv_dir.join("customers.csv"),
        csv_dir.join("orders.csv"),
        sqlite_out,
        res.manifest_path,
        pq_res.manifest_path,
        csv_res.manifest_path,
    ];
    let mut digests = Vec::new();
    for artifact in &artifacts {
        let bytes = fs::read(artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
        let lossy = String::from_utf8_lossy(&bytes);
        for secret in &real_secrets {
            assert!(
                !lossy.contains(secret),
                "REAL PII LEAKED into {}: {secret}",
                artifact.display()
            );
        }
        digests.push(to_hex_lower(&sha256(&bytes)));
    }
    assert!(
        !res.manifest_json.contains("\"seed\""),
        "epsilon-noisy twin manifest must omit PRNG seed: {}",
        res.manifest_json
    );
    assert!(
        res.manifest_json
            .contains("\"noise_source\":\"openssl-csprng\""),
        "expected openssl-csprng marker in manifest: {}",
        res.manifest_json
    );

    // Extraction draws fresh CSPRNG noise, independent of the synthesis seed.
    let profile_again = extract_multi_table_profile(
        &[
            ("customers".to_string(), c_loaded.table),
            ("orders".to_string(), o_loaded.table),
        ],
        &TwinExtractOpts {
            min_group_size: 5,
            epsilon: Some(20.0),
            explicit_fks: vec![FkSpec {
                child_table: "orders".to_string(),
                child_col: "customer_id".to_string(),
                parent_table: "customers".to_string(),
                parent_col: "id".to_string(),
            }],
        },
    )?;
    assert_ne!(
        format!("{profile:?}"),
        format!("{profile_again:?}"),
        "expected fresh noise on each extraction"
    );

    // Re-running synthesis on the same extracted profile with the same synthesis seed is deterministic.
    let replay_dir = dir.join("twin_replay");
    let _ = synthesize_twin(
        &profile,
        &replay_dir,
        &TwinSynthOpts {
            seed: 99,
            row_override: Some(50),
            format: TwinOutputFormat::Parquet,
            ..TwinSynthOpts::default()
        },
    )?;
    for name in ["customers.parquet", "orders.parquet"] {
        let b1 = fs::read(pq_dir.join(name)).map_err(|e| e.to_string())?;
        let b2 = fs::read(replay_dir.join(name)).map_err(|e| e.to_string())?;
        assert_eq!(b1, b2, "synthesis replay mismatch for {name}");
    }
    assert_eq!(digests.len(), 8);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
