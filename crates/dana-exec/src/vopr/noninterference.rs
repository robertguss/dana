#![forbid(unsafe_code)]

use crate::formats::parquet::ParquetCompression;
use crate::runtime::dry_run::dry_run_with_preview;
use crate::runtime::fault::record_event;
use crate::runtime::{DurabilityConfig, PreviewMode, RunConfig, run_with_config_opts};
use crate::vopr::diff::VOPR_HMAC_SECRET;
use crate::vopr::rng::{SeedRng, TempSandbox};
use crate::vopr::scenario::{
    FactRow, PipelineFamily, Scenario, SuppressKind, render_dims_csv, render_facts_csv,
    render_file_scenario,
};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

const SENTINEL_A: &str = "VOPR_SECRET_ALPHA_00112233";
const SENTINEL_B: &str = "VOPR_SECRET_OMEGA_99887766554433221100_EXTRA";

type PreviewPair = (Result<String, String>, Result<String, String>);

#[derive(Debug, PartialEq, Eq)]
struct RunArtifacts {
    run_res: Result<String, String>,
    report_bytes: Option<Vec<u8>>,
    quarantine_bytes: Option<Vec<u8>>,
    strict_preview: Result<String, String>,
    human_preview: Result<String, String>,
    ledger_bytes: Option<Vec<u8>>,
}

pub fn run_ni_scenario(sc: &Scenario) -> Result<(), String> {
    if sc.family == PipelineFamily::RejectionBoundary {
        return Ok(());
    }
    let rendered = render_file_scenario(sc);
    let policy = parse_policy(rendered.policy_src.as_bytes())
        .map_err(|e| format!("ni policy parse error: {e}"))?;
    let lock = parse_lock(rendered.lock_src.as_bytes())
        .map_err(|e| format!("ni lock parse error: {e}"))?;

    let facts_a = with_secret_sentinel(&sc.facts, SENTINEL_A);
    let facts_b = with_secret_sentinel(&sc.facts, SENTINEL_B);

    let art_a = execute_variant(
        sc,
        &rendered.dana_src,
        &policy,
        &lock,
        &facts_a,
        "ni_a",
        None,
    )?;
    let art_b = execute_variant(
        sc,
        &rendered.dana_src,
        &policy,
        &lock,
        &facts_b,
        "ni_b",
        None,
    )?;

    assert_no_sentinel_leak(&art_a, SENTINEL_A, "secret_a")?;
    assert_no_sentinel_leak(&art_b, SENTINEL_B, "secret_b")?;
    assert_public_equivalence("secret_value_mutation", &art_a, &art_b)?;
    record_event("ni_secret_mutation_verified");

    if matches!(
        sc.family,
        PipelineFamily::JoinAggSuppressWindow
            | PipelineFamily::PartitionWindow
            | PipelineFamily::SetOpsAndDecimal
    ) {
        check_order_permutation_ni(sc, &rendered.dana_src, &policy, &lock, &facts_a, &art_a)?;
    }

    if sc.family == PipelineFamily::JoinAggSuppressWindow && sc.suppress == SuppressKind::DropGroups
    {
        check_suppressed_group_ni(sc, &rendered.dana_src, &policy, &lock, &facts_a, &art_a)?;
    }

    Ok(())
}

fn with_secret_sentinel(facts: &[FactRow], sentinel: &str) -> Vec<FactRow> {
    let mut out = facts.to_vec();
    for (idx, row) in out.iter_mut().enumerate() {
        row.secret_tok = format!("{sentinel}_{idx}");
    }
    out
}

fn check_order_permutation_ni(
    sc: &Scenario,
    dana_src: &str,
    policy: &dana_core::host::policy::Policy,
    lock: &dana_core::host::lock::SchemaLock,
    facts_a: &[FactRow],
    art_a: &RunArtifacts,
) -> Result<(), String> {
    let mut permuted = facts_a.to_vec();
    let mut rng = SeedRng::new(sc.seed ^ 0x5151_1234_9abc_def0);
    rng.shuffle(&mut permuted);
    if permuted == facts_a {
        return Ok(());
    }
    let art_p = execute_variant(sc, dana_src, policy, lock, &permuted, "ni_perm", None)?;
    assert_no_sentinel_leak(&art_p, SENTINEL_A, "perm")?;
    assert_public_equivalence("row_order_permutation", art_a, &art_p)?;
    record_event("ni_order_permutation_verified");

    if sc.secret_order {
        check_secret_order_preview_caps(sc, dana_src, policy, lock, facts_a, &permuted)?;
        check_canonical_preview_oom_ni(sc.seed)?;
    }
    Ok(())
}

fn check_secret_order_preview_caps(
    sc: &Scenario,
    dana_src: &str,
    policy: &dana_core::host::policy::Policy,
    lock: &dana_core::host::lock::SchemaLock,
    facts_a: &[FactRow],
    permuted: &[FactRow],
) -> Result<(), String> {
    for cap in [2048usize, 8192usize, 32768usize] {
        let cap_a =
            execute_preview_only(sc, dana_src, policy, lock, facts_a, "ni_cap_a", Some(cap))?;
        let cap_p =
            execute_preview_only(sc, dana_src, policy, lock, permuted, "ni_cap_p", Some(cap))?;
        if cap_a.0 != cap_p.0 {
            return Err(format!(
                "secret-order strict preview diverged at cap={cap}: orig={:?} perm={:?}",
                cap_a.0, cap_p.0
            ));
        }
        if let (Ok(sa), Ok(sp)) = (&cap_a.1, &cap_p.1)
            && sa != sp
        {
            return Err(format!(
                "secret-order human preview diverged at cap={cap}: orig={sa:?} perm={sp:?}"
            ));
        }
        if let Err(e) = &cap_a.1
            && e.contains(SENTINEL_A)
        {
            return Err(format!("sentinel leaked in human cap err: {e}"));
        }
        if let Err(e) = &cap_p.1
            && e.contains(SENTINEL_A)
        {
            return Err(format!("sentinel leaked in perm human cap err: {e}"));
        }
    }
    Ok(())
}

fn check_suppressed_group_ni(
    sc: &Scenario,
    dana_src: &str,
    policy: &dana_core::host::policy::Policy,
    lock: &dana_core::host::lock::SchemaLock,
    facts_a: &[FactRow],
    art_a: &RunArtifacts,
) -> Result<(), String> {
    let min_amt = sc.filter_min_amount.unwrap_or(i64::MIN);
    let mut by_dept: BTreeMap<i64, BTreeSet<i64>> = BTreeMap::new();
    for f in facts_a {
        if f.amount >= min_amt {
            by_dept.entry(f.dept_id).or_default().insert(f.person_id);
        }
    }
    let dim_ids: BTreeSet<i64> = sc.dims.iter().map(|d| d.dept_id).collect();
    let small_depts: BTreeSet<i64> = by_dept
        .iter()
        .filter(|(dept_id, people)| {
            dim_ids.contains(dept_id) && (people.len() as u64) < sc.min_group_size
        })
        .map(|(dept_id, _)| *dept_id)
        .collect();
    if small_depts.is_empty() {
        return Ok(());
    }
    let mut perturbed = facts_a.to_vec();
    for row in &mut perturbed {
        if small_depts.contains(&row.dept_id) && row.amount >= min_amt {
            row.amount = row.amount.saturating_add(777);
            row.note = "PERTURBED_SUPPRESSED_GROUP".to_owned();
        }
    }
    let art_sup = execute_variant(sc, dana_src, policy, lock, &perturbed, "ni_sup", None)?;
    assert_public_equivalence("suppressed_group_perturbation", art_a, &art_sup)?;
    record_event("ni_suppressed_group_verified");
    Ok(())
}

fn execute_variant(
    sc: &Scenario,
    dana_src: &str,
    policy: &dana_core::host::policy::Policy,
    lock: &dana_core::host::lock::SchemaLock,
    facts: &[FactRow],
    tag: &str,
    max_memory_bytes: Option<usize>,
) -> Result<RunArtifacts, String> {
    let sandbox = TempSandbox::new(tag, sc.seed)?;
    let root = sandbox.mkdir_private("root")?;
    let ledger = sandbox.join("dana.ledger");
    let secret_path = sandbox.write_private_file("hmac.key", VOPR_HMAC_SECRET)?;

    fs::write(root.join("dims.csv"), render_dims_csv(&sc.dims))
        .map_err(|e| format!("write dims.csv failed: {e}"))?;
    fs::write(root.join("facts.csv"), render_facts_csv(facts))
        .map_err(|e| format!("write facts.csv failed: {e}"))?;

    let dana_path = sandbox.join("job.dana");
    fs::write(&dana_path, dana_src).map_err(|e| format!("write job.dana failed: {e}"))?;

    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);

    let dry_cfg = RunConfig {
        file: dana_path.clone(),
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: secret_files.clone(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes,
        durability: DurabilityConfig::default(),
    };
    let strict_preview = dry_run_with_preview(&dry_cfg, PreviewMode::Strict);
    let human_preview = dry_run_with_preview(&dry_cfg, PreviewMode::AllowPreview);

    let run_cfg = RunConfig {
        allow_export: true,
        durability: DurabilityConfig {
            ledger: Some(ledger.clone()),
            ..DurabilityConfig::default()
        },
        ..dry_cfg
    };
    let run_res = run_with_config_opts(&run_cfg, false);
    let report_bytes = fs::read(root.join("out/report.csv")).ok();
    let quarantine_bytes = fs::read(root.join("out/quarantine.jsonl")).ok();
    let ledger_bytes = fs::read(&ledger).ok();

    Ok(RunArtifacts {
        run_res,
        report_bytes,
        quarantine_bytes,
        strict_preview,
        human_preview,
        ledger_bytes,
    })
}

fn execute_preview_only(
    sc: &Scenario,
    dana_src: &str,
    policy: &dana_core::host::policy::Policy,
    lock: &dana_core::host::lock::SchemaLock,
    facts: &[FactRow],
    tag: &str,
    max_memory_bytes: Option<usize>,
) -> Result<PreviewPair, String> {
    let sandbox = TempSandbox::new(tag, sc.seed)?;
    let root = sandbox.mkdir_private("root")?;
    let secret_path = sandbox.write_private_file("hmac.key", VOPR_HMAC_SECRET)?;

    fs::write(root.join("dims.csv"), render_dims_csv(&sc.dims))
        .map_err(|e| format!("write dims.csv failed: {e}"))?;
    fs::write(root.join("facts.csv"), render_facts_csv(facts))
        .map_err(|e| format!("write facts.csv failed: {e}"))?;

    let dana_path = sandbox.join("job.dana");
    fs::write(&dana_path, dana_src).map_err(|e| format!("write job.dana failed: {e}"))?;

    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);

    let dry_cfg = RunConfig {
        file: dana_path,
        policy: policy.clone(),
        lock: Some(lock.clone()),
        root: Some(root),
        db_bindings: BTreeMap::new(),
        secret_files,
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes,
        durability: DurabilityConfig::default(),
    };
    let strict_preview = dry_run_with_preview(&dry_cfg, PreviewMode::Strict);
    let human_preview = dry_run_with_preview(&dry_cfg, PreviewMode::AllowPreview);
    Ok((strict_preview, human_preview))
}

fn assert_public_equivalence(
    label: &str,
    a: &RunArtifacts,
    b: &RunArtifacts,
) -> Result<(), String> {
    if a.run_res != b.run_res {
        return Err(format!(
            "NI violation ({label}): run outcome differed:\nA: {:?}\nB: {:?}",
            a.run_res, b.run_res
        ));
    }
    if a.report_bytes != b.report_bytes {
        return Err(format!(
            "NI violation ({label}): report.csv differed:\nA: {}\nB: {}",
            fmt_opt_bytes(&a.report_bytes),
            fmt_opt_bytes(&b.report_bytes)
        ));
    }
    if a.quarantine_bytes != b.quarantine_bytes {
        return Err(format!(
            "NI violation ({label}): quarantine.jsonl differed:\nA: {}\nB: {}",
            fmt_opt_bytes(&a.quarantine_bytes),
            fmt_opt_bytes(&b.quarantine_bytes)
        ));
    }
    if a.strict_preview != b.strict_preview {
        return Err(format!(
            "NI violation ({label}): strict preview differed:\nA: {:?}\nB: {:?}",
            a.strict_preview, b.strict_preview
        ));
    }
    if a.human_preview != b.human_preview {
        return Err(format!(
            "NI violation ({label}): human preview differed:\nA: {:?}\nB: {:?}",
            a.human_preview, b.human_preview
        ));
    }
    Ok(())
}

fn assert_no_sentinel_leak(art: &RunArtifacts, sentinel: &str, tag: &str) -> Result<(), String> {
    let needle = sentinel.as_bytes();
    if let Ok(s) | Err(s) = &art.run_res
        && s.contains(sentinel)
    {
        return Err(format!("secret sentinel leaked in run output ({tag}): {s}"));
    }
    if let Ok(s) | Err(s) = &art.strict_preview
        && s.contains(sentinel)
    {
        return Err(format!(
            "secret sentinel leaked in strict preview ({tag}): {s}"
        ));
    }
    if let Ok(s) | Err(s) = &art.human_preview
        && s.contains(sentinel)
    {
        return Err(format!(
            "secret sentinel leaked in human preview ({tag}): {s}"
        ));
    }
    for (name, bytes) in [
        ("report.csv", &art.report_bytes),
        ("quarantine.jsonl", &art.quarantine_bytes),
        ("dana.ledger", &art.ledger_bytes),
    ] {
        if let Some(buf) = bytes
            && buf.windows(needle.len()).any(|w| w == needle)
        {
            return Err(format!("secret sentinel leaked in {name} ({tag})"));
        }
    }
    Ok(())
}

fn check_canonical_preview_oom_ni(seed: u64) -> Result<(), String> {
    let (rows, permuted) = generate_canonical_rows(seed);
    let sandbox = TempSandbox::new("ni_canon", seed)?;
    let root = sandbox.mkdir_private("root")?;
    fs::write(root.join("a.csv"), format_single_col_csv(&rows))
        .map_err(|e| format!("write canon a.csv failed: {e}"))?;
    fs::write(root.join("b.csv"), format_single_col_csv(&permuted))
        .map_err(|e| format!("write canon b.csv failed: {e}"))?;

    for (order_floor, mode) in [
        ("untrusted", PreviewMode::Strict),
        ("secret", PreviewMode::AllowPreview),
    ] {
        check_canonical_mode_caps(&sandbox, &root, order_floor, mode)?;
    }
    Ok(())
}

fn generate_canonical_rows(seed: u64) -> (Vec<String>, Vec<String>) {
    let mut rng = SeedRng::new(seed ^ 0xca00_1ca1_9988_7766);
    let n = 60 + rng.gen_range(40);
    let mut rows: Vec<String> = Vec::with_capacity(n);
    for i in 0..n {
        let len = if rng.gen_bool(1, 2) {
            2 + rng.gen_range(8)
        } else {
            80 + rng.gen_range(160)
        };
        let ch = (b'a' + (rng.gen_range(26) as u8)) as char;
        let mut s = format!("{ch}{i:03}_");
        while s.len() < len {
            s.push(ch);
        }
        rows.push(s);
    }
    let mut permuted = rows.clone();
    rng.shuffle(&mut permuted);
    (rows, permuted)
}

fn format_single_col_csv(rows: &[String]) -> String {
    let mut csv = String::from("k\n");
    for r in rows {
        csv.push_str(r);
        csv.push('\n');
    }
    csv
}

fn check_canonical_mode_caps(
    sandbox: &TempSandbox,
    root: &std::path::Path,
    order_floor: &str,
    mode: PreviewMode,
) -> Result<(), String> {
    let dana_a = sandbox.join(&format!("a_{order_floor}.dana"));
    let dana_b = sandbox.join(&format!("b_{order_floor}.dana"));
    fs::write(
        &dana_a,
        "schema Row {\n  k: Text\n}\nsource s = file(\"a.csv\") as Row\nsink out = stdout from s.ok\n",
    )
    .map_err(|e| format!("write canon dana_a failed: {e}"))?;
    fs::write(
        &dana_b,
        "schema Row {\n  k: Text\n}\nsource s = file(\"b.csv\") as Row\nsink out = stdout from s.ok\n",
    )
    .map_err(|e| format!("write canon dana_b failed: {e}"))?;
    let pol =
        parse_policy(b"allow read file \"a.csv\" [secret]\nallow read file \"b.csv\" [secret]\n")
            .map_err(|e| format!("canon policy parse failed: {e}"))?;
    let lock = parse_lock(
        format!(
            "file \"a.csv\" {{\n  row []\n  order [{order_floor}]\n  k: text [trusted]\n}}\n\
             file \"b.csv\" {{\n  row []\n  order [{order_floor}]\n  k: text [trusted]\n}}\n"
        )
        .as_bytes(),
    )
    .map_err(|e| format!("canon lock parse failed: {e}"))?;

    for cap in [24 * 1024usize, 36 * 1024usize, 64 * 1024usize] {
        let cfg_a = RunConfig {
            file: dana_a.clone(),
            policy: pol.clone(),
            lock: Some(lock.clone()),
            root: Some(root.to_path_buf()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: Some(cap),
            durability: DurabilityConfig::default(),
        };
        let cfg_b = RunConfig {
            file: dana_b.clone(),
            ..cfg_a.clone()
        };
        let ra = dry_run_with_preview(&cfg_a, mode);
        let rb = dry_run_with_preview(&cfg_b, mode);
        if ra.is_ok() != rb.is_ok() {
            return Err(format!(
                "canonical preview OOM side-channel ({order_floor}/{mode:?} cap={cap}): orig={ra:?} perm={rb:?}"
            ));
        }
        if let (Ok(sa), Ok(sb)) = (&ra, &rb)
            && sa != sb
        {
            return Err(format!(
                "canonical preview output diverged ({order_floor}/{mode:?} cap={cap})"
            ));
        }
        if ra.is_err() {
            record_event("ni_oom_channel_checked");
        }
    }
    Ok(())
}

fn fmt_opt_bytes(b: &Option<Vec<u8>>) -> String {
    match b {
        Some(v) => String::from_utf8_lossy(v).into_owned(),
        None => "<missing>".to_owned(),
    }
}
