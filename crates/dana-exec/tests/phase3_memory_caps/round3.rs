#![forbid(unsafe_code)]

use super::{TempDir, TestResult, plain_field, plain_table};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, Kind, Payload, ScalarTy};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::dry_run_with_config;
use dana_exec::runtime::{DurabilityConfig, RunConfig};
use dana_exec::vm::batch::BatchBuilder;
use dana_exec::vm::budget::{BatchLimits, GuardedBatches, VmMemoryBudget, batches_bytes};
use dana_exec::vm::rel::RightJoinIndex;
use std::collections::BTreeMap;
use std::fs;
use std::rc::Rc;

#[test]
fn round3_batch_header_overhead_distinct_budget_absorb_and_bounded_preview() -> TestResult {
    let budget_a = VmMemoryBudget::new(4096);
    let budget_b = VmMemoryBudget::new(1024);
    let mut res_a = budget_a.reservation();
    res_a.reserve(2048).map_err(|e| e.into_message())?;
    let mut res_b = budget_b.reservation();
    let err = res_b
        .absorb(res_a)
        .err()
        .ok_or("expected absorb across smaller distinct budget to fail")?
        .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget_a.used_bytes(), 0);
    assert_eq!(budget_b.used_bytes(), 0);

    let mut res_a2 = budget_a.reservation();
    res_a2.reserve(512).map_err(|e| e.into_message())?;
    res_b.absorb(res_a2).map_err(|e| e.into_message())?;
    assert_eq!(budget_a.used_bytes(), 0);
    assert_eq!(budget_b.used_bytes(), 512);
    drop(res_b);
    assert_eq!(budget_b.used_bytes(), 0);

    let int_ty = ScalarTy::required(Base::Int);
    let tbl_ty = plain_table(vec![plain_field("k", Base::Int)]);
    let mut b = BatchBuilder::new(vec![int_ty], 4096);
    for i in 0..4000_i64 {
        b.push_payloads(&[Payload::Int(i)]);
    }
    let batch = b.flush().ok_or("expected batch")?;

    let idx_budget = VmMemoryBudget::new(2 * 1024 * 1024);
    let idx = RightJoinIndex::build(
        Kind::Semi,
        Rc::new(GuardedBatches::unguarded(vec![batch.clone()])),
        &tbl_ty,
        &tbl_ty,
        &tbl_ty,
        &["k".to_owned()],
        BatchLimits::new(1, &idx_budget),
    )
    .map_err(|e| e.into_message())?;

    let tiny_probe = VmMemoryBudget::new(64 * 1024);
    let hdr_err = idx
        .probe(std::slice::from_ref(&batch), &tiny_probe)
        .err()
        .ok_or("expected batch_size=1 semi-join header overhead to trip 64 KiB cap")?
        .into_message();
    assert!(hdr_err.contains("memory limit exceeded"), "{hdr_err}");
    assert_eq!(tiny_probe.used_bytes(), 0);

    let roomy_probe = VmMemoryBudget::new(4 * 1024 * 1024);
    let guarded = idx
        .probe(&[batch], &roomy_probe)
        .map_err(|e| e.into_message())?;
    let expected = batches_bytes(&guarded);
    assert!(
        roomy_probe.used_bytes() >= expected,
        "retained join batches must reserve at least batches_bytes ({} < {expected})",
        roomy_probe.used_bytes()
    );
    drop(guarded);
    assert_eq!(roomy_probe.used_bytes(), 0);
    drop(idx);
    assert_eq!(idx_budget.used_bytes(), 0);

    let dir = TempDir::new("preview_top50")?;
    let mut csv = String::from("k\n");
    for i in (0..200).rev() {
        csv.push_str(&format!("row_{i:04}\n"));
    }
    fs::write(dir.join("in.csv"), csv)?;
    let job = dir.join("job.dana");
    fs::write(
        &job,
        r#"schema Row {
  k: Text
}
source s = file("in.csv") as Row
sink out = stdout from s.ok
"#,
    )?;
    let pol = parse_policy(b"allow read file \"in.csv\" []\n")?;
    let lock =
        parse_lock(b"file \"in.csv\" {\n  row []\n  order [untrusted]\n  k: text [trusted]\n}\n")?;
    let cfg = RunConfig {
        file: job,
        policy: pol,
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: Some(512 * 1024),
        durability: DurabilityConfig::default(),
    };
    let preview = dry_run_with_config(&cfg)?;
    assert!(preview.contains("rows: 200"), "{preview}");
    assert!(preview.contains("\"row_0000\""), "{preview}");
    assert!(preview.contains("\"row_0049\""), "{preview}");
    assert!(!preview.contains("\"row_0050\""), "{preview}");
    assert!(preview.contains("... (150 more rows omitted)"), "{preview}");
    Ok(())
}
