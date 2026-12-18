#![forbid(unsafe_code)]

use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Agg, Base, ColGrain, Field, Gen, Grain, Kind, Label, Order, Payload, Risk, ScalarTy, TableTy,
    Term, Trust, Win,
};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::dry_run_with_config;
use dana_exec::runtime::{
    DurabilityConfig, RunConfig, parse_dry_run_args, parse_run_args, run_with_config_opts,
};
use dana_exec::vm::agg::HashAggregateState;
use dana_exec::vm::batch::BatchBuilder;
use dana_exec::vm::budget::{BatchLimits, GuardedBatches, VmMemoryBudget};
use dana_exec::vm::rel::{RightJoinIndex, eval_shuffle_live, eval_sort, eval_wider, eval_window};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

type TestResult = Result<(), Box<dyn std::error::Error>>;

static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("dana_p3c_{tag}_{}_{}", std::process::id(), id));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }

    fn join(&self, rel: &str) -> PathBuf {
        self.path.join(rel)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn plain_field(name: &str, base: Base) -> Field {
    Field {
        name: name.to_owned(),
        ty: ScalarTy::required(base),
        label: Label {
            tags: Vec::new(),
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: Vec::new(),
        },
        generation: Gen::Raw,
    }
}

fn plain_table(fields: Vec<Field>) -> TableTy {
    let label = Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    };
    TableTy {
        fields,
        membership: label.clone(),
        order: label.clone(),
        grain: Grain {
            keys: Vec::new(),
            singleton: false,
        },
        outcome: label,
    }
}

#[test]
fn cli_and_env_max_memory_mb_parsing_and_mcp_rejection() -> TestResult {
    let dir = TempDir::new("cli")?;
    let job = dir.join("job.dana");
    fs::write(
        &job,
        "schema R { x: Int }\nsource s = file(\"in.csv\") as R\nsink o = stdout from s\n",
    )?;
    let job_str = job.to_string_lossy().into_owned();

    let run_cfg = parse_run_args(&[
        "--max-memory-mb".to_owned(),
        "64".to_owned(),
        job_str.clone(),
    ])
    .map_err(|e| format!("parse_run_args failed: {e}"))?;
    assert_eq!(run_cfg.max_memory_bytes, Some(64 * 1024 * 1024));

    let dry_cfg = parse_dry_run_args(&[
        "--max-memory-mb".to_owned(),
        "128".to_owned(),
        job_str.clone(),
    ])
    .map_err(|e| format!("parse_dry_run_args failed: {e}"))?;
    assert_eq!(dry_cfg.run.max_memory_bytes, Some(128 * 1024 * 1024));

    for bad in ["0", "-1", "abc", "999999999999999999999"] {
        let err = parse_run_args(&[
            "--max-memory-mb".to_owned(),
            bad.to_owned(),
            job_str.clone(),
        ])
        .err()
        .ok_or_else(|| format!("expected --max-memory-mb {bad} to fail"))?;
        assert!(err.contains("--max-memory-mb"), "{err}");
    }

    let dup_err = parse_run_args(&[
        "--max-memory-mb".to_owned(),
        "16".to_owned(),
        "--max-memory-mb".to_owned(),
        "16".to_owned(),
        job_str.clone(),
    ])
    .err()
    .ok_or("expected duplicate --max-memory-mb to fail")?;
    assert!(dup_err.contains("duplicate"), "{dup_err}");

    let bin = env!("CARGO_BIN_EXE_dana");
    let conflict = Command::new(bin)
        .args(["run", "--max-memory-mb", "32", &job_str])
        .env("DANA_MAX_MEMORY_MB", "64")
        .output()?;
    assert!(!conflict.status.success());
    let stderr = String::from_utf8_lossy(&conflict.stderr);
    assert!(stderr.contains("conflicting --max-memory-mb"), "{stderr}");

    let bad_env = Command::new(bin)
        .args(["run", &job_str])
        .env("DANA_MAX_MEMORY_MB", "0")
        .output()?;
    assert!(!bad_env.status.success());
    let stderr = String::from_utf8_lossy(&bad_env.stderr);
    assert!(stderr.contains("DANA_MAX_MEMORY_MB"), "{stderr}");

    let mcp_flag = Command::new(bin)
        .args([
            "mcp",
            "--workspace",
            &dir.path.to_string_lossy(),
            "--max-memory-mb",
            "64",
        ])
        .output()?;
    assert!(!mcp_flag.status.success());
    let stderr = String::from_utf8_lossy(&mcp_flag.stderr);
    assert!(stderr.contains("--max-memory-mb is forbidden"), "{stderr}");

    let mcp_env = Command::new(bin)
        .args(["mcp", "--workspace", &dir.path.to_string_lossy()])
        .env("DANA_MAX_MEMORY_MB", "64")
        .output()?;
    assert!(!mcp_env.status.success());
    let stderr = String::from_utf8_lossy(&mcp_env.stderr);
    assert!(
        stderr.contains("DANA_MAX_MEMORY_MB environment variable is forbidden"),
        "{stderr}"
    );
    Ok(())
}

#[test]
fn vm_operators_enforce_memory_budget_and_release_on_drop() -> TestResult {
    let int_ty = ScalarTy::required(Base::Int);
    let txt_ty = ScalarTy::required(Base::Text);
    let in_ty = plain_table(vec![
        plain_field("k", Base::Text),
        plain_field("v", Base::Int),
    ]);
    let mut builder = BatchBuilder::new(vec![txt_ty, int_ty], 1024);
    for i in 0..400_i64 {
        builder.push_payloads(&[
            Payload::Text(format!("group_{i:04}_padding_payload")),
            Payload::Int(i),
        ]);
    }
    let batch = builder.flush().ok_or("expected non-empty batch")?;

    let budget = VmMemoryBudget::new(2048);
    let out_agg_ty = plain_table(vec![
        plain_field("k", Base::Text),
        plain_field("n", Base::Int),
        plain_field("d", Base::Int),
        plain_field("m", Base::Decimal),
    ]);
    let v_expr = dana_core::frontend::types::make_expr(int_ty, Term::Field("v".into()));
    let aggs = vec![
        ("n".to_owned(), Agg::Count),
        ("d".to_owned(), Agg::CountDistinct(v_expr.clone())),
        ("m".to_owned(), Agg::Median(v_expr.clone())),
    ];
    {
        let mut st = HashAggregateState::new_with_budget(
            &in_ty,
            &out_agg_ty,
            &["k".to_owned()],
            &aggs,
            Vec::new(),
            128,
            &budget,
        )
        .map_err(|e| e.into_message())?;
        let err = st
            .push_batch(&batch)
            .err()
            .ok_or("expected HashAggregateState to exceed 2048-byte cap")?
            .into_message();
        assert!(err.contains("memory limit exceeded"), "{err}");
    }
    assert_eq!(budget.used_bytes(), 0);

    let err = eval_sort(
        std::slice::from_ref(&batch),
        &in_ty,
        &[Order::Asc("k".into())],
        128,
        &budget,
    )
    .err()
    .ok_or("expected eval_sort to exceed 2048-byte cap")?
    .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget.used_bytes(), 0);

    let err = eval_shuffle_live(std::slice::from_ref(&batch), &in_ty, 128, &budget)
        .err()
        .ok_or("expected eval_shuffle_live to exceed 2048-byte cap")?;
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget.used_bytes(), 0);

    let win_out_ty = plain_table(vec![
        plain_field("k", Base::Text),
        plain_field("v", Base::Int),
        plain_field("r", Base::Int),
    ]);
    let err = eval_window(
        std::slice::from_ref(&batch),
        &in_ty,
        &win_out_ty,
        &[],
        &[Order::Asc("v".into())],
        &[("r".to_owned(), Win::Rank)],
        BatchLimits::new(128, &budget),
    )
    .err()
    .ok_or("expected eval_window to exceed 2048-byte cap")?
    .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget.used_bytes(), 0);

    let join_out_ty = plain_table(vec![
        plain_field("k", Base::Text),
        plain_field("v", Base::Int),
        plain_field("v2", Base::Int),
    ]);
    let right_ty = plain_table(vec![
        plain_field("k", Base::Text),
        plain_field("v2", Base::Int),
    ]);
    let err = RightJoinIndex::build(
        Kind::One,
        Rc::new(GuardedBatches::unguarded(vec![batch.clone()])),
        &in_ty,
        &right_ty,
        &join_out_ty,
        &["k".to_owned()],
        BatchLimits::new(128, &budget),
    )
    .err()
    .ok_or("expected RightJoinIndex::build to exceed 2048-byte cap")?
    .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget.used_bytes(), 0);

    let wider_in_ty = plain_table(vec![
        plain_field("id", Base::Text),
        plain_field("metric", Base::Text),
        plain_field("val", Base::Int),
    ]);
    let wider_out_ty = plain_table(vec![
        plain_field("id", Base::Text),
        Field {
            ty: ScalarTy::optional(Base::Int),
            ..plain_field("a", Base::Int)
        },
    ]);
    let mut wb = BatchBuilder::new(vec![txt_ty, txt_ty, int_ty], 512);
    for i in 0..200_i64 {
        wb.push_payloads(&[
            Payload::Text(format!("row_key_{i:04}_wide_padding")),
            Payload::Text("a".to_owned()),
            Payload::Int(i),
        ]);
    }
    let wbatch = wb.flush().ok_or("expected wider batch")?;
    let err = eval_wider(
        &[wbatch],
        &wider_in_ty,
        &wider_out_ty,
        "metric",
        "val",
        &["a".to_owned()],
        BatchLimits::new(128, &budget),
    )
    .err()
    .ok_or("expected eval_wider to exceed 2048-byte cap")?
    .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    assert_eq!(budget.used_bytes(), 0);
    Ok(())
}

#[test]
fn group_people_interning_bounds_memory_across_many_groups() -> TestResult {
    let txt_ty = ScalarTy::required(Base::Text);
    let in_ty = plain_table(vec![
        plain_field("grp", Base::Text),
        plain_field("pid", Base::Text),
    ]);
    let out_ty = plain_table(vec![
        plain_field("grp", Base::Text),
        plain_field("n", Base::Int),
    ]);
    let people: Vec<String> = (0..200)
        .map(|p| format!("person_identifier_{p:04}_{}", "x".repeat(48)))
        .collect();
    let mut builder = BatchBuilder::new(vec![txt_ty, txt_ty], 16_384);
    for g in 0..50 {
        let gname = format!("g{g:02}");
        for pid in &people {
            builder.push_payloads(&[Payload::Text(gname.clone()), Payload::Text(pid.clone())]);
        }
    }
    let batch = builder.flush().ok_or("expected batch")?;

    let budget = VmMemoryBudget::new(256 * 1024);
    let mut st = HashAggregateState::new_with_budget(
        &in_ty,
        &out_ty,
        &["grp".to_owned()],
        &[("n".to_owned(), Agg::Count)],
        vec![1],
        1024,
        &budget,
    )
    .map_err(|e| e.into_message())?;
    st.push_batch(&batch).map_err(|e| e.into_message())?;
    let peak = budget.used_bytes();
    assert!(
        peak < 256 * 1024,
        "interned group_people should stay well under 256 KiB (peak={peak})"
    );
    let res = st.finish().map_err(|c| format!("{c:?}"))?;
    assert_eq!(res.person_counts.len(), 1);
    assert_eq!(res.person_counts[0].0, 1);
    assert_eq!(res.person_counts[0].1.len(), 2);
    for slot in &res.person_counts[0].1 {
        assert_eq!(slot.len(), 50);
        for &cnt in slot {
            assert_eq!(cnt, 200);
        }
    }
    drop(res);
    assert_eq!(budget.used_bytes(), 0);

    let tiny = VmMemoryBudget::new(4096);
    let mut st_tiny = HashAggregateState::new_with_budget(
        &in_ty,
        &out_ty,
        &["grp".to_owned()],
        &[("n".to_owned(), Agg::Count)],
        vec![1],
        1024,
        &tiny,
    )
    .map_err(|e| e.into_message())?;
    let err = st_tiny
        .push_batch(&batch)
        .err()
        .ok_or("expected tiny budget to reject interned group_people")?
        .into_message();
    assert!(err.contains("memory limit exceeded"), "{err}");
    drop(st_tiny);
    assert_eq!(tiny.used_bytes(), 0);
    Ok(())
}

#[test]
fn end_to_end_run_and_dry_run_enforce_memory_caps_fail_closed() -> TestResult {
    let dir = TempDir::new("e2e")?;
    let mut csv = String::from("k,v\n");
    for i in 0..1200 {
        csv.push_str(&format!("key_{i:04}_padding_bytes,{i}\n"));
    }
    fs::write(dir.join("in.csv"), csv)?;
    let job = dir.join("job.dana");
    fs::write(
        &job,
        r#"schema Row {
  k: Text
  v: Int
  key(.k)
}
source s = file("in.csv") as Row
pipeline p = s.ok |> dedupe_by(.k) |> sort(asc(.k))
sink out = file("out.csv", sanitize_formulas: true) from p
"#,
    )?;
    let policy = parse_policy(b"allow read file \"in.csv\" []\nallow write file \"out.csv\" []\n")?;
    let lock = parse_lock(
        b"file \"in.csv\" {\n  row []\n  order []\n  k: text []\n  v: bigint []\n  key(.k)\n}\n",
    )?;
    let tight = RunConfig {
        file: job.clone(),
        policy: policy.clone(),
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: Some(4 * 1024),
        durability: DurabilityConfig::default(),
    };
    let run_err = run_with_config_opts(&tight, false)
        .err()
        .ok_or("expected tight cap to reject run")?;
    assert!(run_err.contains("memory limit exceeded"), "{run_err}");
    assert!(
        !dir.join("out.csv").exists(),
        "failed run must not commit output file"
    );

    let dry_err = dry_run_with_config(&tight)
        .err()
        .ok_or("expected tight cap to reject dry-run")?;
    assert!(dry_err.contains("memory limit exceeded"), "{dry_err}");

    let roomy = RunConfig {
        max_memory_bytes: Some(16 * 1024 * 1024),
        ..tight
    };
    let ok = run_with_config_opts(&roomy, false)?;
    assert_eq!(ok, "");
    let written = fs::read_to_string(dir.join("out.csv"))?;
    assert_eq!(written.lines().count(), 1201);
    Ok(())
}
