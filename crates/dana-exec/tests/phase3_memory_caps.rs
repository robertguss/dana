#![forbid(unsafe_code)]

#[path = "phase3_memory_caps/round3.rs"]
mod round3;

use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Agg, Base, ColGrain, Expr, Field, Gen, Grain, Kind, Label, Order, Payload, Risk, ScalarTy,
    TableTy, Term, Trust, Win,
};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::dry_run_with_config;
use dana_exec::runtime::{
    DurabilityConfig, RunConfig, parse_dry_run_args, parse_run_args, run_with_config_opts,
};
use dana_exec::vm::agg::HashAggregateState;
use dana_exec::vm::batch::BatchBuilder;
use dana_exec::vm::budget::{BatchLimits, GuardedBatches, VmMemoryBudget};
use dana_exec::vm::rel::{RightJoinIndex, eval_shuffle_live, eval_sort, eval_wider, eval_window};
use parquet::file::reader::{FileReader, SerializedFileReader};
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
        let path = fs::canonicalize(&path)?;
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

    let bin = env!("CARGO_BIN_EXE_dana");
    let empty_env = Command::new(bin)
        .env("DANA_MAX_MEMORY_MB", "")
        .args(["run", &job.to_string_lossy()])
        .output()?;
    assert!(!empty_env.status.success());
    let empty_stderr = String::from_utf8_lossy(&empty_env.stderr);
    assert!(
        empty_stderr.contains("DANA_MAX_MEMORY_MB"),
        "empty DANA_MAX_MEMORY_MB must fail closed: {empty_stderr}"
    );
    Ok(())
}

#[test]
fn round1_probe_extrema_parquet_and_dry_run_upsert_memory_caps() -> TestResult {
    let txt_ty = ScalarTy::required(Base::Text);
    let int_ty = ScalarTy::required(Base::Int);

    let left_ty = plain_table(vec![
        plain_field("k", Base::Int),
        plain_field("v", Base::Int),
    ]);
    let right_ty = plain_table(vec![
        plain_field("k", Base::Int),
        plain_field("v2", Base::Int),
    ]);
    let join_out_ty = plain_table(vec![
        plain_field("k", Base::Int),
        plain_field("v", Base::Int),
        plain_field("v2", Base::Int),
    ]);
    let mut jb = BatchBuilder::new(vec![int_ty, int_ty], 1024);
    for i in 0..300_i64 {
        jb.push_payloads(&[Payload::Int(1), Payload::Int(i)]);
    }
    let jbatch = jb.flush().ok_or("expected join batch")?;
    let join_budget = VmMemoryBudget::new(128 * 1024);
    let idx = RightJoinIndex::build(
        Kind::Many,
        Rc::new(GuardedBatches::unguarded(vec![jbatch.clone()])),
        &left_ty,
        &right_ty,
        &join_out_ty,
        &["k".to_owned()],
        BatchLimits::new(128, &join_budget),
    )
    .map_err(|e| e.into_message())?;
    let probe_err = idx
        .probe(&[jbatch], &join_budget)
        .err()
        .ok_or("expected self-join probe blowup to fail closed under 128 KiB cap")?
        .into_message();
    assert!(probe_err.contains("memory limit exceeded"), "{probe_err}");
    drop(idx);
    assert_eq!(join_budget.used_bytes(), 0);

    let ext_in = plain_table(vec![
        plain_field("g", Base::Int),
        plain_field("s", Base::Text),
    ]);
    let ext_out = plain_table(vec![
        plain_field("g", Base::Int),
        Field {
            ty: ScalarTy::optional(Base::Text),
            ..plain_field("lo", Base::Text)
        },
        Field {
            ty: ScalarTy::optional(Base::Text),
            ..plain_field("hi", Base::Text)
        },
    ]);
    let mut eb = BatchBuilder::new(vec![int_ty, txt_ty], 128);
    let big = "z".repeat(4096);
    for g in 0..40_i64 {
        eb.push_payloads(&[Payload::Int(g), Payload::Text(big.clone())]);
    }
    let ebatch = eb.flush().ok_or("expected extrema batch")?;
    let ext_budget = VmMemoryBudget::new(64 * 1024);
    let s_expr = Expr {
        ty: txt_ty,
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        failure: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term: Term::Field("s".into()),
    };
    let mut agg_st = HashAggregateState::new_with_budget(
        &ext_in,
        &ext_out,
        &["g".to_owned()],
        &[
            ("lo".to_owned(), Agg::Min(s_expr.clone())),
            ("hi".to_owned(), Agg::Max(s_expr)),
        ],
        vec![],
        128,
        &ext_budget,
    )
    .map_err(|e| e.into_message())?;
    let ext_err = agg_st
        .push_batch(&ebatch)
        .err()
        .ok_or("expected min/max text payloads to trip 64 KiB cap")?
        .into_message();
    assert!(ext_err.contains("memory limit exceeded"), "{ext_err}");
    drop(agg_st);
    assert_eq!(ext_budget.used_bytes(), 0);

    let dir = TempDir::new("pq_cap")?;
    let mut csv = String::from("a,b,c,d\n");
    for i in 0..65_536_i64 {
        csv.push_str(&format!("{i},{},{},{}\n", i + 1, i + 2, i + 3));
    }
    fs::write(dir.join("big.csv"), csv)?;
    let pq_job = dir.join("pq.dana");
    fs::write(
        &pq_job,
        r#"schema Quad {
  a: Int
  b: Int
  c: Int
  d: Int
}
source s = file("big.csv") as Quad
sink out = file("out.parquet") from s.ok
"#,
    )?;
    let pq_pol =
        parse_policy(b"allow read file \"big.csv\" []\nallow write file \"out.parquet\" []\n")?;
    let pq_lock = parse_lock(
        b"file \"big.csv\" {\n  row []\n  order []\n  a: bigint []\n  b: bigint []\n  c: bigint []\n  d: bigint []\n}\n",
    )?;
    let pq_cfg = RunConfig {
        file: pq_job,
        policy: pq_pol,
        lock: Some(pq_lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Uncompressed,
        max_memory_bytes: Some(1024 * 1024),
        durability: DurabilityConfig::default(),
    };
    run_with_config_opts(&pq_cfg, false)?;
    let reader = SerializedFileReader::new(fs::File::open(dir.join("out.parquet"))?)?;
    assert!(
        reader.metadata().num_row_groups() > 1,
        "1 MiB cap must flush Parquet into multiple bounded row groups, got {}",
        reader.metadata().num_row_groups()
    );

    let pq_tight = RunConfig {
        max_memory_bytes: Some(16),
        ..pq_cfg
    };
    let pq_tight_err = run_with_config_opts(&pq_tight, false)
        .err()
        .ok_or("expected 16-byte cap to reject Parquet sink row before buffering")?;
    assert!(
        pq_tight_err.contains("memory limit exceeded"),
        "{pq_tight_err}"
    );

    let db_dir = TempDir::new("dry_db_cap")?;
    let db_path = db_dir.join("store.sqlite");
    let conn =
        SqliteConn::open_nofollow(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)?;
    conn.execute_batch(
        "CREATE TABLE items (id INTEGER PRIMARY KEY NOT NULL, note TEXT NOT NULL);",
    )?;
    conn.execute_batch("BEGIN;")?;
    let note_pad = "p".repeat(1024);
    for i in 1..=200_i64 {
        conn.execute_batch(&format!(
            "INSERT INTO items (id, note) VALUES ({i}, '{note_pad}');"
        ))?;
    }
    conn.execute_batch("COMMIT;")?;
    drop(conn);

    fs::write(db_dir.join("one.csv"), "id,note\n999,fresh\n")?;
    let db_job = db_dir.join("upsert.dana");
    fs::write(
        &db_job,
        r#"schema Item {
  id: Int
  note: Text
  key(.id)
}
source s = file("one.csv") as Item
sink out = db_upsert(Store, "items", key: .id, allows: []) from s.ok
"#,
    )?;
    let db_pol = parse_policy(
        b"allow read file \"one.csv\" []\nallow read db Store \"items\" []\nallow write db Store \"items\" []\n",
    )?;
    let db_lock = parse_lock(
        b"database Store sqlite\ntable \"items\" {\n  row []\n  order []\n  id: bigint []\n  note: text [trusted]\n  key(.id)\n}\n\nfile \"one.csv\" {\n  row []\n  order []\n  id: bigint []\n  note: text [trusted]\n  key(.id)\n}\n",
    )?;
    let mut dbs = BTreeMap::new();
    dbs.insert("Store".to_owned(), db_path.to_string_lossy().into_owned());
    let dry_cfg = RunConfig {
        file: db_job,
        policy: db_pol,
        lock: Some(db_lock),
        root: Some(db_dir.path.clone()),
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: Some(32 * 1024),
        durability: DurabilityConfig::default(),
    };
    let dry_err = dry_run_with_config(&dry_cfg)
        .err()
        .ok_or("expected dry-run upsert target scan to fail closed under 32 KiB cap")?;
    assert!(dry_err.contains("memory limit exceeded"), "{dry_err}");

    let big_txt = "x".repeat(64 * 1024);
    let mut lb = BatchBuilder::new(vec![int_ty, txt_ty], 4);
    lb.push_payloads(&[Payload::Int(1), Payload::Text(big_txt)]);
    let lbatch = lb.flush().ok_or("expected left batch")?;
    let mut rb = BatchBuilder::new(vec![int_ty, int_ty], 128);
    for i in 0..64_i64 {
        rb.push_payloads(&[Payload::Int(1), Payload::Int(i)]);
    }
    let rbatch = rb.flush().ok_or("expected right batch")?;
    let jb_tight = VmMemoryBudget::new(1024 * 1024);
    let lt = plain_table(vec![
        plain_field("k", Base::Int),
        plain_field("s", Base::Text),
    ]);
    let ot = plain_table(vec![
        plain_field("k", Base::Int),
        plain_field("s", Base::Text),
        plain_field("v2", Base::Int),
    ]);
    let idx2 = RightJoinIndex::build(
        Kind::Many,
        Rc::new(GuardedBatches::unguarded(vec![rbatch])),
        &lt,
        &right_ty,
        &ot,
        &["k".to_owned()],
        BatchLimits::new(4096, &jb_tight),
    )
    .map_err(|e| e.into_message())?;
    let single_batch_err = idx2
        .probe(&[lbatch], &jb_tight)
        .err()
        .ok_or("expected in-progress single join batch to fail under 1 MiB cap")?
        .into_message();
    assert!(
        single_batch_err.contains("memory limit exceeded"),
        "{single_batch_err}"
    );
    drop(idx2);
    assert_eq!(jb_tight.used_bytes(), 0);

    let dec_opt = ScalarTy::optional(Base::Decimal);
    let pq_fields = vec![
        Field {
            ty: dec_opt,
            ..plain_field("d1", Base::Decimal)
        },
        Field {
            ty: dec_opt,
            ..plain_field("d2", Base::Decimal)
        },
        Field {
            ty: dec_opt,
            ..plain_field("d3", Base::Decimal)
        },
        Field {
            ty: dec_opt,
            ..plain_field("d4", Base::Decimal)
        },
    ];
    let mut nb = BatchBuilder::new(vec![dec_opt, dec_opt, dec_opt, dec_opt], 20_000);
    for _ in 0..20_000 {
        nb.push_payloads(&[Payload::None, Payload::None, Payload::None, Payload::None]);
    }
    let null_batch = nb.flush().ok_or("expected null decimal batch")?;
    let null_pq_path = dir.join("null_decs.parquet");
    let null_budget = VmMemoryBudget::new(1024 * 1024);
    let mut null_pw = dana_exec::formats::parquet::writer::ParquetWriter::new_budgeted(
        fs::File::create(&null_pq_path)?,
        pq_fields,
        ParquetCompression::Uncompressed,
        &null_budget,
    )?;
    null_pw.write_batch(&null_batch)?;
    null_pw.finish()?;
    assert_eq!(null_budget.used_bytes(), 0);
    let null_reader = SerializedFileReader::new(fs::File::open(&null_pq_path)?)?;
    assert!(
        null_reader.metadata().num_row_groups() > 1,
        "all-null Decimal columns must trigger bounded row-group flushes, got {}",
        null_reader.metadata().num_row_groups()
    );

    let bool_ty = ScalarTy::required(Base::Bool);
    let mut bb8 = BatchBuilder::new(vec![bool_ty; 8], 10_000);
    let bool_row = vec![Payload::Bool(true); 8];
    for _ in 0..10_000 {
        bb8.push_payloads(&bool_row);
    }
    let bbatch = bb8.flush().ok_or("expected bool batch")?;
    let exp_bytes = dana_exec::vm::budget::expanded_batches_rows_bytes(&[bbatch])
        .ok_or("expected expanded bytes")?;
    assert!(
        exp_bytes >= 4_000_000,
        "expanded 10k x 8-bool rows must reflect Value size (~4 MiB), got {exp_bytes}"
    );
    Ok(())
}
