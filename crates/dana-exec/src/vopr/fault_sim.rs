#![forbid(unsafe_code)]

use crate::formats::parquet::ParquetCompression;
use crate::runtime::fault::{FaultKind, SimPlan, SimReport, SimScope};
use crate::runtime::ledger::LedgerSession;
use crate::runtime::{DurabilityConfig, RunConfig, run_with_config_opts};
use crate::vopr::diff::VOPR_HMAC_SECRET;
use crate::vopr::rng::{SeedRng, TempSandbox};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use rusqlite::Connection;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

const FAULT_SECRET_SENTINEL: &str = "VOPR_FAULT_SECRET_99117733";
const PRIOR_CSV_BYTES: &[u8] = b"row_id,person_id,amount,clean_note\n0,prior,0,prior\n";

const FAULT_DANA_SRC: &str = r#"schema Event {
  row_id: Int
  person_id: Int [pii]
  dept: Text
  amount: Int where .amount >= 0
  note: Text
  secret_tok: Text [secret]
  key(.row_id)
}

source events = file("events.csv") as Event

pipeline clean = events.ok
  |> redact(.secret_tok)
  |> pseudonymize(.person_id, key: secret("hmac_key"), version: 1)
  |> derive(clean_note: .note.trim)
  |> select(.row_id, .person_id, .amount, .clean_note)
  |> sort(asc(.row_id))

pipeline dept_agg = events.ok
  |> group_by(.dept)
  |> summarize(headcount: count_distinct(.person_id), total: sum(.amount))
  |> suppress_small_groups(min: 5, distinct_by: .person_id, mode: drop)
  |> sort(asc(.dept))

sink out_parquet = file("out/summary.parquet", private: true, allows: [pii, secret]) from dept_agg
sink out_csv = file("out/clean.csv", private: true, sanitize_formulas: true, allows: [pii, secret]) from clean
sink out_db = db_upsert(App, "clean_records", key: .row_id, allows: [pii, secret]) from clean
sink out_bad = file("out/quarantine.jsonl", private: true, allows: [pii, secret]) from events.bad |> select(.line, .column, .error_kind)
"#;

const FAULT_POLICY_SRC: &str = "min_group_size 5\n\
forbid manual_declassify\n\
allow read file \"events.csv\" [pii, secret]\n\
allow secret \"hmac_key\"\n\
allow write file \"out/summary.parquet\" [pii, secret]\n\
allow export file \"out/summary.parquet\" [pii, secret]\n\
allow write file \"out/clean.csv\" [pii, secret]\n\
allow export file \"out/clean.csv\" [pii, secret]\n\
allow write db App \"clean_records\" [pii, secret]\n\
allow export db App \"clean_records\" [pii, secret]\n\
allow write file \"out/quarantine.jsonl\" [pii, secret]\n\
allow export file \"out/quarantine.jsonl\" [pii, secret]\n";

const FAULT_LOCK_SRC: &str = "database App sqlite\n\
table \"clean_records\" {\n\
  row [pii, secret, untrusted]\n\
  order [pii, secret, untrusted]\n\
  row_id: bigint [untrusted]\n\
  person_id: text [pii, untrusted]\n\
  amount: bigint [untrusted]\n\
  clean_note: text [untrusted]\n\
  key(.row_id)\n\
}\n\
file \"events.csv\" {\n\
  row []\n\
  order []\n\
  row_id: bigint []\n\
  person_id: bigint [pii, person_id]\n\
  dept: text []\n\
  amount: bigint []\n\
  note: text []\n\
  secret_tok: text [secret]\n\
  key(.row_id)\n\
}\n";

struct BaselineOutputs {
    parquet: Vec<u8>,
    csv: Vec<u8>,
    quarantine: Vec<u8>,
    sqlite_rows: Vec<(i64, String, i64, String)>,
    hits: [usize; FaultKind::COUNT],
}

struct FaultCaseSpec<'a> {
    seed: u64,
    step_i: usize,
    events_csv: &'a str,
    baseline: &'a BaselineOutputs,
    kind: FaultKind,
    trigger_at: usize,
    partial_bytes: usize,
}

pub fn run_fault_seed(seed: u64, aggregate_report: &mut SimReport) -> Result<(), String> {
    let mut rng = SeedRng::new(seed ^ 0xfa01_751a_1234_5678);
    let events_csv = generate_fault_events_csv(&mut rng);
    let baseline = run_baseline(seed, &events_csv, aggregate_report)?;

    let mut schedule: Vec<(FaultKind, usize, usize)> = Vec::new();
    for kind in [
        FaultKind::StageCreate,
        FaultKind::CommitRename,
        FaultKind::LedgerAppendWrite,
        FaultKind::LedgerAppendSync,
        FaultKind::LedgerPartialWrite,
        FaultKind::MemoryReserve,
    ] {
        let total = baseline.hits[kind.as_index()];
        if total == 0 {
            continue;
        }
        let target_idx = match kind {
            FaultKind::CommitRename | FaultKind::LedgerAppendWrite => rng.gen_range(total),
            FaultKind::MemoryReserve => rng.gen_range(total),
            _ => rng.gen_range(total),
        };
        let partial = if kind == FaultKind::LedgerPartialWrite {
            1 + rng.gen_range(32)
        } else {
            0
        };
        schedule.push((kind, target_idx, partial));
        if kind == FaultKind::CommitRename && total > 1 {
            let other = (target_idx + 1) % total;
            schedule.push((kind, other, 0));
        }
        if kind == FaultKind::LedgerAppendWrite && total > 1 {
            let other = (target_idx + 1) % total;
            schedule.push((kind, other, 0));
        }
    }

    for (step_i, &(kind, trigger_at, partial_bytes)) in schedule.iter().enumerate() {
        run_single_fault_case(
            &FaultCaseSpec {
                seed,
                step_i,
                events_csv: &events_csv,
                baseline: &baseline,
                kind,
                trigger_at,
                partial_bytes,
            },
            aggregate_report,
        )?;
    }

    Ok(())
}

fn generate_fault_events_csv(rng: &mut SeedRng) -> String {
    let mut out = String::from("row_id,person_id,dept,amount,note,secret_tok\n");
    let mut row_id = 1i64;
    let depts = [("Arts", 6usize), ("Music", 2usize), ("History", 5usize)];
    let mut pid = 100i64;
    for &(dept, people) in &depts {
        for _ in 0..people {
            let amt = rng.gen_i64_range(5, 100);
            let _ = writeln!(
                out,
                "{row_id},{pid},{dept},{amt},\" ok_{row_id} \",{FAULT_SECRET_SENTINEL}_{row_id}"
            );
            row_id += 1;
            pid += 1;
        }
    }
    let bad_count = 1 + rng.gen_range(3);
    for _ in 0..bad_count {
        let neg = -rng.gen_i64_range(1, 50);
        let _ = writeln!(
            out,
            "{row_id},{pid},Arts,{neg},bad_row,{FAULT_SECRET_SENTINEL}_{row_id}"
        );
        row_id += 1;
        pid += 1;
    }
    out
}

fn setup_fault_sandbox(
    tag: &str,
    seed: u64,
    events_csv: &str,
) -> Result<(TempSandbox, RunConfig, std::path::PathBuf), String> {
    let sandbox = TempSandbox::new(tag, seed)?;
    let root = sandbox.mkdir_private("root")?;
    let out_dir = sandbox.mkdir_private("root/out")?;
    let _ = out_dir;
    sandbox.write_private_file("root/out/clean.csv", PRIOR_CSV_BYTES)?;
    fs::write(root.join("events.csv"), events_csv)
        .map_err(|e| format!("write events.csv failed: {e}"))?;

    let db_path = sandbox.join("app.db");
    let conn = Connection::open(&db_path).map_err(|e| format!("open fault sqlite failed: {e}"))?;
    conn.execute_batch(
        "CREATE TABLE clean_records (row_id INTEGER PRIMARY KEY NOT NULL, person_id TEXT NOT NULL, amount INTEGER NOT NULL, clean_note TEXT NOT NULL);",
    )
    .map_err(|e| format!("create clean_records failed: {e}"))?;
    drop(conn);

    let dana_path = sandbox.join("job.dana");
    fs::write(&dana_path, FAULT_DANA_SRC)
        .map_err(|e| format!("write fault job.dana failed: {e}"))?;
    let secret_path = sandbox.write_private_file("hmac.key", VOPR_HMAC_SECRET)?;
    let ledger_path = sandbox.join("dana.ledger");

    let policy = parse_policy(FAULT_POLICY_SRC.as_bytes())
        .map_err(|e| format!("fault policy error: {e}"))?;
    let lock =
        parse_lock(FAULT_LOCK_SRC.as_bytes()).map_err(|e| format!("fault lock error: {e}"))?;

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("App".to_owned(), db_path.display().to_string());
    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);

    let cfg = RunConfig {
        file: dana_path,
        policy,
        lock: Some(lock),
        root: Some(root),
        db_bindings,
        secret_files,
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger_path),
            idempotency_key: Some(format!("vopr-fault-{seed:016x}")),
            ..DurabilityConfig::default()
        },
    };
    Ok((sandbox, cfg, db_path))
}

fn run_baseline(
    seed: u64,
    events_csv: &str,
    aggregate_report: &mut SimReport,
) -> Result<BaselineOutputs, String> {
    let (sandbox, cfg, db_path) = setup_fault_sandbox("fault_base", seed, events_csv)?;
    let scope = SimScope::observe_only();
    let res = run_with_config_opts(&cfg, false);
    let report = scope.finish();
    aggregate_report.merge(&report);
    res.map_err(|e| format!("baseline fault scenario failed: {e}"))?;

    let root = sandbox.join("root");
    let parquet = fs::read(root.join("out/summary.parquet"))
        .map_err(|e| format!("read baseline parquet failed: {e}"))?;
    let csv = fs::read(root.join("out/clean.csv"))
        .map_err(|e| format!("read baseline csv failed: {e}"))?;
    let quarantine = fs::read(root.join("out/quarantine.jsonl"))
        .map_err(|e| format!("read baseline quarantine failed: {e}"))?;
    let sqlite_rows = read_sqlite_clean_rows(&db_path)?;
    assert_no_tmp_files(&root)?;
    assert_private_mode(&root.join("out/clean.csv"))?;
    assert_private_mode(&root.join("out/summary.parquet"))?;
    assert_private_mode(&root.join("out/quarantine.jsonl"))?;

    Ok(BaselineOutputs {
        parquet,
        csv,
        quarantine,
        sqlite_rows,
        hits: report.kind_hits,
    })
}

fn run_single_fault_case(
    spec: &FaultCaseSpec<'_>,
    aggregate_report: &mut SimReport,
) -> Result<(), String> {
    let FaultCaseSpec {
        seed,
        step_i,
        events_csv,
        baseline,
        kind,
        trigger_at,
        partial_bytes,
    } = *spec;
    let tag = format!("flt_{step_i}");
    let (sandbox, cfg, db_path) = setup_fault_sandbox(&tag, seed, events_csv)?;
    let root = sandbox.join("root");
    let ledger_path = sandbox.join("dana.ledger");

    let plan = if kind == FaultKind::LedgerPartialWrite {
        SimPlan::partial_ledger_at(trigger_at, partial_bytes)
    } else {
        SimPlan::fail_at(kind, trigger_at)
    };
    let scope = SimScope::install(plan);
    let res = run_with_config_opts(&cfg, false);
    let report = scope.finish();
    aggregate_report.merge(&report);

    let err_msg = match res {
        Ok(out) => {
            return Err(format!(
                "fault {:?}@{trigger_at} did not fail run (got Ok({out:?}), triggered={:?})",
                kind, report.triggered
            ));
        }
        Err(e) => e,
    };
    if err_msg.contains(FAULT_SECRET_SENTINEL) {
        return Err(format!(
            "secret sentinel leaked in fault error ({kind:?}@{trigger_at}): {err_msg}"
        ));
    }

    assert_no_tmp_files(&root)?;
    check_atomic_output_state(&root, baseline, kind, trigger_at)?;
    check_no_secret_in_files(&root, &ledger_path)?;

    if kind == FaultKind::LedgerPartialWrite {
        return verify_torn_ledger_fail_closed(
            &ledger_path,
            trigger_at,
            partial_bytes,
            aggregate_report,
        );
    }

    let mut recovery_cfg = cfg.clone();
    if let Some(rid) = find_incomplete_run_id(&ledger_path, kind, trigger_at)? {
        recovery_cfg.durability.idempotency_key = None;
        recovery_cfg.durability.resume_run_id = Some(rid);
    }
    run_observed_step(
        &recovery_cfg,
        aggregate_report,
        &format!("recovery after {kind:?}@{trigger_at}"),
    )?;
    verify_converged_to_baseline(&root, &db_path, baseline, kind, trigger_at)?;

    run_observed_step(
        &cfg,
        aggregate_report,
        &format!("idempotent replay after {kind:?}@{trigger_at}"),
    )?;
    verify_converged_to_baseline(&root, &db_path, baseline, kind, trigger_at)?;

    Ok(())
}

fn verify_torn_ledger_fail_closed(
    ledger_path: &Path,
    trigger_at: usize,
    partial_bytes: usize,
    aggregate_report: &mut SimReport,
) -> Result<(), String> {
    match LedgerSession::open_locked(ledger_path) {
        Ok(_) => Err(format!(
            "torn ledger at {trigger_at} ({partial_bytes} bytes) was silently accepted!"
        )),
        Err(e) => {
            if !e.contains("corrupt ledger") {
                return Err(format!(
                    "torn ledger produced unexpected error (expected corrupt ledger): {e}"
                ));
            }
            *aggregate_report
                .events
                .entry("torn_ledger_fail_closed")
                .or_insert(0) += 1;
            Ok(())
        }
    }
}

fn find_incomplete_run_id(
    ledger_path: &Path,
    kind: FaultKind,
    trigger_at: usize,
) -> Result<Option<String>, String> {
    if !ledger_path.exists() {
        return Ok(None);
    }
    let sess = LedgerSession::open_locked(ledger_path)
        .map_err(|e| format!("open ledger after {kind:?}@{trigger_at} failed: {e}"))?;
    Ok(sess
        .state()
        .runs
        .iter()
        .find(|(_, r)| !r.committed)
        .map(|(id, _)| id.clone()))
}

fn run_observed_step(
    cfg: &RunConfig,
    aggregate_report: &mut SimReport,
    context: &str,
) -> Result<(), String> {
    let scope = SimScope::observe_only();
    let res = run_with_config_opts(cfg, false);
    let report = scope.finish();
    aggregate_report.merge(&report);
    res.map(|_| ())
        .map_err(|e| format!("{context} failed: {e}"))
}

fn check_atomic_output_state(
    root: &Path,
    baseline: &BaselineOutputs,
    kind: FaultKind,
    trigger_at: usize,
) -> Result<(), String> {
    let csv_path = root.join("out/clean.csv");
    assert_private_mode(&csv_path)?;
    let csv_now = fs::read(&csv_path).map_err(|e| format!("read clean.csv failed: {e}"))?;
    if csv_now != PRIOR_CSV_BYTES && csv_now != baseline.csv {
        return Err(format!(
            "non-atomic clean.csv after {kind:?}@{trigger_at}: neither prior nor committed bytes"
        ));
    }
    let pq_path = root.join("out/summary.parquet");
    if pq_path.exists() {
        assert_private_mode(&pq_path)?;
        let pq_now = fs::read(&pq_path).map_err(|e| format!("read parquet failed: {e}"))?;
        if pq_now != baseline.parquet {
            return Err(format!(
                "partial/corrupt summary.parquet left behind after {kind:?}@{trigger_at}"
            ));
        }
    }
    let q_path = root.join("out/quarantine.jsonl");
    if q_path.exists() {
        assert_private_mode(&q_path)?;
        let q_now = fs::read(&q_path).map_err(|e| format!("read quarantine failed: {e}"))?;
        if q_now != baseline.quarantine {
            return Err(format!(
                "partial/corrupt quarantine.jsonl left behind after {kind:?}@{trigger_at}"
            ));
        }
    }
    Ok(())
}

fn verify_converged_to_baseline(
    root: &Path,
    db_path: &Path,
    baseline: &BaselineOutputs,
    kind: FaultKind,
    trigger_at: usize,
) -> Result<(), String> {
    let pq = fs::read(root.join("out/summary.parquet"))
        .map_err(|e| format!("read recovered parquet failed: {e}"))?;
    if pq != baseline.parquet {
        return Err(format!(
            "recovered summary.parquet diverged from baseline after {kind:?}@{trigger_at}"
        ));
    }
    let csv = fs::read(root.join("out/clean.csv"))
        .map_err(|e| format!("read recovered csv failed: {e}"))?;
    if csv != baseline.csv {
        return Err(format!(
            "recovered clean.csv diverged from baseline after {kind:?}@{trigger_at}"
        ));
    }
    let q = fs::read(root.join("out/quarantine.jsonl"))
        .map_err(|e| format!("read recovered quarantine failed: {e}"))?;
    if q != baseline.quarantine {
        return Err(format!(
            "recovered quarantine.jsonl diverged from baseline after {kind:?}@{trigger_at}"
        ));
    }
    let rows = read_sqlite_clean_rows(db_path)?;
    if rows != baseline.sqlite_rows {
        return Err(format!(
            "recovered sqlite clean_records diverged after {kind:?}@{trigger_at}"
        ));
    }
    assert_no_tmp_files(root)?;
    Ok(())
}

fn read_sqlite_clean_rows(db_path: &Path) -> Result<Vec<(i64, String, i64, String)>, String> {
    let conn = Connection::open(db_path).map_err(|e| format!("open sqlite failed: {e}"))?;
    let mut stmt = conn
        .prepare("SELECT row_id, person_id, amount, clean_note FROM clean_records ORDER BY row_id")
        .map_err(|e| format!("prepare sqlite failed: {e}"))?;
    let mapped = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))
        .map_err(|e| format!("query sqlite failed: {e}"))?;
    let mut out = Vec::new();
    for item in mapped {
        out.push(item.map_err(|e| format!("read sqlite row failed: {e}"))?);
    }
    Ok(out)
}

fn assert_no_tmp_files(root: &Path) -> Result<(), String> {
    for dir in [root.to_path_buf(), root.join("out")] {
        if !dir.exists() {
            continue;
        }
        let entries =
            fs::read_dir(&dir).map_err(|e| format!("read_dir '{}' failed: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
            let name = entry.file_name();
            if name.to_string_lossy().starts_with(".dana.tmp.") {
                return Err(format!(
                    "leaked staged temporary file '{}'",
                    entry.path().display()
                ));
            }
        }
    }
    Ok(())
}

fn check_no_secret_in_files(root: &Path, ledger_path: &Path) -> Result<(), String> {
    let needle = FAULT_SECRET_SENTINEL.as_bytes();
    for path in [
        root.join("out/clean.csv"),
        root.join("out/quarantine.jsonl"),
        ledger_path.to_path_buf(),
    ] {
        if path.exists() {
            let bytes = fs::read(&path)
                .map_err(|e| format!("read '{}' for secret check failed: {e}", path.display()))?;
            if bytes.windows(needle.len()).any(|w| w == needle) {
                return Err(format!("secret sentinel leaked into '{}'", path.display()));
            }
        }
    }
    Ok(())
}

#[cfg(unix)]
fn assert_private_mode(path: &Path) -> Result<(), String> {
    let meta =
        fs::symlink_metadata(path).map_err(|e| format!("stat '{}' failed: {e}", path.display()))?;
    let mode = meta.permissions().mode() & 0o777;
    if (mode & 0o077) != 0 {
        return Err(format!(
            "private file '{}' has insecure mode {:04o}",
            path.display(),
            mode
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn assert_private_mode(_path: &Path) -> Result<(), String> {
    Ok(())
}
