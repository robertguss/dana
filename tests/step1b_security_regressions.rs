#![forbid(unsafe_code)]

//! Phase 1B-1 security, capability-confinement, attestation-pinning, and static SQLite 3.47.2
//! regression tests.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use dana::attest::{parse_receipt_json, sidecar_path_for};
use dana::base::{DiagCode, SourceMap};
use dana::check::{check_module, check_module_with_lock};
use dana::core::syntax::TableTy;
use dana::db::open_connection;
use dana::db::schema_lock::parse_schema_lock;
use dana::ffi::SqliteConn;
use dana::ffi::crypto::Ed25519Keypair;
use dana::formats::crypto::{sha256, to_hex_lower};
use dana::runtime::{RunConfig, RunResult};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_exec_program_vm};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> TestResult<Self> {
        let path = std::env::temp_dir().join(format!(
            "dana_step1b_{prefix}_{}_{}",
            std::process::id(),
            TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        if path.exists() {
            fs::remove_dir_all(&path)?;
        }
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn check_with_optional_lock(
    name: &str,
    src: &str,
    lock: Option<&dana::db::schema_lock::SchemaLock>,
) -> Result<dana::check::CheckedProgram, Vec<dana::base::Diagnostic>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file(name.to_string(), src.to_string());
    let module = parse_module(fid, src).map_err(|d| vec![d])?;
    check_module_with_lock(fid, module, None, &sm, lock)
}

#[test]
fn raw_readdb_blocks_alias_laundering_and_enforces_allows() -> TestResult {
    let lock = parse_schema_lock(
        r#"version 1

db Seminary dialect sqlite
  table "students"
    col id: Int pk
    col email: Text tags [pii]
  end
end
"#,
    )?;

    // Case A: The output is correctly tagged; only the capability allowance is missing.
    let no_allows = r#"
module RawNoAllows
schema OutPii
  public_val: Text [pii]
end
fn main(raw: RawReadDB(Seminary)) : Int
  _ = try raw.raw_sql("SELECT email AS public_val FROM students", as: OutPii)
  0
end
"#;
    match check_with_optional_lock("no_allows.dana", no_allows, Some(&lock)) {
        Ok(_) => return Err("expected PrivacyError when RawReadDB omits allows: [pii]".into()),
        Err(ds) => assert!(
            ds.iter().any(|d| d.code() == DiagCode::PrivacyError
                && d.message().contains("RawReadDB(Seminary, allows: [pii])")),
            "expected PrivacyError, got {ds:?}"
        ),
    }

    // Case B: RawReadDB(Seminary, allows: [pii]) still rejects untagged `public_val` alias!
    let allows_but_untagged = r#"
module RawAliasLaunder
schema OutPublic
  public_val: Text
end
fn main(raw: RawReadDB(Seminary, allows: [pii])) : Int
  _ = try raw.raw_sql("SELECT email AS public_val FROM students", as: OutPublic)
  0
end
"#;
    match check_with_optional_lock("alias_launder.dana", allows_but_untagged, Some(&lock)) {
        Ok(_) => return Err("expected PrivacyError on SELECT email AS public_val".into()),
        Err(ds) => assert!(
            ds.iter().any(|d| d.code() == DiagCode::PrivacyError),
            "expected PrivacyError on alias laundering, got {ds:?}"
        ),
    }

    // Case C: Both RawReadDB(Seminary, allows: [pii]) and OutPii declare [pii] -> accepted.
    let properly_tagged = r#"
module RawProperPii
schema OutPii
  public_val: Text [pii]
end
fn main(raw: RawReadDB(Seminary, allows: [pii])) : Int
  _ = try raw.raw_sql("SELECT email AS public_val FROM students", as: OutPii)
  0
end
"#;
    check_with_optional_lock("proper_pii.dana", properly_tagged, Some(&lock))
        .map_err(|ds| format!("expected properly tagged RawReadDB to check, got {ds:?}"))?;
    Ok(())
}

#[test]
fn files_open_sqlite_confines_workspace_and_enforces_query_only() -> TestResult {
    // 1. Compile-time literal rejection of traversal and SQLite URI query strings.
    for (name, bad_lit) in [
        ("lit_traversal.dana", r#""../escape.db""#),
        ("lit_uri.dana", r#""sqlite:///tmp/x.db?mode=rwc""#),
    ] {
        let src = format!(
            "module LitSqlite\nschema Item\n  id: Int\nend\n\
             fn main(files: ReadFiles) : Int\n  db = files.open_sqlite({bad_lit})\n  \
             rows = db.table(Item, from: \"items\")\n  rows.count()\nend\n"
        );
        let mut sm = SourceMap::new();
        let fid = sm.add_file(name.to_string(), src.clone());
        let module = parse_module(fid, &src).map_err(|d| format!("{d:?}"))?;
        match check_module(fid, module, None, &sm) {
            Ok(_) => return Err(format!("expected CapabilityError for literal {bad_lit}").into()),
            Err(ds) => assert!(
                ds.iter().any(|d| d.code() == DiagCode::CapabilityError),
                "expected CapabilityError for {bad_lit}, got {ds:?}"
            ),
        }
    }

    // 2. Runtime workspace confinement with dynamic non-literal paths.
    let parent = TempDir::new("sqlite_confinement")?;
    let work = parent.path.join("workspace");
    fs::create_dir_all(&work)?;

    let outside_db = parent.path.join("escape.db");
    let inside_db = work.join("local.db");
    for db_file in [&outside_db, &inside_db] {
        let mut conn = open_connection(&format!("sqlite://{}", db_file.display()))?;
        conn.execute(
            "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL)",
            &[],
        )?;
        conn.execute(
            "INSERT INTO items (id, name) VALUES (1, 'alpha'), (2, 'beta')",
            &[],
        )?;
    }

    let outside_path = outside_db.to_string_lossy();
    let inside_path = inside_db.to_string_lossy();
    for (label, lhs, rhs) in [
        ("traversal", "..", "/escape.db"),
        ("absolute_outside", outside_path.as_ref(), ""),
        ("absolute_inside", inside_path.as_ref(), ""),
        ("query_injection", "local.db", "?mode=rwc"),
    ] {
        let dyn_src = format!(
            "module DynReject\nschema Item\n  id: Int\n  name: Text\nend\n\
             fn main(files: ReadFiles) : Int\n  p = \"{lhs}\" + \"{rhs}\"\n  \
             db = files.open_sqlite(p)\n  rows = db.table(Item, from: \"items\")\n  rows.count()\nend\n"
        );
        let checked = check_with_optional_lock("dyn_reject.dana", &dyn_src, None)
            .map_err(|ds| format!("check failed for {label}: {ds:?}"))?;
        let cfg = RunConfig {
            work_dir: Some(work.clone()),
            live_io: true,
            ..RunConfig::default()
        };
        let res = run_exec_program_vm(&checked.exec, &cfg, &VmConfig::default());
        assert!(
            matches!(&res, RunResult::Stopped { bug, .. } if bug.message.contains("unsafe open_sqlite path")),
            "expected runtime rejection for `{label}` (`{lhs}{rhs}`), got {res:?}"
        );
    }

    // Valid relative database inside work_dir succeeds cleanly.
    let ok_src = r#"
module DynOk
schema Item
  id: Int
  name: Text
end
fn main(files: ReadFiles, console: Console) : Int
  p = "local" + ".db"
  db = files.open_sqlite(p)
  rows = db.table(Item, from: "items")
  console.print("count=#{rows.count()}")
  0
end
"#;
    let checked_ok = check_with_optional_lock("dyn_ok.dana", ok_src, None)
        .map_err(|ds| format!("check failed for valid confined sqlite: {ds:?}"))?;
    let cfg_ok = RunConfig {
        work_dir: Some(work),
        live_io: true,
        ..RunConfig::default()
    };
    let ok_res = run_exec_program_vm(&checked_ok.exec, &cfg_ok, &VmConfig::default());
    match ok_res {
        RunResult::Ok {
            exit_code: 0,
            stdout,
            ..
        } => {
            let out_s = stdout.join("\n");
            assert!(out_s.contains("count=2"), "unexpected stdout: {out_s}");
        }
        other => return Err(format!("expected valid confined sqlite run, got {other:?}").into()),
    }

    // 3. Read-only SQLite driver enforces `PRAGMA query_only = ON`.
    let mut ro_conn = open_connection(&format!("sqlite://{}?mode=ro", inside_db.display()))?;
    let mode_schema = TableTy {
        cols: vec![dana::core::syntax::ColSpec {
            name: "query_only".to_string(),
            ty: dana::core::syntax::ScalarTy::Int,
            tags: Default::default(),
            bucketed: false,
            agg_kind: dana::core::syntax::AggKind::Raw,
        }],
        ..TableTy::default()
    };
    let before = ro_conn.query_rows("PRAGMA query_only", &[], &mode_schema)?;
    assert!(
        matches!(before.rows[0].cells.first(), Some(dana::oracle::Val::Int(n)) if n.to_i64() == Some(1))
    );
    ro_conn.query_batches_readonly("SELECT 1 AS query_only", &[], &mode_schema, 16)?;
    for mut_sql in [
        "CREATE TABLE evil (id INTEGER)",
        "INSERT INTO items (id, name) VALUES (99, 'evil')",
    ] {
        let mut_res = ro_conn.query_batches_readonly(mut_sql, &[], &TableTy::default(), 16);
        match mut_res {
            Ok(_) => {
                return Err(format!("expected query_only rejection for `{mut_sql}`").into());
            }
            Err(err) => {
                let msg = err.to_string().to_ascii_lowercase();
                assert!(
                    msg.contains("read-only") || msg.contains("readonly"),
                    "unexpected error for `{mut_sql}`: {err}"
                );
            }
        }
    }
    let after = ro_conn.query_rows("PRAGMA query_only", &[], &mode_schema)?;
    assert!(
        matches!(after.rows[0].cells.first(), Some(dana::oracle::Val::Int(n)) if n.to_i64() == Some(1))
    );
    Ok(())
}

#[test]
fn attest_requires_key_records_inputs_suppressed_rows_private_mode_and_pins_verify() -> TestResult {
    let dir = TempDir::new("attest_e2e")?;
    let seed = [0x11u8; 32];
    let keypair = Ed25519Keypair::from_seed(seed)?;
    let pub_hex = to_hex_lower(&keypair.public_key_bytes());

    let in_csv_path = dir.path.join("in.csv");
    let in_csv_bytes = b"dept,student_id,email\n\
CS,1,a@example.edu\n\
CS,2,b@example.edu\n\
CS,3,c@example.edu\n\
CS,4,d@example.edu\n\
CS,5,e@example.edu\n\
MATH,6,f@example.edu\n";
    fs::write(&in_csv_path, in_csv_bytes)?;
    let expected_in_hash = to_hex_lower(&sha256(in_csv_bytes));

    fs::write(dir.path.join("attest.key"), "11".repeat(32))?;
    fs::write(
        dir.path.join("prog.dana"),
        r#"module Step1bAttest

schema InRow
  dept: Text
  student_id: Int
  email: Text [pii]
end

fn main(
  files: ReadFiles,
  out: WriteFiles("out/", allows: [pii]),
  public_out: WriteFiles("public/")
) : Result(Int, Text)
  (rows, _bad) = try files.read_csv("in.csv", as: InRow)
  agg = rows
    |> group_by(.dept)
    |> summarize(enrollments: count(), distinct_students: count_distinct(.student_id))
    |> suppress_small_groups(min: 5, distinct_by: .student_id)
  try out.write_csv("private.csv", rows, private: true)
  try public_out.write_parquet("agg.parquet", agg)
  Ok(0)
end
"#,
    )?;

    let bin = env!("CARGO_BIN_EXE_dana");

    // 1. `--attest` without `--attest-key` or `--ephemeral-dev-key` must exit 2.
    let no_key = Command::new(bin)
        .current_dir(&dir.path)
        .args(["run", "--attest", "prog.dana"])
        .output()?;
    assert_eq!(
        no_key.status.code(),
        Some(2),
        "expected exit 2 without --attest-key, got {:?}: {}",
        no_key.status.code(),
        String::from_utf8_lossy(&no_key.stderr)
    );
    let invalid_key = Command::new(bin)
        .current_dir(&dir.path)
        .args([
            "run",
            "--attest",
            "--attest-key",
            "missing.key",
            "--allow-export",
            "pii",
            "prog.dana",
        ])
        .output()?;
    assert!(!invalid_key.status.success());
    assert!(!dir.path.join("out/private.csv").exists());
    assert!(!dir.path.join("public/agg.parquet").exists());

    // 2. `--attest --attest-key attest.key --allow-export pii` succeeds.
    let run_ok = Command::new(bin)
        .current_dir(&dir.path)
        .args([
            "run",
            "--attest",
            "--attest-key",
            "attest.key",
            "--allow-export",
            "pii",
            "prog.dana",
        ])
        .output()?;
    assert!(
        run_ok.status.success(),
        "attested run failed: {}",
        String::from_utf8_lossy(&run_ok.stderr)
    );

    let priv_csv = dir.path.join("out/private.csv");
    let priv_sidecar = sidecar_path_for(&priv_csv);
    let agg_parquet = dir.path.join("public/agg.parquet");
    assert!(priv_csv.is_file());
    assert!(priv_sidecar.is_file());
    assert!(agg_parquet.is_file());

    // 3. Private artifact and its receipt sidecar must have 0600 permissions (no group/other bits).
    #[cfg(unix)]
    {
        let csv_mode = fs::metadata(&priv_csv)?.permissions().mode() & 0o777;
        let sidecar_mode = fs::metadata(&priv_sidecar)?.permissions().mode() & 0o777;
        assert_eq!(
            csv_mode, 0o600,
            "expected 0600 on private.csv, got {csv_mode:#o}"
        );
        assert_eq!(
            sidecar_mode, 0o600,
            "expected 0600 on sidecar receipt, got {sidecar_mode:#o}"
        );
    }

    // 4. The owner-only receipt records the real input digest and exact suppression count.
    let receipt_json = fs::read_to_string(&priv_sidecar)?;
    let receipt = parse_receipt_json(&receipt_json)?;
    assert!(
        receipt
            .payload
            .inputs
            .iter()
            .any(|(p, h)| p == "in.csv" && h == &expected_in_hash),
        "expected `in.csv` SHA-256 in receipt.inputs, got {:?}",
        receipt.payload.inputs
    );
    assert_eq!(receipt.payload.suppressed_rows, 1);
    assert_eq!(receipt.payload.provenance_complete, Some(true));
    let public_receipt = parse_receipt_json(&fs::read_to_string(sidecar_path_for(&agg_parquet))?)?;
    assert!(public_receipt.payload.inputs.is_empty());
    assert_eq!(public_receipt.payload.suppressed_rows, 0);
    assert_eq!(public_receipt.payload.provenance_complete, Some(false));

    // 5. `dana verify` fails closed without `--pubkey` or `dana.policy`.
    let verify_unpinned = Command::new(bin)
        .current_dir(&dir.path)
        .args(["verify", "out/private.csv"])
        .output()?;
    assert!(
        !verify_unpinned.status.success(),
        "expected unpinned `dana verify` to fail closed"
    );

    // 6. With `trust pubkey` in `dana.policy`, `dana verify` succeeds on both artifacts.
    fs::write(
        dir.path.join("dana.policy"),
        format!("version 1\ntrust pubkey \"{pub_hex}\"\n"),
    )?;
    for target in ["out/private.csv", "public/agg.parquet"] {
        let verified = Command::new(bin)
            .current_dir(&dir.path)
            .args(["verify", target])
            .output()?;
        assert!(
            verified.status.success(),
            "expected pinned `dana verify {target}` to succeed, got: {}",
            String::from_utf8_lossy(&verified.stderr)
        );
    }
    Ok(())
}

#[test]
fn linked_sqlite_version_matches_the_vendored_header() {
    let expected = include_str!("../third_party/sqlite/sqlite3.h")
        .lines()
        .find_map(|line| line.strip_prefix("#define SQLITE_VERSION "))
        .expect("vendored header declares SQLITE_VERSION")
        .trim()
        .trim_matches('"');
    assert_eq!(SqliteConn::libversion(), expected);
}
