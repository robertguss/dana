#![forbid(unsafe_code)]

//! Wave 0.1 security hardening tests: fail-closed real secrets, key length validation,
//! versioned HMAC pseudonyms, selective tag clearing, and CLI `--secret-file`.

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use dana::base::{DiagCode, SourceMap};
use dana::check::{
    check_module, check_module_with_lock, check_resolved, parse_policy, resolve_path,
};
use dana::core::bigint::BigInt;
use dana::core::syntax::{
    AggKind, AggOp, ColSpec, Expr, FunDecl, FunKind, HostOp, JoinKind, JoinOn, LTy, Literal,
    PrimOp, Program, RowLit, ScalarTy, SortDir, TableTy, TagSet, Ty, WindowFn, WindowItem,
};
use dana::db::schema_lock::parse_schema_lock;
use dana::db::{SqlDialect, SqlParam, open_connection};
use dana::formats::crypto::hmac_sha256_pseudonym_versioned;
use dana::formats::infer::read_csv_file_untyped;
use dana::kernel::KernelConfig;
use dana::kernel::dag::KernelEngine;
use dana::kernel::dag::KernelErr;
use dana::kernel::export::{ExportFormat, export_notebook};
use dana::oracle::value::{TableRow, TableVal, Val};
use dana::oracle::{World, run_program};
use dana::plan::{explain_exec_plan_with_pushdown, optimize_exec_plan};
use dana::runtime::ir::{
    ExecAggItem, ExecAggOp, ExecExpr, ExecPlan, ExecPrimOp, ExecProgram, ExecRowExpr,
};
use dana::runtime::{
    EvalProgramResult, RunConfig, RunResult, eval_exec_entry, run_exec_program, run_program_tests,
};
use dana::stats::profile::{profile_table, render_profile_terminal};
use dana::syntax::parse_module;
use dana::vm::{
    VmConfig, eval_exec_entry_vm, run_core_program_vm, run_exec_program_vm, run_program_tests_vm,
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> TestResult<Self> {
        let path = std::env::temp_dir().join(format!(
            "dana_wave0_{prefix}_{}_{}",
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

fn check_src(src: &str) -> TestResult<dana::check::CheckedProgram> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave0.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| format!("parse error: {d:?}"))?;
    check_module(fid, module, None, &sm).map_err(|ds| format!("check error: {ds:?}").into())
}

fn check_diags(src: &str) -> TestResult<Vec<dana::base::Diagnostic>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave0_negative.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| format!("parse error: {d:?}"))?;
    match check_module(fid, module, None, &sm) {
        Ok(_) => Err("expected type/privacy diagnostic, but checking succeeded".into()),
        Err(ds) => Ok(ds),
    }
}

fn check_src_with_policy(
    src: &str,
    policy_src: Option<&str>,
) -> Result<dana::check::CheckedProgram, Vec<dana::base::Diagnostic>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave0_policy.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| vec![d])?;
    let policy = match policy_src {
        Some(ps) => {
            let pfid = sm.add_file("dana.policy".to_string(), ps.to_string());
            Some(parse_policy(pfid, ps).map_err(|d| vec![d])?)
        }
        None => None,
    };
    check_module(fid, module, policy, &sm)
}

fn check_src_with_policy_lock(
    src: &str,
    lock: &dana::db::schema_lock::SchemaLock,
) -> Result<dana::check::CheckedProgram, Vec<dana::base::Diagnostic>> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("wave0_lock.dana", src.to_string());
    let module = parse_module(fid, src).map_err(|d| vec![d])?;
    check_module_with_lock(fid, module, None, &sm, Some(lock))
}

fn expect_diag(
    result: Result<dana::check::CheckedProgram, Vec<dana::base::Diagnostic>>,
    code: DiagCode,
) -> TestResult<Vec<dana::base::Diagnostic>> {
    match result {
        Ok(_) => Err(format!("expected {code:?}, but checking succeeded").into()),
        Err(ds) if ds.iter().any(|d| d.code() == code) => Ok(ds),
        Err(ds) => Err(format!("expected {code:?}, got {ds:?}").into()),
    }
}

fn assert_failed_with(res: &RunResult, needle: &str) -> TestResult {
    match res {
        RunResult::Failed { message, .. } if message.contains(needle) => Ok(()),
        other => Err(format!("expected failure containing `{needle}`, got {other:?}").into()),
    }
}

fn run_both(prog: &dana::runtime::ExecProgram, cfg: &RunConfig) -> (RunResult, RunResult) {
    (
        run_exec_program(prog, cfg),
        run_exec_program_vm(prog, cfg, &VmConfig::default()),
    )
}

const PSEUDO_SRC: &str = r#"
module Wave0Pseudo

schema Row
  id: Text [pii]
end

fn main(k: Secret("wave_key"), console: Console) : Int
  rows = table
    | id      |
    | "alice" |
  end
  out = rows |> pseudonymize(.id, key: k)
  console.print(out.first!.id)
  0
end
"#;

#[test]
fn wave0_missing_secret_fails_closed_in_oracle_and_vm() -> TestResult {
    let checked = check_src(PSEUDO_SRC)?;
    let cfg = RunConfig::default();
    let (oracle, vm) = run_both(&checked.exec, &cfg);
    for res in [&oracle, &vm] {
        assert_failed_with(res, "missing required Secret(\"wave_key\")")?;
        assert_failed_with(res, "--secret-file wave_key=PATH")?;
    }

    let http_src = r#"
module Wave0HttpSecret

fn main(api: LocalHttpAllow("127.0.0.1:9"), tok: Secret("missing_tok")) : Int
  _ = try api.get_json("/health", headers: {"Authorization": "Bearer #{tok}"})
  0
end
"#;
    let checked_http = check_src(http_src)?;
    let (oracle, vm) = run_both(&checked_http.exec, &RunConfig::default());
    for res in [&oracle, &vm] {
        assert_failed_with(res, "missing required Secret(\"missing_tok\")")?;
    }
    Ok(())
}

#[test]
fn wave0_empty_and_short_real_keys_fail_closed_but_fake_keys_work() -> TestResult {
    let checked = check_src(PSEUDO_SRC)?;
    for (label, key, needle) in [
        ("empty", "", "must not be empty"),
        ("short", "too-short", "16-byte minimum"),
    ] {
        let cfg = RunConfig {
            secret_bindings: HashMap::from([("wave_key".to_string(), key.to_string())]),
            ..RunConfig::default()
        };
        let (oracle, vm) = run_both(&checked.exec, &cfg);
        for res in [&oracle, &vm] {
            assert_failed_with(res, needle).map_err(|e| format!("{label} key case failed: {e}"))?;
        }
    }

    let fake_src = r#"
module Wave0FakeSecret
use Secret

schema Row
  id: Text [pii]
end

fn prep(k: Secret("fake_key"))
  table
    | id      |
    | "alice" |
  end
  |> pseudonymize(.id, key: k)
end

test "short fake keys remain usable offline"
  out = prep(Secret.fake("k"))
  assert out.count() == 1
  assert out.first!.id != "alice"
end
"#;
    let fake_checked = check_src(fake_src)?;
    let oracle = run_program_tests(&fake_checked.exec, None, &RunConfig::default());
    let vm = run_program_tests_vm(
        &fake_checked.exec,
        None,
        &RunConfig::default(),
        &VmConfig::default(),
    );
    assert!(
        oracle.iter().all(|o| o.passed) && !oracle.is_empty(),
        "oracle fake-secret test failed: {oracle:?}"
    );
    assert!(
        vm.iter().all(|o| o.passed) && !vm.is_empty(),
        "vm fake-secret test failed: {vm:?}"
    );
    Ok(())
}

#[test]
fn wave0_versioned_and_prefixed_keys_produce_ps_v2_tokens() -> TestResult {
    let src = r#"
module Wave0Versioned

schema Row
  id: Text [pii]
end

fn emit(k: Secret("wave_key"), console: Console) : Int
  rows = table
    | id      |
    | "alice" |
  end
  plain = rows |> pseudonymize(.id, key: k)
  explicit = rows |> pseudonymize(.id, key: k, version: "v2")
  console.print("PLAIN=#{plain.first!.id}")
  console.print("EXPLICIT=#{explicit.first!.id}")
  0
end

fn main(k: Secret("wave_key"), console: Console) : Int
  emit(k, console)
end
"#;
    let checked = check_src(src)?;
    let raw_key = "abcdefghijklmnop";
    let cfg = RunConfig {
        secret_bindings: HashMap::from([("wave_key".to_string(), raw_key.to_string())]),
        ..RunConfig::default()
    };
    let (oracle, vm) = run_both(&checked.exec, &cfg);
    let val = Val::Text("alice".to_string());
    let expected_plain = hmac_sha256_pseudonym_versioned(raw_key.as_bytes(), &val, None);
    let expected_v2 = hmac_sha256_pseudonym_versioned(raw_key.as_bytes(), &val, Some("v2"));
    assert!(expected_plain.starts_with("ps_") && !expected_plain.starts_with("ps_v2_"));
    assert!(expected_v2.starts_with("ps_v2_"));
    for res in [&oracle, &vm] {
        let RunResult::Ok { stdout, .. } = res else {
            return Err(format!("versioned run failed: {res:?}").into());
        };
        assert_eq!(
            stdout,
            &vec![
                format!("PLAIN={expected_plain}"),
                format!("EXPLICIT={expected_v2}")
            ]
        );
    }

    let prefixed_key = format!("v2:{raw_key}");
    let cfg = RunConfig {
        secret_bindings: HashMap::from([("wave_key".to_string(), prefixed_key.clone())]),
        ..RunConfig::default()
    };
    let (oracle, vm) = run_both(&checked.exec, &cfg);
    let expected_prefix_v2 = hmac_sha256_pseudonym_versioned(prefixed_key.as_bytes(), &val, None);
    assert!(expected_prefix_v2.starts_with("ps_v2_"));
    for res in [&oracle, &vm] {
        let RunResult::Ok { stdout, .. } = res else {
            return Err(format!("prefixed run failed: {res:?}").into());
        };
        assert_eq!(
            stdout,
            &vec![
                format!("PLAIN={expected_prefix_v2}"),
                format!("EXPLICIT={expected_v2}")
            ]
        );
    }
    Ok(())
}

#[test]
fn wave0_clears_custom_tags_and_rejects_secret_clearance() -> TestResult {
    let src = r#"
module Wave0Clears

tag custom_id

schema Row
  id: Text [pii, custom_id]
end

fn prep(rows: Table(Row), k: Secret("wave_key"))
  rows |> pseudonymize(.id, key: k, clears: [pii, "custom_id"])
end

fn main(k: Secret("wave_key")) : Int
  0
end
"#;
    let checked = check_src(src)?;
    let f = checked
        .exec
        .find_fun("prep")
        .ok_or("missing lowered prep function")?;
    let Ty::Table(tt) = &f.ret.ty else {
        return Err(format!("prep did not return a table: {:?}", f.ret.ty).into());
    };
    let col = tt.find_col("id").ok_or("missing id column")?;
    assert!(!col.tags.contains("pii"));
    assert!(!col.tags.contains("custom_id"));
    assert!(
        checked.exec.try_to_core_program().is_ok(),
        "Core IR v1.0 must verify custom clears on pseudonymize"
    );

    let default_src = r#"
module Wave0DefaultClears

schema Row
  id: Text [pii]
end

fn prep(rows: Table(Row), k: Secret("wave_key"))
  rows |> pseudonymize(.id, key: k)
end

fn main(k: Secret("wave_key")) : Int
  0
end
"#;
    let default_checked = check_src(default_src)?;
    assert!(
        default_checked.exec.try_to_core_program().is_ok(),
        "default pii clearance must preserve Core IR v0.1 lowering"
    );

    let bad_src = r#"
module Wave0ClearsSecret

schema Row
  id: Text [pii]
end

fn prep(rows: Table(Row), k: Secret("wave_key"))
  rows |> pseudonymize(.id, key: k, clears: [secret])
end

fn main(k: Secret("wave_key")) : Int
  0
end
"#;
    let diags = check_diags(bad_src)?;
    assert!(
        diags.iter().any(|d| d.code() == DiagCode::PrivacyError),
        "expected PrivacyError for clears: [secret], got {diags:?}"
    );
    Ok(())
}

#[test]
fn wave0_cli_secret_file_and_missing_secret_preflight() -> TestResult {
    let tmp = TempDir::new("cli")?;
    let app = tmp.path.join("app.dana");
    let secret = tmp.path.join("secret.txt");
    let src = r#"
module Wave0Cli

schema Row
  id: Text [pii]
end

fn main(k: Secret("cli_key"), out: WriteFiles("out/", allows: [pii])) : Int
  rows = table
    | id      |
    | "alice" |
  end
  pseudo = rows |> pseudonymize(.id, key: k)
  try out.write_csv("tokens.csv", pseudo)
  0
end
"#;
    fs::write(&app, src)?;
    fs::write(&secret, "cli-hmac-key-16+\r\n")?;

    let ok = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(&tmp.path)
        .env_remove("CLI_KEY")
        .args([
            "run",
            "--secret-file=cli_key=secret.txt",
            "--allow-export",
            "pii",
            "app.dana",
        ])
        .output()?;
    assert!(
        ok.status.success(),
        "dana run --secret-file failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    let csv = fs::read_to_string(tmp.path.join("out/tokens.csv"))?;
    assert!(csv.contains("ps_"), "unexpected CSV output:\n{csv}");
    assert!(!csv.contains("alice"), "raw identifier leaked:\n{csv}");

    let missing_tmp = TempDir::new("cli_missing")?;
    let missing_app = missing_tmp.path.join("app.dana");
    fs::write(&missing_app, src)?;
    let missing = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(&missing_tmp.path)
        .env_remove("CLI_KEY")
        .args(["run", "--allow-export", "pii", "app.dana"])
        .output()?;
    assert_eq!(missing.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&missing.stderr);
    assert!(
        stderr.contains("missing required Secret(\"cli_key\")")
            && stderr.contains("--secret-file cli_key=PATH"),
        "unexpected missing-secret stderr:\n{stderr}"
    );
    assert!(
        !missing_tmp.path.join("out/tokens.csv").exists(),
        "missing secret preflight allowed a file side effect"
    );
    Ok(())
}

#[test]
fn wave02_suppress_small_cells_row_tags_tags_and_group_args() -> TestResult {
    let row_tag_bypass = r#"
module Wave02RowTagBypass

schema S
  sid: Int [pii]
  yr: Int [ferpa]
end

fn main(t: Table(S)) : Int
  _ = t
    |> where(.sid == 1)
    |> drop(.sid)
    |> suppress_small_cells(by: [.yr], min: 2)
  0
end
"#;
    let ds = expect_diag(
        check_src_with_policy(row_tag_bypass, None),
        DiagCode::PrivacyError,
    )?;
    assert!(
        ds.iter().any(|d| d.message().contains("row-level")),
        "expected row_tags privacy diagnostic, got {ds:?}"
    );

    let clear_src = r#"
module Wave02ClearCustomTags

schema S
  yr: Int [health]
  program: Text [financial]
  note: Text [ferpa]
end

fn prep(t: Table(S))
  t |> suppress_small_cells(by: [.yr, .program], min: 2)
end

fn main() : Int
  0
end
"#;
    let checked = check_src_with_policy(clear_src, None)
        .map_err(|ds| format!("custom-tag suppress source failed: {ds:?}"))?;
    let f = checked.exec.find_fun("prep").ok_or("missing prep")?;
    let Ty::Table(tt) = &f.ret.ty else {
        return Err("prep did not return a table".into());
    };
    for (name, tag) in [("yr", "health"), ("program", "financial")] {
        let col = tt.find_col(name).ok_or("missing output column")?;
        assert!(
            !col.tags.contains(tag),
            "{name} retained {tag}: {:?}",
            col.tags.elems()
        );
    }
    assert!(
        tt.find_col("note")
            .ok_or("missing note")?
            .tags
            .contains("ferpa")
    );

    for (label, suffix) in [
        ("unknown", "wat: 1"),
        ("malformed_distinct", "distinct_by: \"yr\""),
        ("duplicate", "min: 5, min: 5"),
    ] {
        let src = format!(
            r#"module Wave02SuppressArgs{label}
schema S
  yr: Int
end
fn main(t: Table(S)) : Int
  _ = t
    |> group_by(.yr)
    |> summarize(n: count())
    |> suppress_small_groups({suffix})
  0
end
"#
        );
        expect_diag(check_src_with_policy(&src, None), DiagCode::TypeError)
            .map_err(|e| format!("{label}: {e}"))?;
    }
    Ok(())
}

#[test]
fn wave02_policy_public_sinks_forbids_and_ancestor_discovery() -> TestResult {
    let export_src = r#"
module Wave02PolicyExport
fn main(out: WriteFiles("safe/")) : Int
  0
end
"#;
    expect_diag(
        check_src_with_policy(
            export_src,
            Some("version 1\nallow export \"other/\" tags [pii]\n"),
        ),
        DiagCode::PrivacyError,
    )
    .or_else(|_| {
        expect_diag(
            check_src_with_policy(
                export_src,
                Some("version 1\nallow export \"other/\" tags [pii]\n"),
            ),
            DiagCode::PolicyError,
        )
    })?;

    check_src_with_policy(
        export_src,
        Some("version 1\nallow export \"safe/\" tags [pii]\n"),
    )
    .map_err(|ds| format!("matching export rule must allow public-only WriteFiles: {ds:?}"))?;

    check_src_with_policy(
        export_src,
        Some("version 1\nallow export \"safe/\" tags []\n"),
    )
    .map_err(|ds| format!("explicit public export rule must allow public WriteFiles: {ds:?}"))?;

    let traversal_src = r#"
module Wave02PolicyTraversal
fn main(out: WriteFiles("/etc/")) : Int
  0
end
"#;
    assert!(
        check_src_with_policy(traversal_src, Some("version 1\n")).is_err(),
        "absolute WriteFiles root must be rejected under dana.policy"
    );

    for (directive, ty) in [
        ("forbid raw_sql", "RawReadDB(Catalog)"),
        ("forbid https", "HttpsAllow(\"example.com\")"),
        ("forbid write_files", "WriteFiles(\"out/\")"),
        ("forbid secret", "Secret(\"api_key\")"),
    ] {
        let src = format!("module Wave02Forbid\nfn main(cap: {ty}) : Int\n  0\nend\n");
        assert!(
            check_src_with_policy(&src, Some(&format!("version 1\n{directive}\n"))).is_err(),
            "{directive} did not reject {ty}"
        );
    }

    let tmp = TempDir::new("policy_ancestor")?;
    fs::create_dir(tmp.path.join(".git"))?;
    fs::create_dir_all(tmp.path.join("nested/deeper"))?;
    fs::write(tmp.path.join("dana.policy"), "version 1\nforbid secret\n")?;
    fs::write(
        tmp.path.join("nested/deeper/app.dana"),
        "module AncestorPolicy\nfn main(k: Secret(\"api_key\")) : Int\n  0\nend\n",
    )?;
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .arg("check")
        .arg(tmp.path.join("nested/deeper/app.dana"))
        .output()?;
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("forbids Secret") || stderr.contains("forbid secret"),
        "ancestor policy was not enforced:\n{stderr}"
    );
    Ok(())
}

#[test]
fn wave02_schema_lock_write_row_tags_and_raw_sql_laundering() -> TestResult {
    let lock = parse_schema_lock(
        r#"version 1

db Seminary dialect sqlite
  table "students"
    col id: Int pk
    col program: Text
    col email: Text tags [pii]
  end
end
"#,
    )?;

    let row_tags_src = r#"
module Wave02UpsertRowTags

schema Src
  id: Int
  sid: Int [pii]
  program: Text
end

fn sync(rows: Table(Src), w: WriteTable(Seminary, "students", allows: [pii])) : Int
  filtered = rows
    |> where(.sid == 1)
    |> drop(.sid)
  _ = try w.upsert(filtered, key: .id)
  0
end
"#;
    expect_diag(
        check_src_with_policy_lock(row_tags_src, &lock),
        DiagCode::PrivacyError,
    )?;

    let raw_launder_src = r#"
module Wave02RawSqlLaundering

schema OutRow
  email: Text
end

fn main(raw: RawReadDB(Seminary)) : Int
  _ = try raw.raw_sql("SELECT email FROM students", as: OutRow)
  0
end
"#;
    let ds = expect_diag(
        check_src_with_policy_lock(raw_launder_src, &lock),
        DiagCode::PrivacyError,
    )?;
    assert!(
        ds.iter()
            .any(|d| d.message().contains("schema.lock") || d.message().contains("locked table")),
        "expected schema.lock laundering diagnostic, got {ds:?}"
    );
    Ok(())
}

#[test]
fn wave02_raw_sqlite_readonly_and_dry_run() -> TestResult {
    let mut conn = open_connection("sqlite::memory:")?;
    conn.execute("CREATE TABLE items (name TEXT NOT NULL)", &[])?;
    conn.execute(
        "INSERT INTO items VALUES (?)",
        &[dana::db::SqlParam::Text("clean".to_string())],
    )?;
    let schema = TableTy {
        cols: vec![ColSpec {
            name: "name".to_string(),
            ty: ScalarTy::Text,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        }],
        ..TableTy::default()
    };
    let err = conn
        .query_batches_readonly(
            "INSERT INTO items VALUES ('evil') RETURNING name",
            &[],
            &schema,
            16,
        )
        .expect_err("INSERT RETURNING must fail under SQLite query_only");
    assert!(
        err.to_string().contains("read-only") || err.to_string().contains("readonly"),
        "unexpected mutation error: {err}"
    );
    let drop_err = conn
        .query_batches_readonly("DROP TABLE items", &[], &TableTy::default(), 16)
        .expect_err("DROP TABLE must fail under SQLite query_only");
    assert!(
        drop_err.to_string().contains("read-only") || drop_err.to_string().contains("readonly"),
        "unexpected DROP error: {drop_err}"
    );
    let vt = conn.query_batches_readonly("SELECT name FROM items", &[], &schema, 16)?;
    assert_eq!(vt.total_rows(), 1);

    let tmp = TempDir::new("rawsql_dry")?;
    let db_path = tmp.path.join("dry.db");
    let uri = format!("sqlite://{}", db_path.display());
    let mut setup = open_connection(&uri)?;
    setup.execute("CREATE TABLE items (name TEXT NOT NULL)", &[])?;
    setup.execute(
        "INSERT INTO items VALUES (?)",
        &[dana::db::SqlParam::Text("clean".to_string())],
    )?;
    drop(setup);
    let script = tmp.path.join("query.dana");
    fs::write(
        &script,
        r#"module Wave02RawDry
schema Item
  name: Text
end
fn main(raw: RawReadDB(Catalog), console: Console) : Int
  rows = try raw.raw_sql("SELECT name FROM items", as: Item)
  console.print("n=#{rows.count()}")
  0
end
"#,
    )?;
    let db_arg = format!("Catalog={uri}");
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .args(["dry-run", "--db", &db_arg])
        .arg(&script)
        .output()?;
    assert!(
        out.status.success(),
        "dry-run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("[DRY-RUN] RawReadDB(Catalog).raw_sql: read-only query (1 rows)"),
        "missing read-only dry-run line:\n{stdout}"
    );

    let columnar_src = r#"module Wave02RawColumnar
schema Item
  name: Text
end
fn main(raw: RawReadDB(Catalog)) : Table(Item)
  try raw.raw_sql("SELECT name FROM items", as: Item)
end
"#;
    let checked = check_src(columnar_src)?;
    let mut cfg = RunConfig::default();
    cfg.db_bindings.insert("Catalog".to_string(), uri.clone());
    for (label, result) in [
        ("oracle", eval_exec_entry(&checked.exec, "main", &[], &cfg)),
        (
            "vm",
            eval_exec_entry_vm(&checked.exec, "main", &[], &cfg, &VmConfig::default()),
        ),
    ] {
        let EvalProgramResult::Ok { val, .. } = result else {
            return Err(format!("{label} raw_sql entry failed: {result:?}").into());
        };
        assert!(
            matches!(val.as_ref(), Val::Columnar(_)),
            "{label} raw_sql must return Val::Columnar, got {val:?}"
        );
    }
    Ok(())
}

#[test]
fn wave02_untyped_preserves_pii_and_profile_redacts_cardinality() -> TestResult {
    let tmp = TempDir::new("untyped_pii")?;
    let csv = tmp.path.join("people.csv");
    fs::write(&csv, "email,score\na@example.com,10\nb@example.com,\n")?;
    let (_inferred, table) = read_csv_file_untyped(&csv, "People", None)?;
    let email = table
        .cols
        .iter()
        .find(|c| c.name == "email")
        .ok_or("missing email col")?;
    assert!(email.tags.contains("pii"));

    let prof = profile_table(&table, &TagSet::empty(), &[]);
    let email_prof = prof
        .cols
        .iter()
        .find(|c| c.col_name == "email")
        .ok_or("missing email profile")?;
    assert_eq!(email_prof.null_count, None);
    assert_eq!(email_prof.distinct_count, None);
    assert_eq!(email_prof.null_pct, None);
    let score_prof = prof
        .cols
        .iter()
        .find(|c| c.col_name == "score")
        .ok_or("missing score profile")?;
    assert_eq!(score_prof.null_count, Some(1));
    assert_eq!(score_prof.distinct_count, Some(1));
    let rendered = render_profile_terminal(&prof);
    assert!(rendered.contains("[REDACTED]"), "{rendered}");
    Ok(())
}

#[test]
fn wave02_kernel_enforces_modb_and_export_policy() -> TestResult {
    let tmp = TempDir::new("kernel_policy")?;
    let mut sm = SourceMap::new();
    let pol_src = "version 1\nforbid local_http\nallow export \"allowed/\" tags []\n";
    let pfid = sm.add_file("dana.policy".to_string(), pol_src.to_string());
    let pol = parse_policy(pfid, pol_src).map_err(|d| format!("{d:?}"))?;
    let mut engine = KernelEngine::new(KernelConfig {
        work_dir: tmp.path.clone(),
        policy: Some(pol),
        ..KernelConfig::default()
    })
    .map_err(|e| format!("kernel init: {e}"))?;

    let err = engine
        .attach_source("m", "modb", "127.0.0.1:1", None, None, &[])
        .expect_err("forbid local_http must reject modb before connecting");
    assert!(
        matches!(err, KernelErr::Forbidden(_)),
        "expected forbidden modb error, got {err:?}"
    );

    let export_err = export_notebook(
        &engine,
        ExportFormat::Markdown,
        Some("Wave02Kernel"),
        Some("blocked.md"),
    )
    .expect_err("non-empty export allowlist must reject public sink outside it");
    assert!(
        matches!(export_err, KernelErr::Forbidden(_)),
        "expected forbidden export error, got {export_err:?}"
    );
    assert!(!tmp.path.join("blocked.md").exists());
    Ok(())
}

#[test]
fn wave02_declassify_approve_audits_and_policy_forbids() -> TestResult {
    let src = r#"
module Wave02Declassify

schema Row
  id: Text [pii]
end

fn main(dec: Declassify(allows: [pii]), console: Console) : Int
  rows = table
    | id      |
    | "alice" |
  end
  cleared = dec.approve(rows, reason: "registrar-approved test")
  console.print_table(cleared)
  0
end
"#;
    let checked = check_src(src)?;
    let cfg = RunConfig::default();
    let (oracle, vm) = run_both(&checked.exec, &cfg);
    for res in [&oracle, &vm] {
        let RunResult::Ok { stdout, stderr, .. } = res else {
            return Err(format!("declassify run failed: {res:?}").into());
        };
        assert!(
            stdout.iter().any(|line| line.contains("alice")),
            "runtime table tags were not stripped:\n{stdout:?}"
        );
        assert!(
            stderr.iter().any(|line| line
                .contains("[AUDIT:declassify tags=[pii] reason=\"registrar-approved test\"")),
            "missing declassify audit stderr:\n{stderr:?}"
        );
    }

    expect_diag(
        check_src_with_policy(src, Some("version 1\nforbid manual_declassify\n")),
        DiagCode::PrivacyError,
    )
    .or_else(|_| {
        expect_diag(
            check_src_with_policy(src, Some("version 1\nforbid manual_declassify\n")),
            DiagCode::PolicyError,
        )
    })?;
    Ok(())
}

#[test]
fn wave03_case_exhaustiveness_and_cross_arm_type_errors() -> TestResult {
    let missing_error = r#"
module Wave03CaseMissingError

fn pick(r: Result(Int, Text)) : Int
  case r
    Ok(x): x
  end
end

fn main() : Int
  0
end
"#;
    expect_diag(
        check_src_with_policy(missing_error, None),
        DiagCode::ExhaustivenessError,
    )?;

    let mismatch = r#"
module Wave03CaseMismatch

fn pick(r: Result(Int, Text)) : Int
  case r
    Ok(x): x
    Error(e): "bad"
  end
end

fn main() : Int
  0
end
"#;
    expect_diag(check_src_with_policy(mismatch, None), DiagCode::TypeError)?;

    let missing_wildcard = r#"
module Wave03CaseMissingWildcard

fn pick(x: Int) : Int
  case x
    1: 10
    2: 20
  end
end

fn main() : Int
  0
end
"#;
    expect_diag(
        check_src_with_policy(missing_wildcard, None),
        DiagCode::ExhaustivenessError,
    )?;

    let symmetric_option = r#"
module Wave03CaseOptionUnify

fn pick(flag: Bool) : Int?
  case flag
    true: 1
    false: none
  end
end

fn main() : Int
  0
end
"#;
    check_src(symmetric_option)?;
    Ok(())
}

#[test]
fn wave03_nested_case_patterns_match_in_oracle_and_vm() -> TestResult {
    let src = r##"
module Wave03NestedCase

fn main(console: Console) : Int
  v = case (1, "x")
    (a, b): a
  end
  console.print("#{v}")
  w = case [1, 2]
    [2, x]: 99
    [1, x]: x
    _: 0
  end
  console.print("#{w}")
  z = case Some((3, 4))
    Some((9, y)): 99
    Some((a, b)): a + b
    None: 0
  end
  console.print("#{z}")
  n = case -5
    -5: 50
    _: 0
  end
  console.print("#{n}")
  a = case :ready
    :ready: 60
    _: 0
  end
  console.print("#{a}")
  0
end
"##;
    let checked = check_src(src)?;
    let (oracle, vm) = run_both(&checked.exec, &RunConfig::default());
    let RunResult::Ok {
        stdout: oracle_out, ..
    } = oracle
    else {
        return Err(format!("oracle nested case failed: {oracle:?}").into());
    };
    let RunResult::Ok { stdout: vm_out, .. } = vm else {
        return Err(format!("vm nested case failed: {vm:?}").into());
    };
    assert_eq!(oracle_out, vec!["1", "2", "7", "50", "60"]);
    assert_eq!(vm_out, oracle_out);
    Ok(())
}

#[test]
fn wave03_binop_is_variants_and_types_in_oracle_and_vm() -> TestResult {
    let src = r#"
module Wave03Is

fn main(console: Console) : Int
  x = Some(3)
  if x is Some
    console.print("some")
  end
  if x is None
    console.print("bad-none")
  end
  r = Ok(2)
  if r is Ok
    console.print("ok")
  end
  if r is Error
    console.print("bad-error")
  end
  if 3 is Int
    console.print("int")
  end
  if (3 is Text) == false
    console.print("not-text")
  end
  0
end
"#;
    let checked = check_src(src)?;
    let (oracle, vm) = run_both(&checked.exec, &RunConfig::default());
    let RunResult::Ok {
        stdout: oracle_out, ..
    } = oracle
    else {
        return Err(format!("oracle is test failed: {oracle:?}").into());
    };
    let RunResult::Ok { stdout: vm_out, .. } = vm else {
        return Err(format!("vm is test failed: {vm:?}").into());
    };
    assert_eq!(oracle_out, vec!["some", "ok", "int", "not-text"]);
    assert_eq!(vm_out, oracle_out);

    let bad = r#"
module Wave03BadIs

fn main() : Int
  if 1 is Whatever
    1
  else
    0
  end
end
"#;
    expect_diag(check_src_with_policy(bad, None), DiagCode::TypeError)?;
    Ok(())
}

#[test]
fn wave03_operator_and_row_expression_type_validation() -> TestResult {
    for (name, expr) in [
        ("mod_text", "_ = \"a\" % 2"),
        ("bad_compare", "_ = true < \"x\""),
    ] {
        let src = format!("module Wave03{name}\n\nfn main() : Int\n  {expr}\n  0\nend\n");
        expect_diag(check_src_with_policy(&src, None), DiagCode::TypeError)?;
    }

    let bad_row_arith = r#"
module Wave03BadRowArith

fn main() : Int
  rows = table
    | name  |
    | "ann" |
  end
  _ = rows |> derive(out: .name + 1)
  0
end
"#;
    expect_diag(
        check_src_with_policy(bad_row_arith, None),
        DiagCode::TypeError,
    )?;

    let bad_udf = r#"
module Wave03BadRowUdf

fn bump(x: Int) : Int
  x + 1
end

fn main() : Int
  rows = table
    | name  |
    | "ann" |
  end
  _ = rows |> derive(out: bump(.name))
  0
end
"#;
    expect_diag(check_src_with_policy(bad_udf, None), DiagCode::TypeError)?;
    Ok(())
}

#[test]
fn wave03_timestamp_duration_in_list_oracle_and_vm() -> TestResult {
    let src = r##"
module Wave03InList

fn main(console: Console) : Int
  rows = table
    | ts                   | dur       |
    | 2024-01-01T00:00:00Z | 5.seconds |
    | 2024-01-02T00:00:00Z | 6.seconds |
  end
  out = rows |> derive(hit: .ts.in?([2024-01-01T00:00:00Z]), dhit: .dur.in?([5.seconds]))
  console.print("#{out.count()}")
  console.print("#{out.first!.hit}")
  console.print("#{out.first!.dhit}")
  0
end
"##;
    let checked = check_src(src)?;
    let (oracle, vm) = run_both(&checked.exec, &RunConfig::default());
    let RunResult::Ok {
        stdout: oracle_out, ..
    } = oracle
    else {
        return Err(format!("oracle timestamp/duration in test failed: {oracle:?}").into());
    };
    let RunResult::Ok { stdout: vm_out, .. } = vm else {
        return Err(format!("vm timestamp/duration in test failed: {vm:?}").into());
    };
    assert_eq!(oracle_out, vec!["2", "true", "true"]);
    assert_eq!(vm_out, oracle_out);
    Ok(())
}

fn write_module(dir: &std::path::Path, file: &str, src: &str) -> TestResult {
    fs::write(dir.join(file), src)?;
    Ok(())
}

fn check_path(
    path: &std::path::Path,
) -> Result<dana::check::CheckedProgram, Vec<dana::base::Diagnostic>> {
    let mut sm = SourceMap::new();
    let resolved = resolve_path(path, None, &mut sm)?;
    check_resolved(&resolved, &sm)
}

#[test]
fn wave03_duplicate_private_helpers_are_module_scoped() -> TestResult {
    let tmp = TempDir::new("module_scope")?;
    write_module(
        &tmp.path,
        "mod-a.dana",
        r#"module ModA
expose run

fn helper() : Int
  1
end

fn run() : Int
  helper()
end
"#,
    )?;
    write_module(
        &tmp.path,
        "mod-b.dana",
        r#"module ModB
expose run

fn helper() : Int
  2
end

fn run() : Int
  helper()
end
"#,
    )?;
    write_module(
        &tmp.path,
        "main.dana",
        r##"module Main
use ModA
use ModB

fn main(console: Console) : Int
  console.print("#{ModA.run()}")
  console.print("#{ModB.run()}")
  0
end
"##,
    )?;
    let checked = check_path(&tmp.path.join("main.dana")).map_err(|ds| format!("{ds:?}"))?;
    let (oracle, vm) = run_both(&checked.exec, &RunConfig::default());
    let RunResult::Ok {
        stdout: oracle_out, ..
    } = oracle
    else {
        return Err(format!("oracle module scope run failed: {oracle:?}").into());
    };
    let RunResult::Ok { stdout: vm_out, .. } = vm else {
        return Err(format!("vm module scope run failed: {vm:?}").into());
    };
    assert_eq!(oracle_out, vec!["1", "2"]);
    assert_eq!(vm_out, oracle_out);
    Ok(())
}

#[test]
fn wave03_unexposed_values_are_rejected_qualified_and_unqualified() -> TestResult {
    let tmp = TempDir::new("module_private")?;
    write_module(
        &tmp.path,
        "mod-a.dana",
        r#"module ModA
expose pub_a, pub_c

fn pub_a() : Int
  1
end

fn private_fn() : Int
  2
end

const pub_c = 10
const priv_c = 20
"#,
    )?;
    for (name, body) in [
        ("qualified_fn", "  _ = ModA.private_fn()"),
        ("unqualified_fn", "  _ = private_fn()"),
        ("qualified_const", "  _ = ModA.priv_c"),
        ("unqualified_const", "  _ = priv_c"),
    ] {
        write_module(
            &tmp.path,
            "main.dana",
            &format!("module Main\nuse ModA\n\nfn main() : Int\n{body}\n  0\nend\n"),
        )?;
        expect_diag(
            check_path(&tmp.path.join("main.dana")),
            DiagCode::ResolveError,
        )
        .map_err(|e| format!("{name}: {e}"))?;
    }
    Ok(())
}

#[test]
fn wave03_selective_use_items_are_enforced() -> TestResult {
    let tmp = TempDir::new("module_selective")?;
    write_module(
        &tmp.path,
        "mod-a.dana",
        r#"module ModA
expose pub_a, pub_b

fn pub_a() : Int
  1
end

fn pub_b() : Int
  2
end

fn private_fn() : Int
  3
end
"#,
    )?;
    write_module(
        &tmp.path,
        "main.dana",
        r##"module Main
use ModA { pub_a }

fn main(console: Console) : Int
  console.print("#{pub_a()}")
  0
end
"##,
    )?;
    let checked = check_path(&tmp.path.join("main.dana")).map_err(|ds| format!("{ds:?}"))?;
    let (oracle, vm) = run_both(&checked.exec, &RunConfig::default());
    for res in [&oracle, &vm] {
        let RunResult::Ok { stdout, .. } = res else {
            return Err(format!("selective use run failed: {res:?}").into());
        };
        assert_eq!(stdout, &vec!["1".to_string()]);
    }

    write_module(
        &tmp.path,
        "main.dana",
        r##"module Main
use ModA { pub_a }

fn main() : Int
  _ = pub_b()
  0
end
"##,
    )?;
    expect_diag(
        check_path(&tmp.path.join("main.dana")),
        DiagCode::ResolveError,
    )?;

    write_module(
        &tmp.path,
        "main.dana",
        r#"module Main
use ModA { private_fn }

fn main() : Int
  0
end
"#,
    )?;
    expect_diag(
        check_path(&tmp.path.join("main.dana")),
        DiagCode::ResolveError,
    )?;
    Ok(())
}

#[test]
fn wave03_expose_type_vs_typeall_controls_enum_constructors() -> TestResult {
    let tmp = TempDir::new("module_enum_expose")?;
    let root = r#"module Main
use ModC

fn takes(c: Color) : Int
  0
end

fn main() : Int
  takes(Red)
end
"#;
    write_module(
        &tmp.path,
        "mod-c.dana",
        r#"module ModC
expose Color

enum Color
  Red
  Blue
end
"#,
    )?;
    write_module(&tmp.path, "main.dana", root)?;
    expect_diag(
        check_path(&tmp.path.join("main.dana")),
        DiagCode::ResolveError,
    )?;

    write_module(
        &tmp.path,
        "mod-c.dana",
        r#"module ModC
expose Color(..)

enum Color
  Red
  Blue
end
"#,
    )?;
    check_path(&tmp.path.join("main.dana"))
        .map_err(|ds| format!("TypeAll expose failed: {ds:?}"))?;

    write_module(
        &tmp.path,
        "mod-c.dana",
        r#"module ModC
expose make

enum Hidden
  Red
end

fn make() : Int
  0
end
"#,
    )?;
    write_module(
        &tmp.path,
        "main.dana",
        r#"module Main
use ModC

fn takes(c: Hidden) : Int
  0
end

fn main() : Int
  0
end
"#,
    )?;
    expect_diag(
        check_path(&tmp.path.join("main.dana")),
        DiagCode::ResolveError,
    )?;
    Ok(())
}

fn wave04_col(name: &str, ty: ScalarTy) -> ColSpec {
    ColSpec {
        name: name.to_string(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    }
}

#[test]
#[expect(
    clippy::panic,
    reason = "test intentionally verifies worker panic propagation"
)]
fn wave04_parallel_map_propagates_worker_panics() {
    let items = vec![1usize, 2, 3, 4, 5, 6, 7, 8];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _: Result<Vec<usize>, String> =
            dana::vm::parallel::parallel_map_ref(&items, 10_000, 1, Some(2), |x| {
                if *x == 4 {
                    panic!("intentional wave04 worker panic");
                }
                Ok(*x)
            });
    }));
    let payload = result.expect_err("worker panic should propagate");
    let msg = payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("");
    assert!(msg.contains("intentional wave04 worker panic"));
}

#[test]
fn wave04_pg_copy_text_row_escaping() -> TestResult {
    let row = vec![
        Val::OptNone,
        Val::Text("a\tb\nc\\d".to_string()),
        Val::Text("\\N".to_string()),
        Val::Decimal(BigInt::from(12_345)),
        Val::Timestamp(BigInt::ZERO),
        Val::OptSome(Box::new(Val::Bytes(vec![0xDE, 0xAD, 0x00, 0xFF]))),
    ];
    let encoded = dana::db::postgres::encode_pg_copy_text_row(&row)?;
    let text = String::from_utf8(encoded)?;
    let fields: Vec<&str> = text.trim_end_matches('\n').split('\t').collect();
    assert_eq!(fields[0], "\\N");
    assert_eq!(fields[1], "a\\tb\\nc\\\\d");
    assert_eq!(fields[2], "\\\\N");
    assert!(fields[3].contains("12345") || fields[3].contains("0.000000000000012345"));
    assert!(fields[4].starts_with("1970-01-01T00:00:00"));
    assert_eq!(fields[5], "\\\\xdead00ff");
    Ok(())
}

#[test]
fn wave04_sqlite_bulk_upsert_chunked_diff_and_duplicates() -> TestResult {
    let tmp = TempDir::new("sqlite_bulk_upsert")?;
    let db_path = tmp.path.join("bulk.db");
    let uri = format!("sqlite://{}", db_path.display());
    let mut conn = open_connection(&uri)?;
    conn.execute(
        "CREATE TABLE items (id INTEGER PRIMARY KEY, val TEXT NOT NULL)",
        &[],
    )?;

    let cols = vec![
        wave04_col("id", ScalarTy::Int),
        wave04_col("val", ScalarTy::Text),
    ];
    let make_rows = |start: usize, end: usize, val_prefix: &str| {
        (start..end)
            .map(|i| TableRow {
                cells: vec![
                    Val::Int(BigInt::from(i as i64)),
                    Val::Text(format!("{val_prefix}{i}")),
                ],
                group_meta: None,
            })
            .collect::<Vec<_>>()
    };

    let initial = TableVal {
        cols: cols.clone(),
        rows: make_rows(0, 2_500, "a"),
    };
    let first_diff = conn.upsert_table("items", "id", &initial, false)?;
    assert_eq!(first_diff.inserted, 2_500);
    assert_eq!(first_diff.updated, 0);
    assert_eq!(first_diff.unchanged, 0);

    let mut rows = make_rows(0, 5_000, "a");
    rows[10].cells[1] = Val::Text("changed".to_string());
    rows.push(rows[20].clone());
    rows.push(TableRow {
        cells: vec![
            Val::Int(BigInt::from(20)),
            Val::Text("duplicate-last".to_string()),
        ],
        group_meta: None,
    });
    let incoming = TableVal { cols, rows };
    let dry = conn.upsert_table("items", "id", &incoming, true)?;
    assert_eq!(dry.inserted, 2_500);
    assert_eq!(dry.updated, 2);
    assert_eq!(dry.unchanged, 2_500);

    let live = conn.upsert_table("items", "id", &incoming, false)?;
    assert_eq!(live.inserted, 2_500);
    assert_eq!(live.updated, 2);
    assert_eq!(live.unchanged, 2_500);
    Ok(())
}

fn run_wave04_dana(args: &[String]) -> TestResult<(i32, String, String)> {
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .args(args)
        .output()?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    ))
}

fn run_wave04_vm_oracle(script: &std::path::Path, db_arg: &str) -> TestResult<(String, String)> {
    let script_s = script.to_string_lossy().into_owned();
    let vm_args = vec![
        "run".to_string(),
        "--db".to_string(),
        db_arg.to_string(),
        script_s.clone(),
    ];
    let oracle_args = vec![
        "run".to_string(),
        "--oracle".to_string(),
        "--db".to_string(),
        db_arg.to_string(),
        script_s,
    ];
    let (vm_code, vm_out, vm_err) = run_wave04_dana(&vm_args)?;
    let (oracle_code, oracle_out, oracle_err) = run_wave04_dana(&oracle_args)?;
    if vm_code != 0 {
        return Err(format!("VM run failed: {vm_err}\n{vm_out}").into());
    }
    if oracle_code != 0 {
        return Err(format!("oracle run failed: {oracle_err}\n{oracle_out}").into());
    }
    Ok((vm_out, oracle_out))
}

fn wave04_db_source(table: &str, cols: Vec<ColSpec>) -> ExecPlan {
    ExecPlan::SourceDB {
        cap: Box::new(ExecExpr::Var("db".to_string())),
        table_name: table.to_string(),
        schema: TableTy {
            cols,
            ..TableTy::default()
        },
    }
}

fn wave04_cmp(op: PrimOp, col: &str, n: i64) -> ExecRowExpr {
    ExecRowExpr::Prim {
        op: ExecPrimOp::Core(op),
        args: vec![
            ExecRowExpr::Col(col.to_string()),
            ExecRowExpr::Lit(Literal::int(n)),
        ],
    }
}

#[test]
fn wave04_join_filter_pushdown_and_sqlite_parity() -> TestResult {
    let left = wave04_db_source(
        "left_t",
        vec![
            wave04_col("id", ScalarTy::Int),
            wave04_col("a", ScalarTy::Int),
        ],
    );
    let right = wave04_db_source(
        "right_t",
        vec![
            wave04_col("id", ScalarTy::Int),
            wave04_col("b", ScalarTy::Int),
        ],
    );
    let join = ExecPlan::Join {
        kind: JoinKind::InnerMany,
        left: Box::new(left),
        right: Box::new(right),
        on: JoinOn::SameKeys(vec!["id".to_string()]),
        suffixes: None,
    };
    let prog = ExecProgram::default();

    let left_pred = wave04_cmp(PrimOp::Gt, "a", 0);
    let (optimized, stats) = optimize_exec_plan(
        &ExecPlan::Filter {
            input: Box::new(join.clone()),
            pred: left_pred,
        },
        &prog,
    );
    assert!(stats.predicates_pushed > 0);
    let ExecPlan::Join { left, right, .. } = &optimized else {
        return Err(format!("expected join after left pushdown, got {optimized:?}").into());
    };
    assert!(matches!(left.as_ref(), ExecPlan::Filter { .. }));
    assert!(!matches!(right.as_ref(), ExecPlan::Filter { .. }));

    let right_pred = wave04_cmp(PrimOp::Lt, "b", 100);
    let (optimized, stats) = optimize_exec_plan(
        &ExecPlan::Filter {
            input: Box::new(join.clone()),
            pred: right_pred,
        },
        &prog,
    );
    assert!(stats.predicates_pushed > 0);
    let ExecPlan::Join { left, right, .. } = &optimized else {
        return Err(format!("expected join after right pushdown, got {optimized:?}").into());
    };
    assert!(!matches!(left.as_ref(), ExecPlan::Filter { .. }));
    assert!(matches!(right.as_ref(), ExecPlan::Filter { .. }));

    let cross_pred = ExecRowExpr::Prim {
        op: ExecPrimOp::Core(PrimOp::Lt),
        args: vec![
            ExecRowExpr::Col("a".to_string()),
            ExecRowExpr::Col("b".to_string()),
        ],
    };
    let split_pred = ExecRowExpr::IfE {
        cond: Box::new(wave04_cmp(PrimOp::Gt, "a", 0)),
        then_br: Box::new(ExecRowExpr::IfE {
            cond: Box::new(wave04_cmp(PrimOp::Lt, "b", 100)),
            then_br: Box::new(cross_pred),
            else_br: Box::new(ExecRowExpr::Lit(Literal::Bool(false))),
        }),
        else_br: Box::new(ExecRowExpr::Lit(Literal::Bool(false))),
    };
    let (optimized, stats) = optimize_exec_plan(
        &ExecPlan::Filter {
            input: Box::new(join),
            pred: split_pred,
        },
        &prog,
    );
    assert!(stats.predicates_pushed >= 2);
    let ExecPlan::Filter { input, .. } = &optimized else {
        return Err(format!("expected residual cross filter, got {optimized:?}").into());
    };
    let ExecPlan::Join { left, right, .. } = input.as_ref() else {
        return Err(format!("expected join below residual filter, got {input:?}").into());
    };
    assert!(matches!(left.as_ref(), ExecPlan::Filter { .. }));
    assert!(matches!(right.as_ref(), ExecPlan::Filter { .. }));

    let explained_plan = ExecPlan::Sort {
        input: Box::new(optimized),
        keys: vec![
            ("id".to_string(), SortDir::Asc),
            ("a".to_string(), SortDir::Asc),
            ("b".to_string(), SortDir::Asc),
        ],
    };
    let explained =
        explain_exec_plan_with_pushdown(&explained_plan, &prog, "Db", SqlDialect::Sqlite, None);
    assert!(explained.contains("[SQL PUSHDOWN -> sqlite]"));
    assert!(explained.contains("INNER JOIN"));
    assert!(explained.contains("WHERE"));

    let tmp = TempDir::new("join_sqlite_parity")?;
    let db_path = tmp.path.join("join.db");
    let uri = format!("sqlite://{}", db_path.display());
    let mut conn = open_connection(&uri)?;
    conn.execute(
        "CREATE TABLE LeftT (id INTEGER NOT NULL, a INTEGER NOT NULL)",
        &[],
    )?;
    conn.execute(
        "CREATE TABLE RightT (id INTEGER NOT NULL, b INTEGER NOT NULL)",
        &[],
    )?;
    for (id, a) in [(1, 2), (2, 0), (3, 5), (4, 8)] {
        conn.execute(
            "INSERT INTO LeftT (id, a) VALUES (?, ?)",
            &[SqlParam::Int(id), SqlParam::Int(a)],
        )?;
    }
    for (id, b) in [(1, 3), (2, 4), (3, 7), (4, 6)] {
        conn.execute(
            "INSERT INTO RightT (id, b) VALUES (?, ?)",
            &[SqlParam::Int(id), SqlParam::Int(b)],
        )?;
    }
    drop(conn);
    let script = tmp.path.join("join_parity.dana");
    fs::write(
        &script,
        r#"module Wave04JoinParity

schema LeftT
  id: Int
  a: Int
end

schema RightT
  id: Int
  b: Int
end

fn main(db: ReadDB(Db), console: Console) : Int
  joined = db.table(LeftT)
    |> join_many(db.table(RightT), on: .id)
    |> where(.a > 0 and .b < 100 and .a < .b)
    |> sort_by(.id, .a, .b)
  console.print_table(joined)
  0
end
"#,
    )?;
    let db_arg = format!("Db={uri}");
    let (vm_out, oracle_out) = run_wave04_vm_oracle(&script, &db_arg)?;
    assert_eq!(
        vm_out, oracle_out,
        "join VM+SQLite pushdown diverged from oracle\nVM:\n{vm_out}\nORACLE:\n{oracle_out}"
    );
    assert!(vm_out.contains('2') && vm_out.contains('5'));
    Ok(())
}

#[test]
fn wave04_sum_mean_stddev_variance_sql_pushdown() -> TestResult {
    let source = wave04_db_source(
        "metrics",
        vec![
            wave04_col("grp", ScalarTy::Text),
            wave04_col("v", ScalarTy::Int),
            wave04_col("f", ScalarTy::Float),
            wave04_col("d", ScalarTy::Decimal),
        ],
    );
    let grouped = ExecPlan::GroupBy {
        input: Box::new(source),
        keys: vec!["grp".to_string()],
    };
    let agg = |name: &str, op: AggOp, col: &str| ExecAggItem {
        name: name.to_string(),
        op: ExecAggOp::Core(op),
        arg: Some(ExecRowExpr::Col(col.to_string())),
    };
    let prog = ExecProgram::default();
    let sum_mean = ExecPlan::Summarize {
        input: Box::new(grouped.clone()),
        aggs: vec![
            agg("sum_v", AggOp::Sum, "v"),
            agg("mean_v", AggOp::Mean, "v"),
            agg("sum_d", AggOp::Sum, "d"),
            agg("mean_d", AggOp::Mean, "d"),
        ],
        distinct_key: None,
    };
    let sqlite_sum_mean = ExecPlan::Summarize {
        input: Box::new(grouped.clone()),
        aggs: vec![
            agg("sum_v", AggOp::Sum, "v"),
            agg("mean_v", AggOp::Mean, "v"),
            agg("sum_f", AggOp::Sum, "f"),
            agg("mean_f", AggOp::Mean, "f"),
        ],
        distinct_key: None,
    };
    let sqlite_sum_mean_sorted = ExecPlan::Sort {
        input: Box::new(sqlite_sum_mean),
        keys: vec![("grp".to_string(), SortDir::Asc)],
    };
    let sqlite_explain = explain_exec_plan_with_pushdown(
        &sqlite_sum_mean_sorted,
        &prog,
        "Db",
        SqlDialect::Sqlite,
        None,
    );
    assert!(sqlite_explain.contains("SUM"));
    assert!(sqlite_explain.contains("AVG"));

    let sum_mean_sorted = ExecPlan::Sort {
        input: Box::new(sum_mean),
        keys: vec![("grp".to_string(), SortDir::Asc)],
    };
    let pg_explain =
        explain_exec_plan_with_pushdown(&sum_mean_sorted, &prog, "Db", SqlDialect::Postgres, None);
    assert!(pg_explain.contains("SUM"));
    assert!(pg_explain.contains("AVG"));
    assert!(pg_explain.contains("TRUNC"));
    assert!(pg_explain.contains("18"));

    let spread = ExecPlan::Summarize {
        input: Box::new(grouped),
        aggs: vec![
            agg("sd", AggOp::Stddev, "v"),
            agg("var", AggOp::Variance, "f"),
        ],
        distinct_key: None,
    };
    let spread_sorted = ExecPlan::Sort {
        input: Box::new(spread.clone()),
        keys: vec![("grp".to_string(), SortDir::Asc)],
    };
    let pg_spread =
        explain_exec_plan_with_pushdown(&spread_sorted, &prog, "Db", SqlDialect::Postgres, None);
    assert!(pg_spread.contains("STDDEV_SAMP"));
    assert!(pg_spread.contains("VAR_SAMP"));
    let sqlite_spread =
        explain_exec_plan_with_pushdown(&spread, &prog, "Db", SqlDialect::Sqlite, None);
    assert!(sqlite_spread.contains("[LOCAL VM SUFFIX]"));
    assert!(sqlite_spread.contains("Stddev") || sqlite_spread.contains("stddev"));

    let tmp = TempDir::new("agg_sqlite_parity")?;
    let db_path = tmp.path.join("metrics.db");
    let uri = format!("sqlite://{}", db_path.display());
    let mut conn = open_connection(&uri)?;
    conn.execute(
        "CREATE TABLE Metrics (grp TEXT NOT NULL, v INTEGER, f REAL)",
        &[],
    )?;
    drop(conn);
    let script = tmp.path.join("agg_parity.dana");
    fs::write(
        &script,
        r#"module Wave04AggParity

schema Metrics
  grp: Text
  v: Int?
  f: Float?
end

fn main(db: ReadDB(Db), console: Console) : Int
  metrics = db.table(Metrics)
    |> group_by(.grp)
    |> summarize(
         sum_v: sum(.v),
         mean_v: mean(.v),
         sum_f: sum(.f),
         mean_f: mean(.f)
       )
    |> sort_by(.grp)
  console.print_table(metrics)
  0
end
"#,
    )?;
    let db_arg = format!("Db={uri}");
    let (vm_empty, oracle_empty) = run_wave04_vm_oracle(&script, &db_arg)?;
    assert_eq!(
        vm_empty, oracle_empty,
        "empty aggregate VM+SQLite pushdown diverged from oracle\nVM:\n{vm_empty}\nORACLE:\n{oracle_empty}"
    );

    let mut conn = open_connection(&uri)?;
    for (grp, v, f) in [
        ("A", Some(1), Some(1.5)),
        ("A", Some(2), Some(2.5)),
        ("A", None, None),
        ("B", None, None),
        ("C", Some(-2), Some(-1.0)),
        ("C", Some(4), Some(3.0)),
    ] {
        conn.execute(
            "INSERT INTO Metrics (grp, v, f) VALUES (?, ?, ?)",
            &[
                SqlParam::Text(grp.to_string()),
                v.map_or(SqlParam::Null, SqlParam::Int),
                f.map_or(SqlParam::Null, |x| {
                    SqlParam::Float(dana::core::syntax::Float64::from_f64(x))
                }),
            ],
        )?;
    }
    drop(conn);
    let (vm_out, oracle_out) = run_wave04_vm_oracle(&script, &db_arg)?;
    assert_eq!(
        vm_out, oracle_out,
        "aggregate VM+SQLite pushdown diverged from oracle\nVM:\n{vm_out}\nORACLE:\n{oracle_out}"
    );
    assert!(vm_out.contains('A') && vm_out.contains('B') && vm_out.contains('C'));
    Ok(())
}

#[test]
fn wave04_rank_large_and_unsorted_order_parity() -> TestResult {
    use dana::runtime::PseudonymizeMode;
    use dana::vm::ops::sort_win::op_window;
    use dana::vm::ops::{OpExecConfig, VmMode, VmTable};

    let rows = (0..10_000)
        .map(|i| TableRow {
            cells: vec![
                Val::Text(if i % 2 == 0 { "A" } else { "B" }.to_string()),
                Val::Int(BigInt::from((10_000 - i) / 3)),
            ],
            group_meta: None,
        })
        .collect();
    let tv = TableVal {
        cols: vec![
            wave04_col("p", ScalarTy::Text),
            wave04_col("v", ScalarTy::Int),
        ],
        rows,
    };
    let cfg = OpExecConfig {
        batch_size: 2_048,
        parallel_threshold_rows: usize::MAX,
        max_threads: Some(1),
        mode: VmMode::ExecSurface,
        pseudonymize_mode: PseudonymizeMode::HmacSha256,
    };
    for dir in [SortDir::Asc, SortDir::Desc] {
        let item = WindowItem {
            name: "rk".to_string(),
            win_fn: WindowFn::Rank {
                col: "v".to_string(),
            },
            over: vec!["p".to_string()],
            order: vec![("v".to_string(), dir)],
        };
        let out = op_window(VmTable::from_table_val(&tv, 2_048), &[item], None, &cfg)
            .map_err(|e| format!("window failed: {e:?}"))?;
        let out_tv = out.into_table_val();
        assert_eq!(out_tv.rows.len(), 10_000);
        assert!(
            out_tv
                .rows
                .iter()
                .all(|r| matches!(r.cells.last(), Some(Val::Int(_))))
        );
    }

    let schema = TableTy {
        cols: vec![
            wave04_col("p", ScalarTy::Text),
            wave04_col("v", ScalarTy::Int),
            wave04_col("o", ScalarTy::Int),
        ],
        ..TableTy::default()
    };
    let core_rows = [
        ("A", 2, 4),
        ("A", 1, 3),
        ("A", 2, 2),
        ("A", 1, 1),
        ("A", 2, 0),
        ("B", 5, 5),
        ("B", 5, 4),
        ("B", 4, 3),
        ("B", 5, 2),
        ("B", 4, 1),
    ]
    .into_iter()
    .map(|(part, value, ord)| RowLit {
        cells: vec![
            Literal::Text(part.to_string()),
            Literal::int(value),
            Literal::int(ord),
        ],
    })
    .collect::<Vec<_>>();
    for (label, order_col, dir) in [
        ("ascending rank column fast path", "v", SortDir::Asc),
        ("descending rank column fenwick path", "v", SortDir::Desc),
        ("different order column fenwick path", "o", SortDir::Asc),
    ] {
        let plan = dana::core::Plan::Window {
            input: Box::new(dana::core::Plan::SourceExpr(Box::new(Expr::TableLit {
                schema: schema.clone(),
                rows: core_rows.clone(),
            }))),
            items: vec![WindowItem {
                name: "rk".to_string(),
                win_fn: WindowFn::Rank {
                    col: "v".to_string(),
                },
                over: vec!["p".to_string()],
                order: vec![(order_col.to_string(), dir)],
            }],
        };
        let body = Expr::Host {
            op: HostOp::ConsolePrintTable,
            args: vec![Expr::Var("c".to_string()), Expr::Rel(Box::new(plan))],
        };
        let prog = Program {
            funs: vec![FunDecl {
                name: "main".to_string(),
                kind: FunKind::Function,
                is_pure: false,
                params: vec![("c".to_string(), LTy::public(Ty::Console(TagSet::empty())))],
                pc: TagSet::empty(),
                ret: LTy::public(Ty::Unit),
                body,
            }],
            entry: Some("main".to_string()),
            ..Program::default()
        };
        dana::core::check_program(&prog)
            .map_err(|e| format!("{label}: core check failed: {}", e.message))?;
        let world = World::default();
        let oracle = run_program(20_000, &prog, world.clone())
            .map_err(|e| format!("{label}: oracle failed: {e:?}"))?;
        let vm = run_core_program_vm(20_000, &prog, world, &VmConfig::sequential_unoptimized())
            .map_err(|e| format!("{label}: vm failed: {e:?}"))?;
        assert_eq!(
            dana::core::print_report(&oracle),
            dana::core::print_report(&vm),
            "{label}: oracle/vm rank mismatch"
        );
    }
    Ok(())
}
