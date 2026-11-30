#![forbid(unsafe_code)]

//! Wave 0.1 security hardening tests: fail-closed real secrets, key length validation,
//! versioned HMAC pseudonyms, selective tag clearing, and CLI `--secret-file`.

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use dana::base::{DiagCode, SourceMap};
use dana::check::check_module;
use dana::core::syntax::Ty;
use dana::formats::crypto::hmac_sha256_pseudonym_versioned;
use dana::oracle::value::Val;
use dana::runtime::{RunConfig, RunResult, run_exec_program, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_exec_program_vm, run_program_tests_vm};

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
        checked.exec.try_to_core_program().is_none(),
        "custom clears must opt out of Core IR v0.1 lowering"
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
        default_checked.exec.try_to_core_program().is_some(),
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
