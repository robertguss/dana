#![forbid(unsafe_code)]

#[path = "common/temp.rs"]
mod temp;

#[path = "ledger_durability/recovery_and_deploy.rs"]
mod recovery_and_deploy;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use temp::TempDir;

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn run_dana(args: &[&str], cwd: &Path, envs: &[(&str, &str)]) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(dana_bin());
    for (k, _) in std::env::vars_os() {
        let s = k.to_string_lossy();
        if s.starts_with("DANA_") {
            cmd.env_remove(k);
        }
    }
    for (k, v) in envs {
        cmd.env(k, v);
    }
    Ok(cmd.args(args).current_dir(cwd).output()?)
}

fn mk_private_dir(path: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(path)?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o700))?;
    Ok(())
}

fn setup_basic_regulated_job(dir: &Path, budget_line: &str) -> Result<PathBuf, Box<dyn Error>> {
    let root = dir.join("root");
    mk_private_dir(&root)?;
    fs::write(root.join("in.csv"), "id,val\n1,10\n2,20\n")?;
    let lock_txt = "\
file \"in.csv\" {
  row [pii]
  order [pii]
  id: bigint [pii]
  val: bigint [pii]
  key(.id)
}
";
    let pol_txt = format!(
        "allow read file \"in.csv\" [pii]\n\
         allow write file \"out/pub.csv\" [pii]\n\
         allow export file \"out/pub.csv\" [pii]\n\
         {budget_line}"
    );
    let src_txt = "\
schema Row {
  id: Int [pii]
  val: Int [pii]
  key(.id)
}
source s = file(\"in.csv\") as Row
sink out = file(\"out/pub.csv\", private: true, sanitize_formulas: true, allows: [pii]) from s.ok
";
    fs::write(dir.join("schema.lock"), lock_txt)?;
    fs::write(dir.join("dana.policy"), pol_txt)?;
    fs::write(dir.join("job.dana"), src_txt)?;
    Ok(root)
}

#[test]
fn regulated_run_requires_ledger_while_public_run_does_not() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_req")?;
    let root = setup_basic_regulated_job(&tmp.path, "")?;

    let no_ledger = run_dana(
        &[
            "run",
            "--allow-export",
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!no_ledger.status.success());
    let err = String::from_utf8_lossy(&no_ledger.stderr);
    assert!(
        err.contains("regulated run requires --ledger PATH or DANA_LEDGER"),
        "stderr={err}"
    );
    assert!(!root.join("out/pub.csv").exists());

    let pub_dir = tmp.path.join("pub");
    fs::create_dir_all(&pub_dir)?;
    fs::write(pub_dir.join("p.csv"), "id\n1\n")?;
    fs::write(
        tmp.path.join("pub.lock"),
        "file \"p.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
    )?;
    fs::write(
        tmp.path.join("pub.policy"),
        "allow read file \"p.csv\" []\n",
    )?;
    fs::write(
        tmp.path.join("pub.dana"),
        "schema P { id: Int }\nsource s = file(\"p.csv\") as P\nsink o = stdout from s.ok\n",
    )?;
    let pub_ok = run_dana(
        &[
            "run",
            "--root",
            pub_dir.to_str().ok_or("utf8")?,
            "--policy",
            "pub.policy",
            "--lock",
            "pub.lock",
            "pub.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        pub_ok.status.success(),
        "public run without ledger failed: {}",
        String::from_utf8_lossy(&pub_ok.stderr)
    );

    fs::write(
        tmp.path.join("pub_budget.policy"),
        "allow read file \"p.csv\" []\nrelease_budget stdout 1\n",
    )?;
    let pub_budget_denied = run_dana(
        &[
            "run",
            "--root",
            pub_dir.to_str().ok_or("utf8")?,
            "--policy",
            "pub_budget.policy",
            "--lock",
            "pub.lock",
            "pub.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!pub_budget_denied.status.success());
    assert!(
        String::from_utf8_lossy(&pub_budget_denied.stderr)
            .contains("release_budget requires --ledger"),
        "{}",
        String::from_utf8_lossy(&pub_budget_denied.stderr)
    );
    Ok(())
}

#[test]
fn ledger_rejects_insecure_permissions_symlink_hardlink_and_corruption()
-> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_sec")?;
    let root = setup_basic_regulated_job(&tmp.path, "")?;

    #[cfg(unix)]
    {
        let open_dir = tmp.path.join("open_dir");
        fs::create_dir_all(&open_dir)?;
        fs::set_permissions(&open_dir, fs::Permissions::from_mode(0o755))?;
        let bad_parent = open_dir.join("dana.ledger");
        let out = run_dana(
            &[
                "run",
                "--allow-export",
                "--ledger",
                bad_parent.to_str().ok_or("utf8")?,
                "--root",
                root.to_str().ok_or("utf8")?,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "job.dana",
            ],
            &tmp.path,
            &[],
        )?;
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("insecure permissions"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );

        let priv_dir = tmp.path.join("priv_dir");
        mk_private_dir(&priv_dir)?;
        let bad_file = priv_dir.join("bad_mode.ledger");
        fs::write(&bad_file, "")?;
        fs::set_permissions(&bad_file, fs::Permissions::from_mode(0o644))?;
        let out_mode = run_dana(
            &[
                "run",
                "--allow-export",
                "--ledger",
                bad_file.to_str().ok_or("utf8")?,
                "--root",
                root.to_str().ok_or("utf8")?,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "job.dana",
            ],
            &tmp.path,
            &[],
        )?;
        assert!(!out_mode.status.success());
        assert!(
            String::from_utf8_lossy(&out_mode.stderr).contains("insecure permissions"),
            "{}",
            String::from_utf8_lossy(&out_mode.stderr)
        );

        let real_target = priv_dir.join("real.ledger");
        fs::write(&real_target, "")?;
        fs::set_permissions(&real_target, fs::Permissions::from_mode(0o600))?;
        let sym_ledger = priv_dir.join("sym.ledger");
        std::os::unix::fs::symlink(&real_target, &sym_ledger)?;
        let out_sym = run_dana(
            &[
                "run",
                "--allow-export",
                "--ledger",
                sym_ledger.to_str().ok_or("utf8")?,
                "--root",
                root.to_str().ok_or("utf8")?,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "job.dana",
            ],
            &tmp.path,
            &[],
        )?;
        assert!(!out_sym.status.success());
        assert!(
            String::from_utf8_lossy(&out_sym.stderr).contains("symlink forbidden"),
            "{}",
            String::from_utf8_lossy(&out_sym.stderr)
        );

        let hard_a = priv_dir.join("hard_a.ledger");
        let hard_b = priv_dir.join("hard_b.ledger");
        fs::write(&hard_a, "")?;
        fs::set_permissions(&hard_a, fs::Permissions::from_mode(0o600))?;
        fs::hard_link(&hard_a, &hard_b)?;
        let out_hard = run_dana(
            &[
                "run",
                "--allow-export",
                "--ledger",
                hard_a.to_str().ok_or("utf8")?,
                "--root",
                root.to_str().ok_or("utf8")?,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "job.dana",
            ],
            &tmp.path,
            &[],
        )?;
        assert!(!out_hard.status.success());
        assert!(
            String::from_utf8_lossy(&out_hard.stderr).contains("hardlinked"),
            "{}",
            String::from_utf8_lossy(&out_hard.stderr)
        );

        let corrupt = priv_dir.join("corrupt.ledger");
        fs::write(&corrupt, "{not valid json\n")?;
        fs::set_permissions(&corrupt, fs::Permissions::from_mode(0o600))?;
        let out_corrupt = run_dana(
            &[
                "run",
                "--allow-export",
                "--ledger",
                corrupt.to_str().ok_or("utf8")?,
                "--root",
                root.to_str().ok_or("utf8")?,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "job.dana",
            ],
            &tmp.path,
            &[],
        )?;
        assert!(!out_corrupt.status.success());
        assert!(
            String::from_utf8_lossy(&out_corrupt.stderr).contains("corrupt ledger"),
            "{}",
            String::from_utf8_lossy(&out_corrupt.stderr)
        );
    }
    Ok(())
}

#[test]
fn cross_run_release_budget_enforced_across_program_digests() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("ledger_budget")?;
    let root = setup_basic_regulated_job(&tmp.path, "release_budget file \"out/pub.csv\" 2\n")?;
    let ldir = tmp.path.join("ledger");
    mk_private_dir(&ldir)?;
    let ledger = ldir.join("dana.ledger");
    let ledger_str = ledger.to_str().ok_or("utf8")?;

    let job_v2 = "\
schema Row {
  id: Int [pii]
  val: Int [pii]
  key(.id)
}
source s = file(\"in.csv\") as Row
pipeline p = s.ok |> derive(val: .val + 1)
sink out = file(\"out/pub.csv\", private: true, sanitize_formulas: true, allows: [pii]) from p
";
    fs::write(tmp.path.join("job_v2.dana"), job_v2)?;

    let r1 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        r1.status.success(),
        "run 1 failed: {}",
        String::from_utf8_lossy(&r1.stderr)
    );

    let r2 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job_v2.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(
        r2.status.success(),
        "run 2 failed: {}",
        String::from_utf8_lossy(&r2.stderr)
    );

    let r3 = run_dana(
        &[
            "run",
            "--allow-export",
            "--ledger",
            ledger_str,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--policy",
            "dana.policy",
            "--lock",
            "schema.lock",
            "job.dana",
        ],
        &tmp.path,
        &[],
    )?;
    assert!(!r3.status.success());
    let err3 = String::from_utf8_lossy(&r3.stderr);
    assert!(
        err3.contains("release budget exhausted"),
        "expected budget exhaustion, got: {err3}"
    );
    Ok(())
}
