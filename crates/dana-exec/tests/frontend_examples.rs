#![forbid(unsafe_code)]

#[path = "common/repo.rs"]
mod repo;
use dana_core::frontend::{check_source, format_source};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{Environment, Input, Request, check::check, decode, encode, hex};
use dana_exec::vm::fixtures::run_tests;
use repo::repo_root;
use std::fs;
use std::path::Path;
use std::process::Command;

fn live_env_for(
    program: &dana_core::ir::Program,
    sample: &Environment,
) -> Result<Environment, String> {
    let mut inputs = Vec::with_capacity(program.sources.len());
    for idx in 0..program.sources.len() {
        let found = sample.inputs.iter().find(|inp| match inp {
            Input::RowsInput(j, _) => *j == idx,
        });
        let entry = match found {
            Some(existing) => existing.clone(),
            None => Input::RowsInput(idx, vec![]),
        };
        inputs.push(entry);
    }
    Ok(Environment {
        inputs,
        permutations: sample.permutations.clone(),
        macs: sample.macs.clone(),
    })
}

#[test]
fn examples_check_test_format_and_match_lean_parity() -> Result<(), String> {
    let root = repo_root();
    let pol =
        parse_policy(&fs::read(root.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(root.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;

    let lean_bin = root.join("formal/.lake/build/bin/danacore");
    if !lean_bin.exists() {
        return Err("formal/.lake/build/bin/danacore missing; run make lean-bin first".into());
    }
    let dana_bin = Path::new(env!("CARGO_BIN_EXE_dana"));

    let examples = [
        ("examples/expenses.dana", false),
        ("examples/enrollment_report.dana", true),
        ("examples/registrar_sync.dana", true),
    ];

    let temp_dir = std::env::temp_dir().join(format!(
        "dana-examples-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&temp_dir).map_err(|e| e.to_string())?;

    for (path, expect_protected) in examples {
        let raw = fs::read(root.join(path)).map_err(|e| e.to_string())?;
        let unit = check_source(&raw, &pol, Some(&lock))
            .map_err(|d| format!("{path}: {}", d.render(None)))?;
        assert!(!unit.context.export_enabled, "{path} must be fail-closed");
        assert_eq!(
            check(&unit.program, Some(&unit.context)).is_err(),
            expect_protected,
            "{path} default context export gate"
        );
        let mut export_ctx = unit.context.clone();
        export_ctx.export_enabled = true;
        check(&unit.program, Some(&export_ctx))
            .map_err(|c| format!("{path} ir check failed: {c:?}"))?;

        let summary = run_tests(&raw, &pol, Some(&lock))
            .map_err(|d| format!("{path} test failed: {}", d.render(None)))?;
        assert_eq!(summary.passed, 1, "{path}");
        assert_eq!(summary.protected, expect_protected, "{path}");

        let live = live_env_for(&unit.program, &unit.fixture_environments()[0])?;
        let req_no_export = unit.to_request(live.clone(), false);
        assert_eq!(
            check(&req_no_export.program, Some(&req_no_export.context)).is_err(),
            expect_protected,
            "{path} export gate"
        );
        let req = unit.to_request(live, true);
        let wire_bytes = encode(&req);
        let roundtrip: Request =
            decode(&wire_bytes).map_err(|c| format!("{path} wire decode failed: {c:?}"))?;
        assert_eq!(roundtrip, req, "{path} in-memory vs wire parity");
        let wire_path = temp_dir.join(Path::new(path).file_name().ok_or("bad example filename")?);
        fs::write(&wire_path, &wire_bytes).map_err(|e| e.to_string())?;

        let oracle_chk = check(&roundtrip.program, Some(&roundtrip.context))
            .map(|()| b"ok\n".to_vec())
            .map_err(|c| format!("oracle check failed on {path}: {c:?}"))?;
        let oracle_eval = encode(&dana_core::oracle::eval(roundtrip));
        assert!(
            !oracle_eval.starts_with(b"(error "),
            "oracle eval failed on {path}: {}",
            String::from_utf8_lossy(&oracle_eval)
        );

        let lean_chk = Command::new(&lean_bin)
            .arg("check")
            .arg(&wire_path)
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            lean_chk.status.success(),
            "danacore check failed on {path}: {}",
            String::from_utf8_lossy(&lean_chk.stdout)
        );
        assert_eq!(lean_chk.stdout, oracle_chk, "{path} check parity");

        let lean_eval = Command::new(&lean_bin)
            .arg("eval")
            .arg(&wire_path)
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            lean_eval.status.success(),
            "danacore eval failed on {path}: {}",
            String::from_utf8_lossy(&lean_eval.stdout)
        );
        assert_eq!(lean_eval.stdout, oracle_eval, "{path} eval parity");

        let cli_chk = Command::new(dana_bin)
            .current_dir(&root)
            .args([
                "check",
                path,
                "--policy",
                "examples/dana.policy",
                "--lock",
                "examples/schema.lock",
            ])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(cli_chk.status.success(), "dana check CLI failed on {path}");
        let stdout_chk = String::from_utf8_lossy(&cli_chk.stdout);
        assert!(stdout_chk.contains(&hex(&unit.digest)), "{stdout_chk}");

        let cli_env_chk = Command::new(dana_bin)
            .current_dir(&root)
            .args(["check", path])
            .env("DANA_POLICY", "examples/dana.policy")
            .env("DANA_LOCK", "examples/schema.lock")
            .output()
            .map_err(|e| e.to_string())?;
        assert!(cli_env_chk.status.success());
        assert_eq!(cli_env_chk.stdout, cli_chk.stdout);

        let cli_test = Command::new(dana_bin)
            .current_dir(&root)
            .args([
                "test",
                path,
                "--policy",
                "examples/dana.policy",
                "--lock",
                "examples/schema.lock",
            ])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(cli_test.status.success(), "dana test CLI failed on {path}");
        assert!(String::from_utf8_lossy(&cli_test.stdout).contains("ok (1 passed)"));

        let cli_fmt = Command::new(dana_bin)
            .current_dir(&root)
            .args(["format", path])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(cli_fmt.status.success());
        let fmt_expected = format_source(&raw).map_err(|d| d.render(None))?;
        assert_eq!(String::from_utf8_lossy(&cli_fmt.stdout), fmt_expected);

        let fail_no_policy = Command::new(dana_bin)
            .current_dir(&root)
            .args(["check", path])
            .output()
            .map_err(|e| e.to_string())?;
        assert!(!fail_no_policy.status.success());
    }

    let guide = Command::new(dana_bin)
        .arg("guide")
        .output()
        .map_err(|e| e.to_string())?;
    assert!(guide.status.success());
    let guide_txt = String::from_utf8_lossy(&guide.stdout);
    assert!(guide_txt.contains("# Dana v2 language reference"));
    assert!(guide_txt.contains("Privacy"));

    verify_pseudonymize_and_shuffle_lean_parity(&lean_bin, &temp_dir)?;

    let _ = fs::remove_dir_all(&temp_dir);
    Ok(())
}

fn verify_pseudonymize_and_shuffle_lean_parity(
    lean_bin: &Path,
    temp_dir: &Path,
) -> Result<(), String> {
    let lock = parse_lock(
        b"\
database Roster postgres
table \"people\" {
  row []
  order [pii]
  id: bigint [pii, person_id]
  score: bigint []
  key(.id)
}
",
    )
    .map_err(|e| e.to_string())?;
    let base_pol = "allow read db Roster \"people\" [pii]\nallow secret \"hmac_key\"\n";
    let key32 = "0123456789abcdef0123456789abcdef";
    let preimage = "(pseudonym 1 \"id\" ((int false) 7))\n";
    let mac_hex = hex(&dana_core::ir::sha256::hmac_sha256(
        key32.as_bytes(),
        preimage.as_bytes(),
    ));
    let src = format!(
        "\
schema Person {{
  id: Int [pii]
  score: Int
  key(.id)
}}
source people = db(Roster, \"people\") as Person
pipeline out_pipe = people
  |> pseudonymize(.id, key: secret(\"hmac_key\"), version: 1)
  |> shuffle
  |> derive(tag_len: if .id.empty {{ 0 }} else {{ .score + 1 }})
sink out = stdout from out_pipe
test \"pseudonymize and shuffle parity\" {{
  fake_db(people, table {{
    | id | score |
    | --- | --- |
    | 7 | 10 |
  }})
  fake_secret(\"hmac_key\", \"{key32}\")
  assert table(out_pipe) == table {{
    | id | score | tag_len |
    | --- | --- | --- |
    | \"1-{mac_hex}\" | 10 | 11 |
  }}
}}
"
    );
    let p0 = parse_policy(base_pol.as_bytes()).map_err(|e| e.to_string())?;
    let u0 = check_source(src.as_bytes(), &p0, Some(&lock)).map_err(|d| d.render(Some(&src)))?;
    let dig = hex(&u0.digest);
    let full_pol = parse_policy(
        format!(
            "{base_pol}allow release \"{dig}\" \"pseudonymize\" [pii]\nallow release \"{dig}\" \"shuffle\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let unit =
        check_source(src.as_bytes(), &full_pol, Some(&lock)).map_err(|d| d.render(Some(&src)))?;
    let sum =
        run_tests(src.as_bytes(), &full_pol, Some(&lock)).map_err(|d| d.render(Some(&src)))?;
    assert_eq!(sum.passed, 1);

    let live = live_env_for(&unit.program, &unit.fixture_environments()[0])?;
    let denied_req = unit.to_request(live.clone(), false);
    let denied_wire = encode(&denied_req);
    let denied_path = temp_dir.join("pseudo_shuffle_denied.ir");
    fs::write(&denied_path, &denied_wire).map_err(|e| e.to_string())?;
    let o_denied = encode(&dana_core::oracle::eval(denied_req));
    let l_denied = Command::new(lean_bin)
        .arg("eval")
        .arg(&denied_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(o_denied.starts_with(b"(error 2.1 denied ") && l_denied.status.code() == Some(1));
    assert_eq!(l_denied.stdout, o_denied);

    let req = unit.to_request(live, true);
    let wire_bytes = encode(&req);
    let roundtrip: Request =
        decode(&wire_bytes).map_err(|c| format!("pseudo wire decode: {c:?}"))?;
    assert_eq!(roundtrip, req);

    let wire_path = temp_dir.join("pseudo_shuffle.ir");
    fs::write(&wire_path, &wire_bytes).map_err(|e| e.to_string())?;
    let o_eval = encode(&dana_core::oracle::eval(roundtrip));
    let l_eval = Command::new(lean_bin)
        .arg("eval")
        .arg(&wire_path)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!o_eval.starts_with(b"(error ") && l_eval.status.success());
    assert_eq!(l_eval.stdout, o_eval);
    Ok(())
}
