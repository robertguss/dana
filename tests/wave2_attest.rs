use std::fs;
use std::path::PathBuf;
use std::process::Command;

use dana::attest::{
    AttestationPayload, attest_artifact_file, sidecar_path_for, unix_timestamp_now, verify_artifact,
};
use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use dana::ffi::crypto::{Ed25519Keypair, ed25519_verify};
use dana::formats::crypto::to_hex_lower;
use dana::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_bytes_with_options,
};
use dana::oracle::value::{ReportVal, TableRow, TableVal, Val};
use dana::viz::report::render_html_report;

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w22_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn sample_payload(path: &str) -> AttestationPayload {
    AttestationPayload {
        schema_version: "dana.attestation.v1".to_string(),
        artifact_path: path.to_string(),
        artifact_sha256: String::new(),
        source_sha256: Some("abc123".to_string()),
        vendor_lock_sha256: None,
        schema_lock_sha256: None,
        policy_sha256: None,
        formal_tier: "core-v1.0-lean-verified".to_string(),
        min_group_size: Some(5),
        suppressed_rows: 2,
        inputs: vec![("input.csv".to_string(), "deadbeef".to_string())],
        provenance_complete: None,
        created_at_unix: unix_timestamp_now(),
        metric_name: None,
        metric_sha256: None,
        metric_value: None,
        input_rows: None,
    }
}

#[test]
fn ed25519_keygen_sign_verify_and_tamper_rejection() -> TestResult {
    let kp = Ed25519Keypair::generate()?;
    let msg = b"dana proof-carrying export test";
    let sig = kp.sign(msg)?;
    assert!(ed25519_verify(&kp.public_key_bytes(), msg, &sig)?);
    assert!(!ed25519_verify(&kp.public_key_bytes(), b"tampered", &sig)?);
    let other = Ed25519Keypair::generate()?;
    assert!(!ed25519_verify(&other.public_key_bytes(), msg, &sig)?);
    Ok(())
}

#[test]
fn parquet_html_and_sidecar_attestation_roundtrip_and_tamper_detection() -> TestResult {
    let dir = temp_dir("formats");
    let kp = Ed25519Keypair::generate()?;
    let pub_hex = to_hex_lower(&kp.public_key_bytes());
    let wrong_kp = Ed25519Keypair::generate()?;
    let wrong_hex = to_hex_lower(&wrong_kp.public_key_bytes());

    // 1. Parquet footer embedded attestation + tamper detection
    let tv = TableVal {
        cols: vec![
            ColSpec {
                name: "id".to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "label".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows: vec![
            TableRow {
                cells: vec![Val::Int(BigInt::from(1)), Val::Text("alpha".to_string())],
                group_meta: None,
            },
            TableRow {
                cells: vec![Val::Int(BigInt::from(2)), Val::Text("beta".to_string())],
                group_meta: None,
            },
        ],
    };
    let pq_path = dir.join("out.parquet");
    let pq_bytes = write_parquet_bytes_with_options(
        &tv,
        ParquetWriteOptions {
            compression: ParquetCompression::Uncompressed,
            ..ParquetWriteOptions::default()
        },
    )?;
    fs::write(&pq_path, pq_bytes).map_err(|e| e.to_string())?;
    attest_artifact_file(&pq_path, sample_payload("out.parquet"), &kp)?;
    // Delete sidecar to prove embedded Parquet footer verification works standalone!
    let _ = fs::remove_file(sidecar_path_for(&pq_path));

    let rep = verify_artifact(&pq_path, Some(&pub_hex))?;
    assert_eq!(rep.source_kind, "parquet-footer");
    assert!(verify_artifact(&pq_path, Some(&wrong_hex)).is_err());

    // Tamper a single byte in the Parquet data region
    let mut tampered_pq = fs::read(&pq_path).map_err(|e| e.to_string())?;
    tampered_pq[8] ^= 0x01;
    fs::write(&pq_path, tampered_pq).map_err(|e| e.to_string())?;
    assert!(verify_artifact(&pq_path, Some(&pub_hex)).is_err());

    // 2. HTML5 padlock drawer embedded attestation + tamper detection
    let mut report = ReportVal {
        title: "Attested Report".to_string(),
        ..ReportVal::default()
    };
    report.push_summary("All checks green".to_string());
    let html_path = dir.join("report.html");
    fs::write(&html_path, render_html_report(&report)).map_err(|e| e.to_string())?;
    let mut payload = sample_payload("report.html");
    payload.inputs[0].0 = "input-<!--DANA_ATTEST_END-->.csv".to_string();
    attest_artifact_file(&html_path, payload, &kp)?;
    let _ = fs::remove_file(sidecar_path_for(&html_path));

    let html_text = fs::read_to_string(&html_path).map_err(|e| e.to_string())?;
    assert!(html_text.contains("Verified by Dana"));
    let html_rep = verify_artifact(&html_path, Some(&pub_hex))?;
    assert_eq!(html_rep.source_kind, "html-padlock");
    assert_eq!(
        html_rep.receipt.payload.inputs[0].0,
        "input-<!--DANA_ATTEST_END-->.csv"
    );

    let tampered_html = html_text.replace("All checks green", "All checks faked");
    fs::write(&html_path, tampered_html).map_err(|e| e.to_string())?;
    assert!(verify_artifact(&html_path, Some(&pub_hex)).is_err());

    // 3. CSV sidecar attestation + tamper detection
    let csv_path = dir.join("out.csv");
    fs::write(&csv_path, "id,amount\n1,100\n2,200\n").map_err(|e| e.to_string())?;
    attest_artifact_file(&csv_path, sample_payload("out.csv"), &kp)?;
    let csv_rep = verify_artifact(&csv_path, Some(&pub_hex))?;
    assert_eq!(csv_rep.source_kind, "sidecar");
    fs::write(&csv_path, "id,amount\n1,999\n2,200\n").map_err(|e| e.to_string())?;
    assert!(verify_artifact(&csv_path, Some(&pub_hex)).is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn cli_run_attest_verify_policy_and_require_verified_read() -> TestResult {
    let dir = temp_dir("cli");
    let kp = Ed25519Keypair::generate()?;
    let seed_file = dir.join("attest.key");
    let pub_hex = to_hex_lower(&kp.public_key_bytes());
    fs::write(&seed_file, to_hex_lower(&kp.secret_seed_bytes())).map_err(|e| e.to_string())?;

    let policy_file = dir.join("dana.policy");
    fs::write(
        &policy_file,
        "version 1\nrequire attestation\nallow export \"out/\" tags []\n",
    )
    .map_err(|e| e.to_string())?;

    let writer_script = dir.join("export_data.dana");
    fs::write(
        &writer_script,
        "module ExportData\n\
         schema Row\n\
           id: Int\n\
           score: Int\n\
         end\n\
         fn main(out: WriteFiles(\"out/\")) : Result(Int, Text)\n\
           t = table\n\
             | id | score |\n\
             | 1  | 10    |\n\
             | 2  | 20    |\n\
           end\n\
           try out.write_parquet(\"data.parquet\", t)\n\
           Ok(0)\n\
         end\n",
    )
    .map_err(|e| e.to_string())?;

    // Without --attest, `require attestation` policy must reject `dana run`
    let blocked = Command::new(dana_bin())
        .current_dir(&dir)
        .args(["run", "export_data.dana"])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        !blocked.status.success(),
        "run without --attest must fail under `require attestation`"
    );

    // With --attest --attest-key, run succeeds and embeds Ed25519 receipt in out/data.parquet
    let ok = Command::new(dana_bin())
        .current_dir(&dir)
        .args([
            "run",
            "--attest",
            "--attest-key",
            &seed_file.display().to_string(),
            "export_data.dana",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        ok.status.success(),
        "run --attest failed: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    let pq = dir.join("out/data.parquet");
    let ver = Command::new(dana_bin())
        .args([
            "verify",
            &pq.display().to_string(),
            "--pubkey",
            &pub_hex,
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        ver.status.success(),
        "dana verify failed: {}",
        String::from_utf8_lossy(&ver.stderr)
    );
    assert!(String::from_utf8_lossy(&ver.stdout).contains("\"ok\":true"));

    // Read back with `require_verified: true` succeeds on attested file and fails on unattested file
    let reader_script = dir.join("read_verified.dana");
    fs::write(
        &reader_script,
        "module ReadVerified\n\
         schema Row\n\
           id: Int\n\
           score: Int\n\
         end\n\
         fn main(files: ReadFiles, console: Console) : Int\n\
           case files.read_parquet(\"out/data.parquet\", as: Row, require_verified: true)\n\
             Ok(t):\n\
               console.print(\"rows=#{t.count()}\")\n\
               0\n\
             Error(e):\n\
               console.error(e)\n\
               1\n\
           end\n\
         end\n",
    )
    .map_err(|e| e.to_string())?;
    // Without a pinned key in `dana.policy`, `require_verified: true` MUST fail closed!
    let _ = fs::remove_file(&policy_file);
    let r_unpinned = Command::new(dana_bin())
        .current_dir(&dir)
        .args(["run", "read_verified.dana"])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        !r_unpinned.status.success(),
        "unpinned require_verified read must fail without `trust pubkey`"
    );
    assert!(
        String::from_utf8_lossy(&r_unpinned.stderr).contains("attestation verification failed")
    );

    // Pin the signer's public key via `trust pubkey` in `dana.policy`, then read_verified succeeds.
    fs::write(
        &policy_file,
        format!("version 1\ntrust pubkey \"{pub_hex}\"\n"),
    )
    .map_err(|e| e.to_string())?;
    let r_ok = Command::new(dana_bin())
        .current_dir(&dir)
        .args(["run", "read_verified.dana"])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        r_ok.status.success(),
        "read_parquet require_verified failed: {}",
        String::from_utf8_lossy(&r_ok.stderr)
    );
    assert!(String::from_utf8_lossy(&r_ok.stdout).contains("rows=2"));

    // Tamper out/data.parquet and confirm require_verified: true rejects it
    let mut b = fs::read(&pq).map_err(|e| e.to_string())?;
    b[8] ^= 0xff;
    fs::write(&pq, b).map_err(|e| e.to_string())?;
    let r_bad = Command::new(dana_bin())
        .current_dir(&dir)
        .args(["run", "read_verified.dana"])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!r_bad.status.success());
    assert!(String::from_utf8_lossy(&r_bad.stderr).contains("attestation verification failed"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
