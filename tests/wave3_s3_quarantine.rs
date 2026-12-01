use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use dana::formats::quarantine::{QuarantineRecord, read_quarantine_jsonl, write_quarantine_jsonl};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w31_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn quarantine_redacts_pii_and_dana_replay_heals_rows() -> TestResult {
    let dir = temp_dir("replay");
    let q_path = dir.join("bad_rows.quarantine.jsonl");
    let mut f1 = BTreeMap::new();
    f1.insert("id".to_string(), "1".to_string());
    f1.insert("email".to_string(), "secret_alice@example.com".to_string());
    f1.insert("amount".to_string(), "BAD_NUM".to_string());
    write_quarantine_jsonl(
        &q_path,
        &[QuarantineRecord {
            row_number: 4,
            reason: "invalid Int `BAD_NUM`".to_string(),
            fields: f1,
            redacted_cols: Vec::new(),
        }],
        &["email".to_string()],
    )?;

    let raw_q = fs::read_to_string(&q_path).map_err(|e| e.to_string())?;
    assert!(!raw_q.contains("secret_alice@example.com"));
    assert!(raw_q.contains("[REDACTED]"));
    let loaded = read_quarantine_jsonl(&q_path)?;
    assert_eq!(loaded.len(), 1);
    assert_eq!(loaded[0].row_number, 4);

    let schema_file = dir.join("schema.dana");
    fs::write(
        &schema_file,
        "module ReplaySchema\nschema Sale\n  id: Int\n  email: Text [pii]\n  amount: Int\nend\n",
    )
    .map_err(|e| e.to_string())?;
    let out_csv = dir.join("healed.csv");
    let replay = Command::new(dana_bin())
        .args([
            "replay",
            &q_path.display().to_string(),
            "--schema-file",
            &schema_file.display().to_string(),
            "--schema",
            "Sale",
            "--fix-row",
            "4:amount=250",
            "--out",
            &out_csv.display().to_string(),
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        replay.status.success(),
        "dana replay failed: {}",
        String::from_utf8_lossy(&replay.stderr)
    );
    assert!(String::from_utf8_lossy(&replay.stdout).contains("\"healed_rows\":1"));
    let healed_csv = fs::read_to_string(&out_csv).map_err(|e| e.to_string())?;
    assert!(healed_csv.contains("1,[REDACTED],250"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
