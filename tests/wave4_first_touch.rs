use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

type TestResult = Result<(), String>;

const EVENTS: &str = "id,p,d,at,email,note\n\
1,1.5e3,2025-01-02,2025-01-02T03:04:05Z,ann@example.com,=SUM(A1)\n\
2,2.5e-1,2025-01-03,2025-01-03T00:00:00+02:00,bob@example.com,plain\n";

fn fixture_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("dana_w4_touch_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    fs::write(dir.join("events.csv"), EVENTS).map_err(|e| e.to_string())?;
    Ok(dir)
}

fn dana(dir: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!(
            "dana {args:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

#[test]
fn csv_export_holds_values_that_infer_schema_types() -> TestResult {
    let dir = fixture_dir("csv")?;
    dana(
        &dir,
        &[
            "q",
            "events.csv",
            "|> limit(2)",
            "--format",
            "csv",
            "--out",
            "out.csv",
        ],
    )?;
    let exported = fs::read_to_string(dir.join("out.csv")).map_err(|e| e.to_string())?;
    assert_eq!(
        exported,
        "id,p,d,at,email,note\n\
         1,1500,2025-01-02,2025-01-02T03:04:05Z,[REDACTED:pii],=SUM(A1)\n\
         2,0.25,2025-01-03,2025-01-02T22:00:00Z,[REDACTED:pii],plain\n"
    );

    let schema = dana(&dir, &["infer-schema", "out.csv"])?;
    for field in ["  p: Decimal\n", "  d: Date\n", "  at: Timestamp\n"] {
        assert!(schema.contains(field), "{schema}");
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn json_exports_write_iso_dates_and_numeric_floats() -> TestResult {
    let dir = fixture_dir("json")?;
    let rows = [
        r#"{"id":1,"p":1500.0,"d":"2025-01-02","at":"2025-01-02T03:04:05Z","email":"[REDACTED:pii]","note":"=SUM(A1)"}"#,
        r#"{"id":2,"p":0.25,"d":"2025-01-03","at":"2025-01-02T22:00:00Z","email":"[REDACTED:pii]","note":"plain"}"#,
    ];

    let jsonl = dana(
        &dir,
        &["q", "events.csv", "|> limit(2)", "--format", "jsonl"],
    )?;
    assert_eq!(jsonl, format!("{}\n{}\n", rows[0], rows[1]));

    let json = dana(
        &dir,
        &["q", "events.csv", "|> limit(2)", "--format", "json"],
    )?;
    assert_eq!(json, format!("[{},{}]\n", rows[0], rows[1]));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn peek_and_diff_show_iso_dates_and_decimal_floats() -> TestResult {
    let dir = fixture_dir("display")?;

    let peek = dana(&dir, &["peek", "events.csv"])?;
    assert!(
        peek.contains(
            "| 1  | 1500 | 2025-01-02 | 2025-01-02T03:04:05Z | [REDACTED:pii] | =SUM(A1) |\n"
        ),
        "{peek}"
    );

    let later = EVENTS.replace(
        "2,2.5e-1,2025-01-03,2025-01-03T00:00:00+02:00,bob@",
        "2,7.5e-1,2025-02-04,2025-03-03T00:00:00+02:00,bobby@",
    );
    fs::write(dir.join("later.csv"), later).map_err(|e| e.to_string())?;
    let diff = dana(&dir, &["diff", "events.csv", "later.csv", "--key", "id"])?;
    assert!(
        diff.contains(
            "  ~ key=2: p: 0.25 -> 0.75, d: 2025-01-03 -> 2025-02-04, \
             at: 2025-01-02T22:00:00Z -> 2025-03-02T22:00:00Z, \
             email: [REDACTED:pii] -> [REDACTED:pii]\n"
        ),
        "{diff}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn trace_why_dropped_matches_the_displayed_date() -> TestResult {
    let dir = fixture_dir("trace")?;
    let trace = dana(
        &dir,
        &[
            "trace",
            "events.csv",
            "|> where(.id > 1)",
            "--why-dropped",
            "d=2025-01-02",
        ],
    )?;
    assert!(
        trace.contains(
            "stage 1: 1 row(s) matching `d=2025-01-02` dropped by `where(.id > 1)` (1 -> 0)"
        ),
        "{trace}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
