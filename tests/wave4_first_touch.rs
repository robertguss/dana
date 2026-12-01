use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

type TestResult = Result<(), Box<dyn Error>>;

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

const MAIN_EXIT_ENGINES: [&[&str]; 2] = [&["run"], &["run", "--oracle"]];

const MAIN_EXIT_TAGGED_SRC: &str = r#"module TaggedErr

schema SecretUser
  id: Int
  ssn: Text [pii]
end

fn main(files: ReadFiles) : Result(Int, Text)
  (users, _) = try files.read_csv("users.csv", as: SecretUser)
  Error(users.first!.ssn)
end
"#;

fn main_exit_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("dana_w4_main_exit_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn main_exit_run(
    dir: &Path,
    engine: &[&str],
    rest: &[&str],
) -> Result<(Option<i32>, String, String), Box<dyn Error>> {
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(dir)
        .args(engine)
        .args(rest)
        .output()?;
    Ok((
        out.status.code(),
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    ))
}

#[test]
fn main_returning_error_exits_one_with_its_message_on_both_engines() -> TestResult {
    let dir = main_exit_dir("error")?;
    fs::write(
        dir.join("err_main.dana"),
        "module ErrMain\n\nfn main(console: Console) : Result(Int, Text)\n  Error(\"boom\")\nend\n",
    )?;
    for engine in MAIN_EXIT_ENGINES {
        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["err_main.dana"])?;
        assert_eq!(
            (code, stdout.as_str(), stderr.as_str()),
            (Some(1), "", "boom\n"),
            "{engine:?}"
        );

        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["--json", "err_main.dana"])?;
        assert_eq!((code, stderr.as_str()), (Some(1), ""), "{engine:?}");
        assert!(
            stdout
                .starts_with("{\"ok\":false,\"exit_code\":1,\"stdout\":[],\"stderr\":[\"boom\"],"),
            "{engine:?}: {stdout}"
        );
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn ok_result_and_int_mains_exit_with_their_integer() -> TestResult {
    let dir = main_exit_dir("ok")?;
    fs::write(
        dir.join("ok_three.dana"),
        "module OkThree\n\nfn main(console: Console) : Result(Int, Text)\n  Ok(3)\nend\n",
    )?;
    fs::write(
        dir.join("int_three.dana"),
        "module IntThree\n\nfn main(console: Console) : Int\n  3\nend\n",
    )?;
    for engine in MAIN_EXIT_ENGINES {
        for script in ["ok_three.dana", "int_three.dana"] {
            let (code, stdout, stderr) = main_exit_run(&dir, engine, &[script])?;
            assert_eq!(
                (code, stdout.as_str(), stderr.as_str()),
                (Some(3), "", ""),
                "{engine:?} {script}"
            );
        }
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn try_on_a_missing_csv_in_main_exits_one_and_names_the_read_error() -> TestResult {
    let dir = main_exit_dir("missing")?;
    fs::write(
        dir.join("missing_read.dana"),
        "module MissingRead\n\nschema S\n  id: Int\nend\n\n\
         fn main(files: ReadFiles) : Result(Int, Text)\n  \
         (rows, _) = try files.read_csv(\"missing.csv\", as: S)\n  Ok(rows.count())\nend\n",
    )?;
    for engine in MAIN_EXIT_ENGINES {
        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["missing_read.dana"])?;
        assert_eq!((code, stdout.as_str()), (Some(1), ""), "{engine:?}");
        assert!(stderr.contains("missing.csv"), "{engine:?}: {stderr}");
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn error_built_from_a_tagged_value_is_never_printed_raw() -> TestResult {
    let dir = main_exit_dir("tagged")?;
    fs::write(dir.join("users.csv"), "id,ssn\n1,123-45-6789\n")?;
    fs::write(dir.join("untagged_return.dana"), MAIN_EXIT_TAGGED_SRC)?;
    fs::write(
        dir.join("tagged_return.dana"),
        MAIN_EXIT_TAGGED_SRC.replace(": Result(Int, Text)", ": Result(Int, Text) [pii]"),
    )?;
    for engine in MAIN_EXIT_ENGINES {
        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["untagged_return.dana"])?;
        assert_eq!((code, stdout.as_str()), (Some(1), ""), "{engine:?}");
        assert!(
            stderr.contains("error[E0202]") && !stderr.contains("123-45-6789"),
            "{engine:?}: {stderr}"
        );

        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["tagged_return.dana"])?;
        assert_eq!(
            (code, stdout.as_str(), stderr.as_str()),
            (Some(1), "", "[REDACTED:pii]\n"),
            "{engine:?}"
        );
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}
