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

const SHIPMENTS: &str = "order_id,carrier\n1,ups\n2,dhl\n3,ups\n";

fn two_source_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = main_exit_dir(tag)?;
    fs::write(
        dir.join("orders.csv"),
        "order_id,customer_id,amount\n1,10,5\n2,11,7\n3,10,9\n",
    )?;
    fs::write(
        dir.join("customers.csv"),
        "customer_id,tier,email\n10,gold,ann@example.com\n11,silver,bob@example.com\n",
    )?;
    for sub in ["archive", "dir/region=West"] {
        fs::create_dir_all(dir.join(sub))?;
    }
    fs::write(dir.join("archive/orders.csv"), SHIPMENTS)?;
    fs::write(dir.join("dir/region=West/a.csv"), SHIPMENTS)?;
    Ok(dir)
}

#[test]
fn a_trailing_table_method_runs_on_the_whole_pipeline() -> TestResult {
    let dir = two_source_dir("methods")?;
    let q = |pipeline: &str| dana(&dir, &["q", "orders.csv", pipeline]);

    assert_eq!(q("|> where(.order_id > 1) |> count()")?, "2\n");
    assert_eq!(q("|> sum(.amount)")?, "21\n");
    let profile = q("|> profile()")?;
    assert!(
        profile.starts_with("Dataset Profile (3 rows, 3 cols)"),
        "{profile}"
    );

    let literal = dana(
        &dir,
        &["q", "customers.csv", r#"|> where(.tier != "x |> count()")"#],
    )?;
    assert!(
        literal.contains("gold") && literal.contains("silver"),
        "{literal}"
    );

    let tagged = dana(
        &dir,
        &[
            "q",
            "customers.csv",
            r#"|> where(.email == "ann@example.com") |> count()"#,
        ],
    )?;
    assert_eq!(tagged, "[REDACTED:pii]\n");

    let not_last = q("|> count() |> limit(1)")
        .err()
        .ok_or("`count()` before another stage must fail")?;
    assert!(
        not_last.contains("unknown table pipeline verb `count`")
            && not_last.contains("`.count()` is a `Table` method"),
        "{not_last}"
    );

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn with_joins_a_second_source_and_keeps_its_tags() -> TestResult {
    let dir = two_source_dir("join")?;
    let joined = dana(
        &dir,
        &[
            "q",
            "orders.csv",
            "--with",
            "customers=customers.csv",
            "|> join_many_to_one(customers, on: .customer_id) |> limit(3)",
        ],
    )?;
    for cell in ["amount", "tier", "gold", "silver", "[REDACTED:pii]"] {
        assert!(joined.contains(cell), "missing `{cell}`: {joined}");
    }
    assert!(!joined.contains("@example.com"), "{joined}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn with_takes_the_source_after_the_first_equals_and_names_schemas_apart() -> TestResult {
    let dir = two_source_dir("paths")?;
    for with in [
        "--with=s=dir/region=West/a.csv",
        "--with=s=archive/orders.csv",
    ] {
        let out = dana(
            &dir,
            &[
                "q",
                "orders.csv",
                with,
                "|> join_one(s, on: .order_id) |> where(.order_id == 2)",
            ],
        )?;
        assert!(
            out.contains("carrier") && out.contains("dhl"),
            "{with}: {out}"
        );
    }

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn with_rejects_rows_keywords_and_repeated_names() -> TestResult {
    let dir = two_source_dir("names")?;
    for name in ["rows", "where"] {
        let with = format!("{name}=customers.csv");
        let (code, stdout, stderr) = main_exit_run(
            &dir,
            &["q"],
            &["orders.csv", "--with", &with, "|> limit(1)"],
        )?;
        assert_eq!((code, stdout.as_str()), (Some(2), ""), "{name}: {stderr}");
        assert!(
            stderr.contains(&format!("`--with` name `{name}`")),
            "{name}: {stderr}"
        );
    }

    let (code, stdout, stderr) = main_exit_run(
        &dir,
        &["q"],
        &[
            "orders.csv",
            "--with",
            "c=customers.csv",
            "--with",
            "c=customers.csv",
            "|> limit(1)",
        ],
    )?;
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(
        stderr.contains("`--with` name `c` is given twice"),
        "{stderr}"
    );

    fs::remove_dir_all(&dir)?;
    Ok(())
}

const ROW_USERS_CSV: &str = "id,ssn,dept\n1,123-45-6789,History\n2,234-56-7890,Physics\n";

const ROW_REPL_SESSION: &str = r#"schema SecretRecord
  ssn: Text [pii]
  gpa: Decimal [ferpa]
  dept: Text
end
enum Contact
  Ssn(v: Text [pii])
  Dept(Text)
end
fn make_records() : Table(SecretRecord)
  table
    | ssn           | gpa  | dept      |
    | "999-88-7777" | 3.95 | "History" |
  end
end
make_records().first!
Some(make_records().first!)
[make_records().first!]
(make_records().first!, 1)
Ssn("999-88-7777")
Dept("History")
"#;

fn row_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = main_exit_dir(&format!("row_{tag}"))?;
    fs::write(dir.join("users.csv"), ROW_USERS_CSV)?;
    Ok(dir)
}

fn repl_session(dir: &Path, args: &[&str], session: &str) -> Result<String, Box<dyn Error>> {
    use std::io::Write as _;
    let mut child = Command::new(env!("CARGO_BIN_EXE_dana"))
        .arg("repl")
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("repl stdin was not piped")?
        .write_all(session.as_bytes())?;
    let out = child.wait_with_output()?;
    Ok(format!(
        "{}{}",
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?
    ))
}

#[test]
fn row_value_redacts_tagged_columns_in_every_query_format() -> TestResult {
    let dir = row_dir("q")?;
    assert_eq!(
        dana(&dir, &["q", "users.csv", "rows.first!"])?,
        "(id: 1, ssn: [REDACTED:pii], dept: \"History\")\n"
    );
    for format in ["csv", "jsonl", "json"] {
        let out = dana(&dir, &["q", "users.csv", "rows.first!", "--format", format])?;
        assert!(
            out.contains("ssn: [REDACTED:pii]") && !out.contains("123-45-6789"),
            "{format}: {out}"
        );
    }
    dana(
        &dir,
        &[
            "q",
            "users.csv",
            "rows.first!",
            "--format",
            "json",
            "--out",
            "row.json",
        ],
    )?;
    let exported = fs::read_to_string(dir.join("row.json"))?;
    assert!(
        exported.contains("ssn: [REDACTED:pii]") && !exported.contains("123-45-6789"),
        "{exported}"
    );

    assert_eq!(
        dana(
            &dir,
            &["q", "users.csv", "rows.first!", "--show-sensitive", "pii"]
        )?,
        "(id: 1, ssn: \"123-45-6789\", dept: \"History\")\n"
    );
    assert_eq!(
        dana(
            &dir,
            &[
                "q",
                "users.csv",
                "(rows |> where(.ssn == \"123-45-6789\")).first!"
            ]
        )?,
        "[REDACTED:pii]\n"
    );
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn repl_redacts_tagged_fields_of_rows_and_enum_payloads() -> TestResult {
    let dir = main_exit_dir("row_repl")?;
    let row = "(ssn: [REDACTED:pii], gpa: [REDACTED:ferpa], dept: \"History\")";

    let hidden = repl_session(&dir, &[], ROW_REPL_SESSION)?;
    assert!(
        hidden.ends_with(&format!(
            "{row}\n{row}\n[{row}]\n({row}, 1)\nSsn([REDACTED:pii])\nDept(\"History\")\n"
        )),
        "{hidden}"
    );
    assert!(
        !hidden.contains("999-88-7777") && !hidden.contains("3.95"),
        "{hidden}"
    );

    let shown = repl_session(&dir, &["--show-sensitive", "pii"], ROW_REPL_SESSION)?;
    let row = "(ssn: \"999-88-7777\", gpa: [REDACTED:ferpa], dept: \"History\")";
    assert!(
        shown.ends_with(&format!(
            "{row}\n{row}\n[{row}]\n({row}, 1)\nSsn(\"999-88-7777\")\nDept(\"History\")\n"
        )),
        "{shown}"
    );
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn kernel_cell_redacts_tagged_fields_of_a_row_value() -> TestResult {
    use dana::formats::json::to_json_compact;
    use dana::kernel::KernelConfig;
    use dana::kernel::dag::{CellKind, CellSpec, KernelEngine};

    let dir = row_dir("kernel")?;
    let mut engine = KernelEngine::new(KernelConfig {
        work_dir: dir.clone(),
        ..KernelConfig::default()
    })?;
    let cells = [
        (
            "schema",
            "schema User\n  id: Int\n  ssn: Text [pii]\n  dept: Text\nend",
        ),
        (
            "load",
            "(users, _) = try files.read_csv(\"users.csv\", as: User)",
        ),
        ("row", "users.first!"),
    ];
    engine
        .upsert_cells(
            cells
                .iter()
                .map(|(id, source)| CellSpec {
                    id: (*id).to_string(),
                    kind: CellKind::Code,
                    source: (*source).to_string(),
                    order: None,
                    db: None,
                    result_var: None,
                })
                .collect(),
        )
        .map_err(|e| format!("{e:?}"))?;
    engine.run_cells(None).map_err(|e| format!("{e:?}"))?;

    let state = to_json_compact(&engine.state_to_json());
    assert!(
        state.contains(r#""value":{"id":1,"ssn":"[REDACTED:pii]","dept":"History"}"#),
        "{state}"
    );
    assert!(!state.contains("123-45-6789"), "{state}");
    fs::remove_dir_all(&dir)?;
    Ok(())
}

const ORDERS_PREVIEW: &str = "\
| order_id | customer_id | amount |
| -------- | ----------- | ------ |
| 1        | 10          | 5      |
| 2        | 11          | 7      |
| 3        | 10          | 9      |
(3 rows, 3 cols)
";

fn first_touch_run(
    dir: &Path,
    args: &[&str],
    stdin: Stdio,
) -> Result<(Option<i32>, String, String), Box<dyn Error>> {
    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(dir)
        .args(args)
        .stdin(stdin)
        .output()?;
    Ok((
        out.status.code(),
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    ))
}

#[test]
fn q_with_only_a_source_argument_previews_it() -> TestResult {
    let dir = two_source_dir("q_preview")?;

    let (code, stdout, stderr) = first_touch_run(&dir, &["q", "orders.csv"], Stdio::null())?;
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), ORDERS_PREVIEW),
        "{stderr}"
    );

    let (code, stdout, stderr) = first_touch_run(&dir, &["q", "archive/*.csv"], Stdio::null())?;
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stdout.contains("| 2        | dhl     |"), "{stdout}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn q_with_only_a_pipeline_still_reads_stdin() -> TestResult {
    let dir = two_source_dir("q_stdin")?;
    for (pipeline, row) in [
        ("|> limit(1)", "| 1        | 10          | 5      |"),
        (
            "derive(d: .amount * 2) |> limit(1)",
            "| 1        | 10          | 5      | 10 |",
        ),
    ] {
        let orders = fs::File::open(dir.join("orders.csv"))?;
        let (code, stdout, stderr) = first_touch_run(&dir, &["q", pipeline], orders.into())?;
        assert_eq!(code, Some(0), "{pipeline}: {stderr}");
        assert!(stdout.contains(row), "{pipeline}: {stdout}");
        assert!(stdout.contains("(1 rows, "), "{pipeline}: {stdout}");
    }
    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn q_arguments_map_to_a_source_a_stdin_pipeline_or_usage() -> TestResult {
    let dir = two_source_dir("q_map")?;
    let map = |positionals: &[&str], stdin_is_tty: bool| {
        let positionals: Vec<String> = positionals.iter().map(ToString::to_string).collect();
        dana::cli::query::map_query_args(None, &positionals, &dir, stdin_is_tty)
    };
    let pair = |source: &str, pipeline: &str| Some((source.to_string(), pipeline.to_string()));

    assert_eq!(map(&["|> limit(1)"], true), None);
    assert_eq!(map(&[], true), None);
    assert_eq!(map(&["|> limit(1)"], false), pair("-", "|> limit(1)"));
    assert_eq!(map(&[""], false), pair("-", ""));
    assert_eq!(map(&["empty?"], false), pair("-", "empty?"));
    for source in ["orders.csv", "archive/*.csv", "shop.db::orders"] {
        assert_eq!(map(&[source], true), pair(source, ""), "{source}");
    }
    assert_eq!(
        map(&["orders.csv", "|> limit(1)"], true),
        pair("orders.csv", "|> limit(1)")
    );

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_bare_source_argument_opens_peek_with_its_redaction_and_policy_check() -> TestResult {
    let dir = two_source_dir("bare_peek")?;

    let (code, stdout, stderr) = first_touch_run(&dir, &["customers.csv"], Stdio::null())?;
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stdout.starts_with("dana peek | customers.csv | 2 rows x 3 cols | tags:[pii]"),
        "{stdout}"
    );
    assert!(
        stdout.contains("| 10          | gold   | [REDACTED:pii] |"),
        "{stdout}"
    );
    assert!(!stdout.contains("example.com"), "{stdout}");
    let peek = first_touch_run(&dir, &["peek", "customers.csv"], Stdio::null())?;
    assert_eq!(peek, (Some(0), stdout, String::new()));

    fs::write(
        dir.join("dana.policy"),
        "version 1\nforbid repl_show_sensitive\n",
    )?;
    let (code, stdout, stderr) = first_touch_run(
        &dir,
        &["customers.csv", "--show-sensitive", "pii"],
        Stdio::null(),
    )?;
    assert_eq!((code, stdout.as_str()), (Some(1), ""), "{stderr}");
    assert!(stderr.contains("forbids `--show-sensitive`"), "{stderr}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_command_word_wins_over_a_file_of_the_same_name() -> TestResult {
    let dir = two_source_dir("cmd_word")?;
    fs::write(dir.join("check"), SHIPMENTS)?;
    fs::write(dir.join("q"), SHIPMENTS)?;

    let (code, stdout, stderr) = first_touch_run(&dir, &["check"], Stdio::null())?;
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(stderr.starts_with("dana check: "), "{stderr}");

    let (code, stdout, stderr) = first_touch_run(&dir, &["q"], Stdio::null())?;
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(stderr.starts_with("usage: dana q "), "{stderr}");

    let (code, stdout, stderr) = first_touch_run(&dir, &["chekc"], Stdio::null())?;
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{stderr}");
    assert!(
        stderr.starts_with("dana: unknown command `chekc`\n\ndana — "),
        "{stderr}"
    );

    fs::remove_dir_all(&dir)?;
    Ok(())
}

const GRAD_ORDERS: &str = "order_id,customer_id,email,region,amount_cents\n\
1,10,ann@example.com,East,100\n\
2,11,bob@example.com,West,250\n\
3,10,cy@example.com,East,50\n\
4,12,di@example.com,North,75\n\
5,11,ed@example.com,South,300\n\
6,12,flo@example.com,West,125\n";

const GRAD_CUSTOMERS: &str = "customer_id,tier,ssn\n\
10,gold,123-45-6789\n\
11,silver,234-56-7890\n\
12,gold,345-67-8901\n";

fn graduate_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = main_exit_dir(&format!("grad_{tag}"))?;
    fs::write(dir.join("orders.csv"), GRAD_ORDERS)?;
    fs::write(dir.join("customers.csv"), GRAD_CUSTOMERS)?;
    fs::write(dir.join("hdr.csv"), "Order ID,Amount\n1,5\n2,7\n")?;
    Ok(dir)
}

fn graduate_query(
    dir: &Path,
    args: &[&str],
    script: &str,
) -> Result<(String, String), Box<dyn Error>> {
    let mut full = vec!["q"];
    full.extend_from_slice(args);
    full.extend_from_slice(&["--graduate", script]);
    let shown = dana(dir, &full)?;
    let text = fs::read_to_string(dir.join(script))?;
    assert!(!text.contains("1 + 1 == 2"), "{text}");
    assert!(!text.contains(&dir.display().to_string()), "{text}");
    for step in [
        &["format", "--check", script][..],
        &["check", script],
        &["test", script],
        &["test", "--oracle", script],
    ] {
        let (code, stdout, stderr) = first_touch_run(dir, step, Stdio::null())?;
        assert_eq!(code, Some(0), "dana {step:?}: {stdout}{stderr}\n{text}");
    }
    Ok((shown, text))
}

fn example_output(script: &str) -> Vec<&str> {
    script
        .split("_input) == ")
        .nth(1)
        .unwrap_or_default()
        .lines()
        .take_while(|line| line.trim() != "end")
        .collect()
}

#[test]
fn instant_stdlib_calls_graduate_with_imports() -> TestResult {
    let dir = graduate_dir("stdlib")?;
    fs::write(dir.join("dates.csv"), "start\n2025-09-12\n")?;
    let (shown, script) = graduate_query(
        &dir,
        &[
            "dates.csv",
            "|> derive(month: Date.month(.start), text: \"Text.replace\")",
            "--format",
            "csv",
        ],
        "dates.dana",
    )?;
    assert_eq!(shown, "start,month,text\n2025-09-12,9,Text.replace\n");
    assert!(script.contains("use Date\n"), "{script}");
    assert!(!script.contains("use Text\n"), "{script}");
    Ok(())
}

#[test]
fn a_graduated_query_reads_the_typed_path_prints_the_table_and_reports_a_missing_file() -> TestResult
{
    let dir = graduate_dir("table")?;
    let (shown, script) = graduate_query(
        &dir,
        &[
            "orders.csv",
            "group_by(.region) |> summarize(rev: sum(.amount_cents))",
        ],
        "by_region.dana",
    )?;
    assert!(
        script.contains("files.read_csv(\"orders.csv\", as: Orders)"),
        "{script}"
    );
    assert!(example_output(&script).len() > 2, "{script}");

    for engine in [&["run"][..], &["run", "--oracle"]] {
        let (code, stdout, stderr) = main_exit_run(&dir, engine, &["by_region.dana"])?;
        assert_eq!(code, Some(0), "{engine:?}: {stderr}");
        assert!(
            stdout.lines().count() == 6 && shown.starts_with(&stdout),
            "{engine:?} printed:\n{stdout}\nthe query printed:\n{shown}"
        );
    }

    fs::remove_file(dir.join("orders.csv"))?;
    let (code, stdout, stderr) = main_exit_run(&dir, &["run"], &["by_region.dana"])?;
    assert_eq!((code, stdout.as_str()), (Some(1), ""), "{stderr}");
    assert!(stderr.contains("orders.csv"), "{stderr}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_graduated_example_matches_the_filter_and_holds_no_tagged_source_value() -> TestResult {
    let dir = graduate_dir("filter")?;
    let (_, script) = graduate_query(
        &dir,
        &["orders.csv", "|> where(.region == \"East\")"],
        "east.dana",
    )?;
    let expected = example_output(&script);
    assert!(
        expected.len() > 2 && expected[2..].iter().all(|row| row.contains("\"East\"")),
        "{script}"
    );
    for email in ["ann@", "bob@", "cy@", "di@", "ed@", "flo@"] {
        assert!(!script.contains(email), "`{email}` leaked into:\n{script}");
    }

    let (code, stdout, stderr) = main_exit_run(&dir, &["run"], &["east.dana"])?;
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stdout.contains("| 1        | 10          | [REDACTED] | East   | 100          |"),
        "{stdout}"
    );
    assert!(!stdout.contains("@example.com"), "{stdout}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_trailing_count_graduates_as_a_method_with_a_scalar_example() -> TestResult {
    let dir = graduate_dir("count")?;
    let (shown, script) = graduate_query(
        &dir,
        &["orders.csv", "|> where(.amount_cents > 60) |> count()"],
        "big.dana",
    )?;
    assert_eq!(shown, "5\n");
    assert!(
        script.contains("(rows |> where(.amount_cents > 60)).count()"),
        "{script}"
    );
    let expected = example_output(&script);
    assert!(
        expected.len() == 1 && expected[0].parse::<u32>().is_ok(),
        "{script}"
    );

    let (code, stdout, stderr) = main_exit_run(&dir, &["run"], &["big.dana"])?;
    assert_eq!((code, stdout.as_str()), (Some(0), "5\n"), "{stderr}");

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_two_source_query_graduates_with_two_reads() -> TestResult {
    let dir = graduate_dir("join")?;
    let (shown, script) = graduate_query(
        &dir,
        &[
            "orders.csv",
            "--with",
            "customers=customers.csv",
            "|> join_many_to_one(customers, on: .customer_id) |> select(.order_id, .tier)",
        ],
        "tiers.dana",
    )?;
    for read in [
        "files.read_csv(\"orders.csv\", as: Orders)",
        "files.read_csv(\"customers.csv\", as: Customers)",
    ] {
        assert!(script.contains(read), "missing `{read}`:\n{script}");
    }
    assert!(example_output(&script).len() > 2, "{script}");
    assert!(!script.contains("-6789"), "{script}");

    let (code, stdout, stderr) = main_exit_run(&dir, &["run"], &["tiers.dana"])?;
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stdout.lines().count() == 8 && shown.starts_with(&stdout),
        "{stdout}\n{shown}"
    );

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn graduating_a_source_with_a_renamed_header_uses_its_source_name() -> TestResult {
    let dir = graduate_dir("hdr")?;

    let (_, script) = graduate_query(&dir, &["hdr.csv", "|> limit(1)"], "q.dana")?;
    assert!(
        script.contains(r#"order_id: Int from "Order ID""#),
        "{script}"
    );

    let said = repl_session(
        &dir,
        &[],
        "h = untyped.read_csv(\"hdr.csv\")\n:graduate repl.dana\n",
    )?;
    assert!(said.contains("graduated"), "{said}");

    let loaded = dana::formats::glob::load_instant_source("hdr.csv", &dir, &Default::default())?;
    let mut keys = std::io::Cursor::new(b"ejq".to_vec());
    let mut screen = Vec::new();
    let ejected = dana::cli::peek::run_peek_with_io(
        &loaded,
        &dana::core::syntax::TagSet::empty(),
        Some(&dir.join("peek.dana")),
        100,
        30,
        &mut keys,
        &mut screen,
    );
    assert_eq!(ejected, Ok(Some(dir.join("peek.dana"))));
    for script in ["q.dana", "repl.dana", "peek.dana"] {
        let contents = fs::read_to_string(dir.join(script))?;
        assert!(
            contents.contains(r#"order_id: Int from "Order ID""#),
            "{script}"
        );
        let (code, stdout, stderr) = main_exit_run(&dir, &["run"], &[script])?;
        assert_eq!(code, Some(0), "{stderr}");
        assert!(
            stdout.lines().any(|line| {
                line.split('|')
                    .nth(1)
                    .is_some_and(|cell| cell.trim() == "1")
            }),
            "{stdout}"
        );
    }

    fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn a_postgres_source_is_refused_without_its_password_or_full_uri() -> TestResult {
    use dana::formats::glob::{LoadedSource, SourceKind};
    use dana::formats::infer::InferredSchema;

    let dir = graduate_dir("pg")?;
    let uri = "postgres://app:hunter2@127.0.0.1:1/shop?password=hunter2";
    let loaded = LoadedSource {
        spec: format!("{uri}::orders"),
        kind: SourceKind::PostgresTable {
            uri: uri.to_string(),
            table: "orders".to_string(),
        },
        schema_name: "Orders".to_string(),
        inferred: InferredSchema {
            name: "Orders".to_string(),
            rows_sampled: 0,
            cols: Vec::new(),
        },
        table: std::sync::Arc::new(dana::vm::VmTable::empty()),
    };
    let refused = dana::cli::graduate::GraduateSource::from_loaded("rows", &loaded, None);
    let said = refused.err().ok_or("a Postgres source graduated")?;
    assert!(
        said.contains("`db.table(Schema)`") && said.contains("--db Name=URI"),
        "{said}"
    );
    assert!(
        said.contains("postgres://[REDACTED:secret]@127.0.0.1:1/shop`"),
        "{said}"
    );

    let server = dana::mcp::McpServer::new(dana::mcp::McpConfig {
        work_dir: dir.clone(),
        ..Default::default()
    });
    let request = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"graduate_script","arguments":{{"source":"{uri}::orders"}}}}}}"#
    );
    let reply = server
        .handle_json_line(&request)
        .map(|r| dana::formats::json::to_json_compact(&r))
        .ok_or("no MCP reply")?;
    assert!(reply.contains(r#""isError":true"#), "{reply}");

    let (code, stdout, stderr) = first_touch_run(
        &dir,
        &["q", &loaded.spec, "|> limit(1)", "--graduate", "pg.dana"],
        Stdio::null(),
    )?;
    assert_eq!((code, stdout.as_str()), (Some(1), ""), "{stderr}");

    for text in [&said, &reply, &stderr] {
        assert!(!text.contains("hunter2") && !text.contains(uri), "{text}");
    }
    assert!(!dir.join("pg.dana").exists());

    fs::remove_dir_all(&dir)?;
    Ok(())
}
