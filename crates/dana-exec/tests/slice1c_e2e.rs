#![forbid(unsafe_code)]

use dana_core::frontend::check_source_with_export;
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("dana_slice1c_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let dir = fs::canonicalize(&dir)?;
        Ok(Self { path: dir })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn run_dana(args: &[&str], cwd: &Path) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_dana")));
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_LOCK")
        .env_remove("DANA_POLICY")
        .args(args)
        .current_dir(cwd);
    Ok(cmd.output()?)
}

fn expect_ok(out: &Output, label: &str) -> Result<String, Box<dyn Error>> {
    if !out.status.success() {
        return Err(format!(
            "{label} failed ({}): stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn expect_err(out: &Output, label: &str) -> Result<String, Box<dyn Error>> {
    if out.status.success() {
        return Err(format!(
            "{label} unexpectedly succeeded: stdout={}",
            String::from_utf8_lossy(&out.stdout)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn slice1c_e2e_temporal_text_math_try_parse_and_format() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("ops")?;
    fs::write(
        dir.path.join("events.csv"),
        "id,day,ts,dur,raw_num,raw_dec,raw_flt,raw_bool,raw_date,raw_ts,label,amt,score\n\
         1,2024-02-29,1969-12-31T23:59:59.999999Z,PT10S,42,-12.5,0.1,true,2024-02-29,1970-01-01T00:00:00.5Z,aé🚀z,-7.50,-0.5\n\
         2,1970-01-01,2024-02-29T13:15:00Z,-PT5S,=CMD(),bad,NaN,True,2023-02-29,bad,hello-world,1.20,1.2\n",
    )?;
    fs::write(
        dir.path.join("schema.lock"),
        "\
file \"events.csv\" {
  row []
  order []
  id: bigint []
  day: date []
  ts: timestamptz []
  dur: duration_us []
  raw_num: text []
  raw_dec: text []
  raw_flt: text []
  raw_bool: text []
  raw_date: text []
  raw_ts: text []
  label: text []
  amt: numeric []
  score: double []
  key(.id)
}
",
    )?;
    fs::write(
        dir.path.join("dana.policy"),
        "allow read file \"events.csv\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
    )?;
    let program = r#"schema Event {
  id: Int
  day: Date
  ts: Timestamp
  dur: Duration
  raw_num: Text
  raw_dec: Text
  raw_flt: Text
  raw_bool: Text
  raw_date: Text
  raw_ts: Text
  label: Text
  amt: Decimal
  score: Float
  key(.id)
}

source events = file("events.csv", extra_columns: reject) as Event

pipeline computed = events.ok
  |> derive(
    next_day: .day + 1,
    day_diff: (.day + 5) - .day,
    shifted_ts: .ts + .dur,
    neg_dur: -.dur,
    y: .day.year,
    m: .day.month,
    d: .day.day,
    h: .ts.hour,
    w: .day.dow,
    td: .ts.date,
    up: .label.upper,
    n_chars: .label.len,
    sw: .label.starts_with("aé"),
    ew: .label.ends_with("world"),
    rep: .label.replace("-", "_"),
    sl: .label.slice(1, 2),
    sp: .label.split("-", 1),
    rem_i: (-7) % 3,
    rem_d: .amt % 2.00,
    abs_i: (-5).abs,
    abs_d: .amt.abs,
    abs_f: .score.abs,
    fl_d: .amt.floor,
    cl_d: .amt.ceil,
    fl_f: .score.floor,
    cl_f: .score.ceil,
    p_i: try_parse_int(.raw_num),
    p_d: try_parse_decimal(.raw_dec),
    p_f: try_parse_float(.raw_flt),
    p_b: try_parse_bool(.raw_bool),
    p_dt: try_parse_date(.raw_date),
    p_ts: try_parse_timestamp(.raw_ts)
  )

pipeline safe_out = computed
  |> derive(safe_val: "${.p_i ?? -1}")
  |> select(.id, .safe_val, .y, .m, .d, .h, .w, .n_chars, .rem_i, .abs_i)

sink out = file("out.csv", sanitize_formulas: true, allows: []) from safe_out

test "slice1c offline parity" {
  fake_file(events, table {
    | id | day | ts | dur | raw_num | raw_dec | raw_flt | raw_bool | raw_date | raw_ts | label | amt | score |
    | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
    | 1 | Date("2024-02-29") | Timestamp("1969-12-31T23:59:59.999999Z") | Duration("PT10S") | "42" | "-12.5" | "0.1" | "true" | "2024-02-29" | "1970-01-01T00:00:00.5Z" | "aé🚀z" | -7.50 | -0.5f |
  })
  assert table(safe_out) == table {
    | id | safe_val | y | m | d | h | w | n_chars | rem_i | abs_i |
    | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
    | 1 | "42" | 2024 | 2 | 29 | 23 | 4 | 4 | -1 | 5 |
  }
  assert "aaa".replace("aa", "b") == "ba"
  assert "abc".replace("", "X") == "abc"
  assert "aé🚀z".slice(1, 2) == "é🚀"
  assert "a,b,".split(",", 2) == ""
  assert "a,b".split("", 0) == none
  assert (-9223372036854775807 - 1) % -1 == 0
  assert (-0.5f).ceil == 0.0f
}
"#;
    let prog_path = dir.path.join("job.dana");
    fs::write(&prog_path, program)?;

    expect_ok(
        &run_dana(
            &[
                "check",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "check",
    )?;
    let fmt1 = expect_ok(&run_dana(&["format", "job.dana"], &dir.path)?, "fmt1")?;
    fs::write(dir.path.join("job_fmt.dana"), &fmt1)?;
    let fmt2 = expect_ok(&run_dana(&["format", "job_fmt.dana"], &dir.path)?, "fmt2")?;
    assert_eq!(fmt1, fmt2);
    expect_ok(
        &run_dana(
            &[
                "test",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "test",
    )?;
    expect_ok(
        &run_dana(
            &[
                "run",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
                "--allow-export",
            ],
            &dir.path,
        )?,
        "run",
    )?;
    let csv = fs::read_to_string(dir.path.join("out.csv"))?;
    assert!(csv.contains("1,42,2024,2,29,23,4,4,-1,5"), "csv:\n{csv}");
    assert!(
        csv.contains("2,\"'-1\",1970,1,1,13,4,11,-1,5"),
        "csv:\n{csv}"
    );
    Ok(())
}

#[test]
fn contextual_column_names_never_collide_with_slice1c_methods() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("ctx_cols")?;
    fs::write(
        dir.path.join("schema.lock"),
        "\
file \"cols.csv\" {
  row []
  order []
  year: bigint []
  month: bigint []
  day: bigint []
  hour: bigint []
  dow: bigint []
  date: date []
  upper: text []
  len: bigint []
  abs: bigint []
  floor: numeric []
  ceil: numeric []
  starts_with: text []
  ends_with: text []
  replace: text []
  slice: text []
  split: text []
  extra_columns: text []
  reject: text []
  ignore: text []
  quarantine: text []
}
",
    )?;
    fs::write(
        dir.path.join("dana.policy"),
        "allow read file \"cols.csv\" []\n",
    )?;
    let program = r#"schema Row {
  year: Int
  month: Int
  day: Int
  hour: Int
  dow: Int
  date: Date
  upper: Text
  len: Int
  abs: Int
  floor: Decimal
  ceil: Decimal
  starts_with: Text
  ends_with: Text
  replace: Text
  slice: Text
  split: Text
  extra_columns: Text
  reject: Text
  ignore: Text
  quarantine: Text
}

source rows = file("cols.csv") as Row
pipeline p = rows.ok
  |> derive(
    y: .date.year + .year,
    u: .upper.upper,
    a: .abs.abs,
    f: .floor.floor,
    c: .ceil.ceil
  )
  |> select(.y, .u, .a, .f, .c)

test "contextual names work" {
  fake_file(rows, table {
    | year | month | day | hour | dow | date | upper | len | abs | floor | ceil | starts_with | ends_with | replace | slice | split | extra_columns | reject | ignore | quarantine |
    | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
    | 1 | 2 | 3 | 4 | 5 | Date("2025-01-02") | "hi" | 2 | -3 | 1.50 | 1.50 | "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" |
  })
  assert table(p) == table {
    | y | u | a | f | c |
    | --- | --- | --- | --- | --- |
    | 2026 | "HI" | 3 | 1.0 | 2.0 |
  }
}
"#;
    fs::write(dir.path.join("job.dana"), program)?;
    expect_ok(
        &run_dana(
            &[
                "check",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "check",
    )?;
    expect_ok(
        &run_dana(
            &[
                "test",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "test",
    )?;
    Ok(())
}

#[test]
fn extra_columns_modes_supported_at_live_runtime() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("extra_cols")?;
    fs::write(
        dir.path.join("in.csv"),
        "id,extra_col\n1,ignored\n2,also_extra\n",
    )?;
    fs::write(
        dir.path.join("schema.lock"),
        "file \"in.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
    )?;
    fs::write(
        dir.path.join("dana.policy"),
        "allow read file \"in.csv\" []\n",
    )?;

    for mode in ["reject", "ignore", "quarantine"] {
        let prog = format!(
            r#"schema S {{ id: Int }}
source s = file("in.csv", extra_columns: {mode}) as S
pipeline ok_cnt = s.ok |> summarize(n: count())
pipeline bad_cnt = s.bad |> summarize(n: count())
sink out_ok = stdout from ok_cnt
sink out_bad = stdout from bad_cnt
test "offline works" {{
  fake_file(s, table {{ | id | | --- | | 1 | }})
  assert table(ok_cnt) == table {{ | n | | --- | | 1 | }}
}}
"#
        );
        let name = format!("job_{mode}.dana");
        fs::write(dir.path.join(&name), &prog)?;
        expect_ok(
            &run_dana(
                &[
                    "check",
                    &name,
                    "--policy",
                    "dana.policy",
                    "--lock",
                    "schema.lock",
                ],
                &dir.path,
            )?,
            "check",
        )?;
        let exp = expect_ok(
            &run_dana(
                &[
                    "explain",
                    &name,
                    "--policy",
                    "dana.policy",
                    "--lock",
                    "schema.lock",
                ],
                &dir.path,
            )?,
            "explain",
        )?;
        if mode != "reject" {
            assert!(
                exp.contains(&format!("extra_columns: {mode}")),
                "explain missing mode {mode}: {exp}"
            );
        }
        let fmt1 = expect_ok(&run_dana(&["format", &name], &dir.path)?, "fmt")?;
        if mode != "reject" {
            assert!(fmt1.contains(&format!("extra_columns: {mode}")));
        }
        expect_ok(
            &run_dana(
                &[
                    "test",
                    &name,
                    "--policy",
                    "dana.policy",
                    "--lock",
                    "schema.lock",
                ],
                &dir.path,
            )?,
            "test",
        )?;
        let run_out = run_dana(
            &[
                "run",
                &name,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
            ],
            &dir.path,
        )?;
        let dry_out = run_dana(
            &[
                "dry-run",
                &name,
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
            ],
            &dir.path,
        )?;
        if mode == "reject" {
            let err = expect_err(&run_out, "run reject")?;
            assert!(
                err.contains("column count mismatch"),
                "unexpected reject err: {err}"
            );
            assert!(!err.contains("extra_col"), "leaked raw extra header: {err}");
            let derr = expect_err(&dry_out, "dry-run reject")?;
            assert!(
                derr.contains("column count mismatch"),
                "unexpected dry reject err: {derr}"
            );
        } else if mode == "ignore" {
            let stdout = expect_ok(&run_out, "run ignore")?;
            assert!(
                stdout.contains("== out_ok ==\nn\n2\n") && stdout.contains("== out_bad ==\nn\n0\n"),
                "stdout:\n{stdout}"
            );
            expect_ok(&dry_out, "dry-run ignore")?;
        } else {
            let stdout = expect_ok(&run_out, "run quarantine")?;
            assert!(
                stdout.contains("== out_ok ==\nn\n0\n") && stdout.contains("== out_bad ==\nn\n2\n"),
                "stdout:\n{stdout}"
            );
            expect_ok(&dry_out, "dry-run quarantine")?;
        }
    }
    Ok(())
}

#[test]
fn sqlite_pushdown_falls_back_cleanly_to_vm_for_slice1c_ops() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("sqlite_vm")?;
    let db_path = dir.path.join("app.db");
    let db_str = db_path.to_str().ok_or("utf8")?;
    let conn = SqliteConn::open_nofollow(db_str, SqliteOpenMode::ReadWriteCreate)?;
    conn.execute_batch(
        "CREATE TABLE items (id INTEGER PRIMARY KEY NOT NULL, label TEXT NOT NULL, n INTEGER NOT NULL);
         INSERT INTO items VALUES (1, 'a-b', -7), (2, 'c-d', 10);",
    )?;
    drop(conn);
    fs::write(
        dir.path.join("schema.lock"),
        "\
database App sqlite
table \"items\" {
  row []
  order []
  id: bigint []
  label: text [trusted]
  n: bigint []
  key(.id)
}
",
    )?;
    fs::write(
        dir.path.join("dana.policy"),
        "allow read db App \"items\" []\n",
    )?;
    let prog = r#"schema Item {
  id: Int
  label: Text
  n: Int
  key(.id)
}
source items = db(App, "items") as Item
pipeline p = items
  |> where(.label.starts_with("a") or (.n % 3) == 1)
  |> derive(
    u: .label.upper,
    k: .label.replace("-", "_"),
    p: .label.split("-", 1),
    a: .n.abs,
    r: .n % 3
  )
sink out = stdout from p
"#;
    fs::write(dir.path.join("job.dana"), prog)?;
    let explain = expect_ok(
        &run_dana(
            &[
                "explain",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "explain sqlite",
    )?;
    assert!(explain.contains("where") && explain.contains("derive"));
    let out = expect_ok(
        &run_dana(
            &[
                "run",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
                "--db",
                &format!("App={}", db_path.display()),
            ],
            &dir.path,
        )?,
        "run sqlite",
    )?;
    assert!(
        out.contains("A-B") && out.contains("a_b") && out.contains("C-D") && out.contains("c_d")
    );
    Ok(())
}

#[test]
fn try_parse_discharges_integrity_but_never_confidentiality() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        b"database Db sqlite\ntable \"raw_rows\" {\n  row []\n  order []\n  id: bigint []\n  raw: text [pii]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let pol_with_pii = parse_policy(
        b"allow read db Db \"raw_rows\" [pii]\nallow write file \"out.csv\" [pii]\nallow export file \"out.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let pol_no_pii_write = parse_policy(
        b"allow read db Db \"raw_rows\" [pii]\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;

    let ok_src = r#"schema Raw {
  id: Int
  raw: Text [pii]
  key(.id)
}
source s = db(Db, "raw_rows") as Raw
pipeline p = s
  |> derive(n: try_parse_int(.raw))
  |> derive(out: "${.n ?? 0}")
  |> select(.out)
sink dst = file("out.csv", private: true, allows: [pii]) from p
"#;
    check_source_with_export(ok_src.as_bytes(), &pol_with_pii, Some(&lock), true)
        .map_err(|d| format!("discharged sink should pass: {d:?}"))?;

    assert!(
        check_source_with_export(ok_src.as_bytes(), &pol_no_pii_write, Some(&lock), true).is_err(),
        "try_parse_int must not clear pii confidentiality"
    );

    let raw_src = r#"schema Raw {
  id: Int
  raw: Text [pii]
  key(.id)
}
source s = db(Db, "raw_rows") as Raw
pipeline p = s |> select(.raw)
sink dst = file("out.csv", private: true, allows: [pii]) from p
"#;
    assert!(
        check_source_with_export(raw_src.as_bytes(), &pol_with_pii, Some(&lock), true).is_err(),
        "raw untrusted text must still be denied on unsanitized csv sink"
    );
    Ok(())
}

#[test]
fn vm_oracle_parity_and_fallibility_guards() -> Result<(), Box<dyn Error>> {
    use dana_core::ir::{check::bottom, expr::annotate, *};
    use dana_core::oracle::scalar::eval_expr;
    use dana_exec::vm::batch::ColumnBatch;
    use dana_exec::vm::expr::{compile_expr, eval_expr_row, expr_can_error};

    let lit = |ty: ScalarTy, p: Payload| Expr {
        ty,
        label: bottom(),
        failure: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term: Term::Lit(Value(ty, p)),
    };
    let un = |op: Unary, x: Expr| {
        let mut e = Expr {
            ty: ScalarTy::required(Base::Int),
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Un(op, Box::new(x)),
        };
        assert_eq!(annotate(&mut e, &[]), Ok(()));
        e
    };
    let bin = |op: Binary, a: Expr, b: Expr| {
        let mut e = Expr {
            ty: ScalarTy::required(Base::Int),
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(op, Box::new(a), Box::new(b)),
        };
        assert_eq!(annotate(&mut e, &[]), Ok(()));
        e
    };
    let ter = |op: Ternary, a: Expr, b: Expr, c: Expr| {
        let mut e = Expr {
            ty: ScalarTy::required(Base::Text),
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Ter(op, Box::new(a), Box::new(b), Box::new(c)),
        };
        assert_eq!(annotate(&mut e, &[]), Ok(()));
        e
    };

    let int_l = |n: i64| lit(ScalarTy::required(Base::Int), Payload::Int(n));
    let dec_l = |n: i128| lit(ScalarTy::required(Base::Decimal), Payload::Decimal(n));
    let txt_l = |s: &str| lit(ScalarTy::required(Base::Text), Payload::Text(s.into()));
    let date_l = |d: i32| lit(ScalarTy::required(Base::Date), Payload::Date(d));
    let dur_l = |d: i64| lit(ScalarTy::required(Base::Duration), Payload::Duration(d));

    let fallible_cases = [
        un(Unary::Abs, int_l(i64::MIN)),
        un(Unary::Neg, dur_l(i64::MIN)),
        un(Unary::Floor, dec_l(-i128::MAX)),
        un(Unary::Ceil, dec_l(i128::MAX)),
        bin(Binary::Mod, int_l(1), int_l(0)),
        bin(Binary::Add, date_l(2_932_896), int_l(1)),
    ];
    let total_cases = [
        un(Unary::Upper, txt_l("aé")),
        un(Unary::Len, txt_l("aé🚀")),
        un(Unary::Year, date_l(19_782)),
        un(Unary::TryParseInt, txt_l("bad")),
        bin(Binary::StartsWith, txt_l("abc"), txt_l("a")),
        ter(Ternary::Replace, txt_l("abc"), txt_l(""), txt_l("x")),
        ter(Ternary::Slice, txt_l("aé🚀z"), int_l(1), int_l(2)),
        ter(Ternary::Split, txt_l("a,b"), txt_l(","), int_l(5)),
    ];

    let batch = ColumnBatch::from_cols(vec![], 1);
    for expr in &fallible_cases {
        assert!(expr_can_error(expr), "expected fallible: {expr:?}");
        let oracle = eval_expr(expr, &[], &[]).map(|v| v.1);
        let compiled = compile_expr(expr, &[]).map_err(|c| format!("{c:?}"))?;
        let vm = eval_expr_row(&compiled, &batch, 0);
        assert_eq!(vm, oracle);
        assert_eq!(vm, Err(Code::Arithmetic));
    }
    for expr in &total_cases {
        assert!(!expr_can_error(expr), "expected total: {expr:?}");
        let oracle = eval_expr(expr, &[], &[]).map(|v| v.1);
        let compiled = compile_expr(expr, &[]).map_err(|c| format!("{c:?}"))?;
        let vm = eval_expr_row(&compiled, &batch, 0);
        assert_eq!(vm, oracle);
        assert!(vm.is_ok());
    }
    Ok(())
}
