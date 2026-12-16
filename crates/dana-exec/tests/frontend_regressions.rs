#![forbid(unsafe_code)]

#[path = "common/repo.rs"]
mod repo;
#[path = "common/temp.rs"]
mod temp;
use dana_core::frontend::{
    check_source, format_source, json, lexer, literal, parse_source, parser,
};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{Request, Wire, decode, encode, hex};
use dana_exec::vm::fixtures::run_tests;
use repo::repo_root;
use std::fs;
use std::path::Path;
use std::process::Command;

fn check_err(src: &str, pol: &str, lock: Option<&str>, code: &str) -> Result<String, String> {
    let p = parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?;
    let l = match lock {
        Some(s) => Some(parse_lock(s.as_bytes()).map_err(|e| e.to_string())?),
        None => None,
    };
    match check_source(src.as_bytes(), &p, l.as_ref()) {
        Ok(_) => Err(format!("expected {code}, got ok")),
        Err(err) => {
            assert_eq!(err.code, code, "{}", err.render(Some(src)));
            Ok(err.render(Some(src)))
        }
    }
}

fn check_ok(
    src: &str,
    pol: &str,
    lock: Option<&str>,
) -> Result<dana_core::frontend::CheckedUnit, String> {
    let p = parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?;
    let l = match lock {
        Some(s) => Some(parse_lock(s.as_bytes()).map_err(|e| e.to_string())?),
        None => None,
    };
    check_source(src.as_bytes(), &p, l.as_ref())
        .map_err(|d| format!("unexpected check failure: {}", d.render(Some(src))))
}

#[test]
fn critical_json_decimal_lock_oracle_and_db_order_regressions() -> Result<(), String> {
    let program = "schema Item { amt: Decimal }
source items = file(\"items.jsonl\") as Item
";
    let unit = check_ok(
        program,
        "allow read file \"items.jsonl\" []
",
        Some(
            "file \"items.jsonl\" {
  row []
  order []
  amt: numeric []
}
",
        ),
    )?;
    let records = br#"{"amt":1.000000000000000001e-2147483648}
{"amt":1e2147483640}
{"amt":1.5000000000000000000000000000000000000000}
{"amt":0e999999999999999999999999999999}
"#;
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();
    let mut sinks = dana_exec::formats::StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut |batch| {
            accepted.push(batch);
            Ok(())
        },
        on_bad: &mut |batch| {
            rejected.push(batch);
            Ok(())
        },
    };
    dana_exec::formats::json_io::stream_jsonl_source(
        &records[..],
        &unit.program.sources[0],
        32,
        &mut sinks,
    )?;
    let rows = dana_exec::vm::batch::batches_to_rows(&accepted);
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0][0].render(), "((decimal false) 1500000000000000000)");
    assert_eq!(rows[1][0].render(), "((decimal false) 0)");
    let rows = dana_exec::vm::batch::batches_to_rows(&rejected);
    assert_eq!(rows.len(), 2);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row[0].render(), format!("((int false) {})", i + 1));
        assert_eq!(row[1].render(), "((text false) \"amt\")");
        assert_eq!(row[2].render(), "((text false) \"decode\")");
    }

    let secret_lock = "\
database HR postgres
table \"executive_comp\" {
  row [secret]
  order [secret]
  ceo_ssn: text [secret]
}
";
    let probe_src = "\
schema Probe { id: Int }
source s = db(HR, \"executive_comp\") as Probe
sink out = stdout from s
";
    let rendered = check_err(probe_src, "", Some(secret_lock), "E0203")?;
    assert!(
        !rendered.contains("ceo_ssn"),
        "unapproved lock leaked column name: {rendered}"
    );

    let probe_upsert = "\
schema Probe {
  id: Int
  key(.id)
}
source pub_in = file(\"pub.csv\") as Probe
sink up = db_upsert(HR, \"executive_comp\", key: .id) from pub_in.ok
";
    let combo_lock = "\
database HR postgres
table \"executive_comp\" {
  row [secret]
  order [secret]
  ceo_ssn: text [secret]
  id: bigint []
  key(.id)
}
file \"pub.csv\" {
  row []
  order []
  id: bigint []
  key(.id)
}
";
    let rendered_up = check_err(
        probe_upsert,
        "allow read file \"pub.csv\" []\n",
        Some(combo_lock),
        "E0203",
    )?;
    assert!(
        !rendered_up.contains("ceo_ssn"),
        "unapproved upsert leaked lock column: {rendered_up}"
    );

    let db_order_lock = "\
database App postgres
table \"users\" {
  row []
  order []
  email: text [pii, trusted]
  pub_id: bigint []
  key(.email)
  key(.pub_id)
}
";
    let db_order_src = "\
schema U {
  email: Text [pii]
  pub_id: Int
  key(.pub_id)
}
source users = db(App, \"users\") as U
pipeline pub_only = users |> select(.pub_id)
sink out = file(\"pub_out.parquet\") from pub_only
";
    check_err(
        db_order_src,
        "allow read db App \"users\" [pii]\nallow write file \"pub_out.parquet\" []\n",
        Some(db_order_lock),
        "E0201",
    )?;
    Ok(())
}

#[test]
fn critical_sink_floors_overlap_person_id_shadowing_and_cli_env() -> Result<(), String> {
    let lock_src = "\
database Main postgres
table \"clean_people\" {
  row []
  order []
  avg_val: numeric ? []
  fake_pid: bigint [person_id]
  key(.fake_pid)
}
table \"enrollments\" {
  row [pii]
  order [pii]
  credits: bigint [pii]
  enrollment_id: bigint [pii]
  program: text [trusted]
  student_id: bigint [pii]
  key(.enrollment_id)
}
table \"public_tbl\" {
  row []
  order []
  id: bigint []
  key(.id)
}
table \"students\" {
  row [pii]
  order [pii]
  student_id: bigint [pii, person_id]
  key(.student_id)
}
file \"pub.csv\" {
  row []
  order []
  id: bigint []
  val: numeric []
  key(.id)
}
file \"sec.csv\" {
  row [secret]
  order [secret]
  secret_x: bigint [secret]
}
";
    let base_pol = "\
allow read db Main \"enrollments\" [pii]
allow read db Main \"students\" [pii]
allow read file \"pub.csv\" []
allow read file \"sec.csv\" [secret]
allow write db Main \"clean_people\" [secret]
allow export db Main \"clean_people\" [secret]
allow write db Main \"public_tbl\" [secret]
allow export db Main \"public_tbl\" [secret]
allow write file \"pub.csv\" [pii]
allow export file \"pub.csv\" [pii]
allow write file \"out.parquet\" [pii]
allow export file \"out.parquet\" [pii]
";

    let abort_bit_upsert = "\
schema Pub {
  id: Int
  val: Decimal
  key(.id)
}
schema Sec { secret_x: Int [secret] }
source pub_in = file(\"pub.csv\") as Pub
source sec_in = file(\"sec.csv\") as Sec
pipeline side = sec_in.ok |> where((1 / .secret_x) == 1)
sink up = db_upsert(Main, \"public_tbl\", key: .id, allows: [secret]) from pub_in.ok |> select(.id)
";
    check_err(abort_bit_upsert, base_pol, Some(lock_src), "E0203")?;

    let launder_pid = "\
schema Pub {
  id: Int
  val: Decimal
  key(.id)
}
source pub_in = file(\"pub.csv\") as Pub
pipeline bad = pub_in.ok |> rename(fake_pid: .id, avg_val: .val)
sink up = db_upsert(Main, \"clean_people\", key: .fake_pid) from bad
";
    check_err(launder_pid, base_pol, Some(lock_src), "E0203")?;

    let overlap_src_sink = "\
schema Pub {
  id: Int
  val: Decimal
  key(.id)
}
source pub_in = file(\"pub.csv\") as Pub
sink w = file(\"pub.csv\") from pub_in.ok
";
    check_err(overlap_src_sink, base_pol, Some(lock_src), "E0203")?;

    let dup_sink = "\
schema Pub {
  id: Int
  val: Decimal
  key(.id)
}
source pub_in = file(\"pub.csv\") as Pub
sink w1 = file(\"out.parquet\") from pub_in.ok
sink w2 = file(\"out.parquet\") from pub_in.ok
";
    check_err(dup_sink, base_pol, Some(lock_src), "E0203")?;

    let relabel_locked_file = "\
schema Student {
  student_id: Int [pii]
  key(.student_id)
}
source s = db(Main, \"students\") as Student
pipeline p = s |> derive(val: 1.0) |> rename(id: .student_id)
sink w = file(\"pub.csv\", private: true, allows: [pii]) from p
";
    check_err(relabel_locked_file, base_pol, Some(lock_src), "E0203")?;

    let shadow_pid = "\
schema Student {
  student_id: Int [pii]
  key(.student_id)
}
schema Enrollment {
  enrollment_id: Int [pii]
  student_id: Int [pii]
  program: Text
  credits: Int [pii]
  key(.enrollment_id)
}
source students = db(Main, \"students\") as Student
source enrollments = db(Main, \"enrollments\") as Enrollment
pipeline out_pipe = students
  |> join_many(enrollments, on: .student_id)
  |> drop(.student_id)
  |> window(partition_by: [.program], order_by: [asc(.enrollment_id)], student_id: row_number())
  |> group_by(.program)
  |> summarize(total: sum(.credits))
  |> suppress_small_groups(min: 5, distinct_by: .student_id)
sink out = stdout from out_pipe
";
    check_err(shadow_pid, base_pol, Some(lock_src), "E0201")?;

    let int_round = "\
schema Student {
  student_id: Int [pii]
  key(.student_id)
}
source students = db(Main, \"students\") as Student
pipeline agg = students
  |> derive(exact: to_decimal(.student_id).round_to(0))
  |> group_by(.exact)
  |> summarize(n: count())
  |> suppress_small_groups(min: 5, distinct_by: .student_id)
  |> shuffle
sink out = stdout from agg
";
    let u_ir = check_ok(int_round, base_pol, Some(lock_src))?;
    let dig_ir = hex(&u_ir.digest);
    check_err(
        int_round,
        &format!(
            "{base_pol}allow release \"{dig_ir}\" sink out plan 3 \"suppression\" coarser [exact] [pii]\nallow release \"{dig_ir}\" sink out plan 4 \"shuffle\" [pii]\n"
        ),
        Some(lock_src),
        "E0201",
    )?;

    let cell_coarser = "\
schema Enrollment {
  enrollment_id: Int [pii]
  student_id: Int [pii]
  program: Text
  credits: Int [pii]
  key(.enrollment_id)
}
schema Student {
  student_id: Int [pii]
  key(.student_id)
}
source students = db(Main, \"students\") as Student
source enrollments = db(Main, \"enrollments\") as Enrollment
pipeline agg = students
  |> join_many(enrollments, on: .student_id)
  |> dedupe_by(.student_id)
  |> derive(band: bucket(.credits, 10))
  |> group_by(.band)
  |> summarize(n: count())
  |> suppress_small_cells(min: 5, distinct_by: .student_id, columns: [.n])
  |> shuffle
sink out = stdout from agg
";
    let u_cc = check_ok(cell_coarser, base_pol, Some(lock_src))?;
    let dig_cc = hex(&u_cc.digest);
    check_err(
        cell_coarser,
        &format!(
            "{base_pol}allow release \"{dig_cc}\" sink out plan 6 \"suppression\" coarser [band] [pii]\nallow release \"{dig_cc}\" sink out plan 7 \"shuffle\" [pii]\n"
        ),
        Some(lock_src),
        "E0201",
    )?;

    let dana_bin = Path::new(env!("CARGO_BIN_EXE_dana"));
    let tmp = temp::TempDir::new("cli-reg").map_err(|e| e.to_string())?;
    let host_pol = tmp.join("host.policy");
    let agent_pol = tmp.join("agent.policy");
    let lock_a = tmp.join("a.lock");
    let lock_b = tmp.join("b.lock");
    let prog_f = tmp.join("job.dana");
    fs::write(
        &host_pol,
        "forbid manual_declassify\nallow read db Main \"students\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(&agent_pol, "allow read db Main \"students\" [pii]\n").map_err(|e| e.to_string())?;
    fs::write(&lock_a, lock_src).map_err(|e| e.to_string())?;
    fs::write(&lock_b, lock_src).map_err(|e| e.to_string())?;
    fs::write(
        &prog_f,
        "schema S { student_id: Int [pii] key(.student_id) }\nsource s = db(Main, \"students\") as S\npipeline p = s |> declassify(.student_id, reason: \"try\")\nsink o = stdout from p\n",
    )
    .map_err(|e| e.to_string())?;

    let out_pol = Command::new(dana_bin)
        .args([
            "check",
            "--policy",
            agent_pol.to_str().ok_or("utf8")?,
            "--lock",
            lock_a.to_str().ok_or("utf8")?,
            prog_f.to_str().ok_or("utf8")?,
        ])
        .env("DANA_POLICY", &host_pol)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out_pol.status.success());
    assert!(String::from_utf8_lossy(&out_pol.stderr).contains("forbidden by host policy"));

    let out_lock = Command::new(dana_bin)
        .args([
            "check",
            "--policy",
            agent_pol.to_str().ok_or("utf8")?,
            "--lock",
            lock_b.to_str().ok_or("utf8")?,
            prog_f.to_str().ok_or("utf8")?,
        ])
        .env("DANA_LOCK", &lock_a)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!out_lock.status.success());
    assert!(String::from_utf8_lossy(&out_lock.stderr).contains("conflicting --lock"));
    Ok(())
}

#[test]
fn high_severity_templates_formatter_dos_and_wire_parity_regressions() -> Result<(), String> {
    assert!(parser::parse(Vec::new()).is_err());
    assert!(lexer::lex("test \"x\" { assert \u{202E} }").is_err());
    assert!(literal::parse_duration("PT0001S", None).is_err());
    assert!(literal::parse_usize("005", None).is_err());

    let deep_parens = format!(
        "test \"d\" {{ assert {}1{} == 1 }}\n",
        "(".repeat(400),
        ")".repeat(400)
    );
    assert!(parse_source(deep_parens.as_bytes()).is_err());
    let deep_json = format!("{}0{}", "[".repeat(400), "]".repeat(400));
    assert!(json::parse(&deep_json).is_err());

    let flat_chain = format!(
        "test \"flat\" {{ assert {} == 2000 }}\n",
        vec!["1"; 2000].join(" + ")
    );
    let formatted_flat = format_source(flat_chain.as_bytes()).map_err(|d| d.render(None))?;
    assert!(formatted_flat.contains("1 + 1"));

    let mut fn_dag = String::from("fn f0(x: Int) -> Int { x + 1 }\n");
    for i in 1..=30 {
        fn_dag.push_str(&format!(
            "fn f{i}(x: Int) -> Int {{ f{}(x) + f{}(x) }}\n",
            i - 1,
            i - 1
        ));
    }
    fn_dag.push_str(&format!(
        "test \"fast\" {{ assert 1.25{} == 1.2 }}\n",
        ".round_to(1)".repeat(30)
    ));
    let u_fast = check_ok(&fn_dag, "", None)?;
    assert_eq!(u_fast.program.tests.len(), 1);
    let fn_call_explosion = format!("{fn_dag}test \"boom\" {{ assert f30(1) == 0 }}\n");
    check_err(&fn_call_explosion, "", None, "E0102")?;

    let neg_paren = "test \"neg\" { assert -(1) == -1 }\n";
    let fmt_neg = format_source(neg_paren.as_bytes()).map_err(|d| d.render(None))?;
    let u_before = check_ok(neg_paren, "", None)?;
    let u_after = check_ok(&fmt_neg, "", None)?;
    assert_eq!(u_before.digest, u_after.digest);

    let min_paren = "test \"min\" { assert -(9223372036854775808) < 0 }\n";
    let fmt_min = format_source(min_paren.as_bytes()).map_err(|d| d.render(None))?;
    check_err(&fmt_min, "", None, "E0102")?;

    let opt_src = "\
schema Pay {
  emp_id: Int from \"Employee ID\" [pii]
  gross: Decimal? from \"Gross Pay\"
  day: Date
  dept: Text
  key(.emp_id)
}
source pay = file(\"payroll.csv\") as Pay
fn scale(x: Decimal?, k: Decimal?) -> Decimal? { x * k }
pipeline flip(a: Table(Pay), b: Table(Pay)) = b |> union(a) |> dedupe_by(.emp_id)
pipeline second(a: Table(Pay), b: Table(Pay)) = b
pipeline sup_tpl(t: Table(Pay)) = t
  |> derive(month: coarsen(.day), adj: scale(.gross, 2.0), r1: (if true { none } else { 1.25 }).round_to(1), r2: (none ?? 1.25).round_to(1))
  |> group_by(.month)
  |> summarize(tot: sum(.adj), n: count())
  |> suppress_small_groups(min: 5, distinct_by: .emp_id)
pipeline post = sup_tpl(second(flip(pay.ok, pay.ok), pay.ok))
  |> shuffle
  |> derive(n2: .n + 1)
pipeline internal_sup = pay.ok
  |> group_by(.dept)
  |> summarize(c: count())
  |> suppress_small_groups(min: 5, distinct_by: .emp_id)
sink pub_out = stdout from post
sink priv_out = file(\"internal.parquet\", private: true, allows: [pii, ferpa]) from internal_sup
";
    let opt_lock = "\
file \"payroll.csv\" {
  row [ferpa]
  order []
  \"Employee ID\": bigint [pii, person_id]
  \"Gross Pay\": numeric ? []
  day: date []
  dept: text [trusted]
  key(.\"Employee ID\")
}
";
    let opt_pol = "\
allow read file \"payroll.csv\" [pii, ferpa]
allow write file \"internal.parquet\" [pii, ferpa]
allow export file \"internal.parquet\" [pii, ferpa]
";
    let u0 = check_ok(opt_src, opt_pol, Some(opt_lock))?;
    let dig = hex(&u0.digest);
    let pub_anc = dana_core::ir::fixtures::plan_ancestors(&u0.program, u0.program.sinks[0].plan);
    let find_op = |pred: fn(&dana_core::ir::Op) -> bool| {
        pub_anc
            .iter()
            .copied()
            .find(|&i| pred(&u0.program.plans[i].1))
    };
    let sup_idx = find_op(|op| matches!(op, dana_core::ir::Op::Groups(..))).ok_or("no sup")?;
    let shuf_idx = find_op(|op| matches!(op, dana_core::ir::Op::Shuffle(..))).ok_or("no shuf")?;
    let approved_pol = format!(
        "{opt_pol}allow release \"{dig}\" sink pub_out plan {sup_idx} \"suppression\" coarser [month] [pii, ferpa]\nallow release \"{dig}\" sink pub_out plan {shuf_idx} \"shuffle\" [pii, ferpa]\n"
    );
    let u_ok = check_ok(opt_src, &approved_pol, Some(opt_lock))?;
    assert!(u_ok.program.sinks[0].ty.1.all().tags.is_empty());
    assert!(!u_ok.program.sinks[1].ty.1.all().tags.is_empty());

    let comp_lock = "\
database Db postgres
table \"pairs\" {
  row []
  order []
  a: bigint []
  z: bigint []
  key(.a, .z)
}
";
    let comp_src = "\
schema Pair {
  z: Int
  a: Int
  key(.z, .a)
}
source pairs = db(Db, \"pairs\") as Pair
pipeline p = pairs
test \"composite key sort matches wire\" {
  fake_db(pairs, table {
    | z | a |
    | --- | --- |
    | 1 | 20 |
    | 2 | 10 |
  })
  assert table(p) == table {
    | z | a |
    | --- | --- |
    | 2 | 10 |
    | 1 | 20 |
  }
}
";
    let comp_pol = parse_policy(b"allow read db Db \"pairs\" []\n").map_err(|e| e.to_string())?;
    let comp_lk = parse_lock(comp_lock.as_bytes()).map_err(|e| e.to_string())?;
    let comp_u = check_source(comp_src.as_bytes(), &comp_pol, Some(&comp_lk))
        .map_err(|d| d.render(Some(comp_src)))?;
    let sum_comp = run_tests(comp_src.as_bytes(), &comp_pol, Some(&comp_lk))
        .map_err(|d| d.render(Some(comp_src)))?;
    assert_eq!(sum_comp.passed, 1);
    let comp_req = comp_u.to_request(comp_u.fixture_environments()[0].clone(), false);
    let decoded_req: Request =
        decode(&encode(&comp_req)).map_err(|c| format!("decode failed: {c:?}"))?;
    assert_eq!(decoded_req, comp_req);

    let lean_bin = repo_root().join("formal/.lake/build/bin/danacore");
    let tmp_dir = temp::TempDir::new("comp-ir").map_err(|e| e.to_string())?;
    let tmp_ir = tmp_dir.join("case.ir");
    fs::write(&tmp_ir, encode(&comp_req)).map_err(|e| e.to_string())?;
    let lean_out = Command::new(&lean_bin)
        .arg("eval")
        .arg(&tmp_ir)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(lean_out.status.success());

    let bad_null_lock = "\
database Db postgres
table \"t\" {
  row []
  order []
  id: bigint []
  nick: text ? [trusted]
  key(.id)
}
";
    let bad_null_src = "\
schema T {
  id: Int
  nick: Text
  key(.id)
}
source t = db(Db, \"t\") as T
sink o = stdout from t
";
    check_err(
        bad_null_src,
        "allow read db Db \"t\" []\n",
        Some(bad_null_lock),
        "E0203",
    )?;
    Ok(())
}

#[test]
fn protected_fixture_diagnostics_and_sink_regressions() -> Result<(), String> {
    let pii_div = "\
schema S { x: Int [pii] }
source src = file(\"s.csv\") as S
pipeline p = src.ok
test \"div zero inprotected fixture\" {
  fake_file(src, table {
    | x |
    | --- |
    | 1 / 0 |
  })
  assert table(p) == table {
    | x |
    | --- |
    | 0 |
  }
}
";
    let s_pol = parse_policy(b"allow read file \"s.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let s_lk = parse_lock(b"file \"s.csv\" {\n  row [pii]\n  order [pii]\n  x: bigint [pii]\n}\n")
        .map_err(|e| e.to_string())?;
    check_source(pii_div.as_bytes(), &s_pol, Some(&s_lk)).map_err(|d| d.render(Some(pii_div)))?;
    let div_err = run_tests(pii_div.as_bytes(), &s_pol, Some(&s_lk))
        .err()
        .ok_or("expected runtime failure")?;
    let div_txt = div_err.render(Some(pii_div));
    assert!(div_txt.contains("E0301"), "{div_txt}");
    assert!(div_txt.contains("fixture stage"), "{div_txt}");
    assert!(div_txt.contains("arithmetic"), "{div_txt}");

    let san_parquet = "\
schema R { x: Text }
source src = file(\"in.csv\") as R
sink out = file(\"out.parquet\", sanitize_formulas: true) from src.ok
";
    check_err(
        san_parquet,
        "allow read file \"in.csv\" []\nallow write file \"out.parquet\" []\n",
        Some("file \"in.csv\" {\n  row []\n  order []\n  x: text [trusted]\n}\n"),
        "E0202",
    )?;

    let inline_mul = "\
schema R { x: Int }
source src = file(\"in.csv\") as R
pipeline p = src.ok |> summarize(tot: sum(.x * .x))
sink out = stdout from p
";
    let lock_x = "file \"in.csv\" {\n  row []\n  order []\n  x: bigint []\n}\n";
    let pol_x = "allow read file \"in.csv\" []\n";
    check_ok(inline_mul, pol_x, Some(lock_x))?;

    let inline_div = "\
schema R { x: Int }
source src = file(\"in.csv\") as R
pipeline p = src.ok |> summarize(tot: sum(.x / .x))
sink out = stdout from p
";
    let e0205 = check_err(inline_div, pol_x, Some(lock_x), "E0205")?;
    assert!(e0205.contains("nonlinear division"), "{e0205}");

    let diag =
        dana_core::frontend::Diagnostic::new("E0301", None, "bad key \x1b[31m\u{202E}spoof\nfake");
    let clean = diag.render(None);
    assert!(!clean.contains('\x1b') && !clean.contains('\u{202E}') && !clean.contains('\n'));
    Ok(())
}

#[test]
fn grain_table_origins_block_double_counting_and_keep_valid_patterns()
-> Result<(), Box<dyn std::error::Error>> {
    let pol = "\
allow read file \"a.csv\" []
allow read file \"b.csv\" []
allow read file \"c.csv\" []
";
    let lock = "\
file \"a.csv\" {
  row []
  order []
  id: bigint []
  k: bigint []
}
file \"b.csv\" {
  row []
  order []
  id: bigint []
  k2: bigint []
}
file \"c.csv\" {
  row []
  order []
  id: bigint []
  v: bigint []
}
";
    let hdr = "schema A {\n  id: Int\n  k: Int\n  key(.id)\n}\nschema B {\n  id: Int\n  k2: Int\n  key(.id)\n}\nschema C {\n  id: Int\n  v: Int\n}\nsource a = file(\"a.csv\") as A\nsource b = file(\"b.csv\") as B\nsource c = file(\"c.csv\") as C\n";
    for bad in [
        format!(
            "{hdr}\
pipeline p1 = a.ok |> where(.k > 0) |> group_by(.id) |> summarize(n: count())
pipeline p2 = a.ok |> where(.k < 10) |> group_by(.id) |> summarize(n: count())
pipeline out = p1 |> union(p2) |> summarize(tot: sum(.n))
sink s = stdout from out
"
        ),
        format!(
            "{hdr}\
pipeline p1 = a.ok |> where(.k > 0) |> derive(one: 1)
pipeline p2 = a.ok |> where(.k < 10) |> derive(one: 1)
pipeline out = p1 |> union(p2) |> summarize(tot: sum(.one))
sink s = stdout from out
"
        ),
        format!(
            "{hdr}\
pipeline p1 = a.ok |> where(.k > 0) |> group_by(.id) |> summarize(n1: count())
pipeline p2 = a.ok |> where(.k < 10) |> group_by(.id) |> summarize(n2: count())
pipeline out = p1 |> join_one(p2, on: .id) |> summarize(tot: sum(.n1 + .n2))
sink s = stdout from out
"
        ),
        format!(
            "{hdr}\
pipeline p1 = a.ok |> left_join_one(b.ok, on: .id) |> select(.k2) |> summarize(n: count())
pipeline p2 = a.ok |> summarize(n: count())
pipeline out = p1 |> union(p2) |> summarize(tot: sum(.n))
sink s = stdout from out
"
        ),
    ] {
        check_err(&bad, pol, Some(lock), "E0205")?;
    }
    for good in [
        format!(
            "{hdr}\
pipeline p1 = a.ok |> summarize(n: count())
pipeline p2 = b.ok |> summarize(n: count())
pipeline out = p1 |> union(p2) |> summarize(tot: sum(.n))
sink s = stdout from out
"
        ),
        format!(
            "{hdr}\
pipeline p1 = a.ok |> group_by(.id) |> summarize(n: count())
pipeline out = p1 |> summarize(tot: sum(.n))
sink s = stdout from out
"
        ),
        format!(
            "{hdr}\
pipeline out = a.ok |> join_many(c.ok, on: .id) |> derive(one: 1) |> summarize(tot: sum(.one))
sink s = stdout from out
"
        ),
    ] {
        check_ok(&good, pol, Some(lock))?;
    }
    Ok(())
}
