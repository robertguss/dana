#![forbid(unsafe_code)]

#[path = "slice1d_e2e/imports_mcp.rs"]
mod imports_mcp;

use dana_core::frontend::{SourceBundle, check_bundle, check_source, format_source};
use dana_core::host::{
    lock::parse_lock,
    policy::{Policy, parse_policy},
};
use dana_core::ir::hex;
use dana_exec::vm::fixtures::{run_tests, run_tests_bundle};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(1);

pub(crate) fn temp_dir(tag: &str) -> Result<PathBuf, String> {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("dana-1d-{tag}-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    fs::canonicalize(&dir).map_err(|e| e.to_string())
}

pub(crate) fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn else_if_executes_and_formats_idempotently() -> Result<(), String> {
    let nested_src = r#"
fn bucket_score(n: Int) -> Text {
  if n >= 90 { "A" } else { if n >= 80 { "B" } else { if n >= 70 { "C" } else { "F" } } }
}
test "grades" {
  assert bucket_score(95) == "A"
  assert bucket_score(85) == "B"
  assert bucket_score(75) == "C"
  assert bucket_score(50) == "F"
}
"#;
    let chained_src = r#"
fn bucket_score(n: Int) -> Text {
  if n >= 90 { "A" } else if n >= 80 { "B" } else if n >= 70 { "C" } else { "F" }
}
test "grades" {
  assert bucket_score(95) == "A"
  assert bucket_score(85) == "B"
  assert bucket_score(75) == "C"
  assert bucket_score(50) == "F"
}
"#;
    let pol = Policy::default();
    let u_nested =
        check_source(nested_src.as_bytes(), &pol, None).map_err(|d| d.render(Some(nested_src)))?;
    let u_chained = check_source(chained_src.as_bytes(), &pol, None)
        .map_err(|d| d.render(Some(chained_src)))?;
    assert_eq!(u_nested.digest, u_chained.digest);

    let fmt_nested =
        format_source(nested_src.as_bytes()).map_err(|d| d.render(Some(nested_src)))?;
    let fmt_chained =
        format_source(chained_src.as_bytes()).map_err(|d| d.render(Some(chained_src)))?;
    assert_eq!(fmt_nested, fmt_chained);
    assert!(fmt_chained.contains("} else if n >= 80 {"), "{fmt_chained}");
    assert!(fmt_chained.contains("} else if n >= 70 {"), "{fmt_chained}");
    assert!(!fmt_chained.contains("else { if"), "{fmt_chained}");
    let fmt_twice = format_source(fmt_chained.as_bytes()).map_err(|d| d.render(None))?;
    assert_eq!(fmt_chained, fmt_twice);

    let sum =
        run_tests(chained_src.as_bytes(), &pol, None).map_err(|d| d.render(Some(chained_src)))?;
    assert_eq!(sum.passed, 1);
    Ok(())
}

#[test]
fn let_scoping_shadowing_grain_privacy_and_dos_budgets() -> Result<(), String> {
    let pol = parse_policy(b"allow read file \"sales.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"file \"sales.csv\" {\n\
          row []\n\
          order []\n\
          id: bigint []\n\
          qty: bigint []\n\
          price: numeric []\n\
          ssn: text [pii, trusted]\n\
          key(.id)\n\
        }\n",
    )
    .map_err(|e| e.to_string())?;

    let good_src = r#"
param base: Int = 10
schema Sale {
  id: Int
  qty: Int
  price: Decimal
  ssn: Text [pii]
  key(.id)
}
fn shadow_check(x: Int) -> Int {
  let x = x * 2 in
  let y = x + base in
  let base = base + 5 in
  y + base
}
source sales = file("sales.csv") as Sale
pipeline summary = sales.ok
  |> derive(
    net: let gross = to_decimal(.qty) * .price in let fee = gross * 0.10 in gross - fee,
    label_txt: let s = .ssn in "${s}-${s}"
  )
  |> summarize(
    total: sum(let line = to_decimal(.qty) * .price in line)
  )
test "let semantics" {
  fake_file(sales, table {
    | id | qty | price | ssn |
    | --- | --- | --- | --- |
    | 1 | 2 | 10.00 | "111" |
    | 2 | 3 | 5.00 | "222" |
  })
  assert shadow_check(4) == 33
  assert (let a = 1 in let a = a + 2 in let b = a * 3 in b + a) == 12
  assert ((let opt = try_parse_int("7") in opt) ?? 0) == 7
  assert table(summary) == table {
    | total |
    | --- |
    | 35.00 |
  }
}
"#;
    let u = check_source(good_src.as_bytes(), &pol, Some(&lock))
        .map_err(|d| d.render(Some(good_src)))?;
    assert!(u.program.plans.iter().any(|p| {
        p.0.fields
            .iter()
            .any(|f| f.name == "label_txt" && f.label.tags.contains(&"pii".to_owned()))
    }));
    let summary =
        run_tests(good_src.as_bytes(), &pol, Some(&lock)).map_err(|d| d.render(Some(good_src)))?;
    assert_eq!(summary.passed, 1);

    let formatted = format_source(good_src.as_bytes()).map_err(|d| d.render(Some(good_src)))?;
    let formatted2 = format_source(formatted.as_bytes()).map_err(|d| d.render(None))?;
    assert_eq!(formatted, formatted2);

    let leak_src = "test \"leak\" { assert (let x = 1 in x) + x == 2 }\n";
    let leak_err = check_source(leak_src.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("out-of-scope let var must fail")?;
    assert_eq!(leak_err.code, "E0101");

    let self_ref_src = "test \"self\" { assert (let x = x + 1 in x) == 1 }\n";
    let self_err = check_source(self_ref_src.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("self-referential let must fail")?;
    assert_eq!(self_err.code, "E0101");

    let unused_bad_ty = "test \"unused\" { assert (let bad = \"a\" + 1 in 0) == 0 }\n";
    let ty_err = check_source(unused_bad_ty.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("type error in unused let binding must fail")?;
    assert_eq!(ty_err.code, "E0102");

    let bad_grain = r#"
schema Sale {
  id: Int
  qty: Int
  price: Decimal
  ssn: Text [pii]
  key(.id)
}
source sales = file("sales.csv") as Sale
pipeline bad = sales.ok
  |> summarize(bad_ratio: sum(let r = .price / to_decimal(.qty) in r))
"#;
    let grain_err = check_source(bad_grain.as_bytes(), &pol, Some(&lock))
        .err()
        .ok_or("let wrapping non-additive division must fail E0205")?;
    assert_eq!(grain_err.code, "E0205");

    let mut node_bomb = String::from("test \"bomb\" { assert (let x0 = 1 + 1 in ");
    for i in 1..=16usize {
        let prev = i - 1;
        node_bomb.push_str(&format!("let x{i} = x{prev} + x{prev} in "));
    }
    node_bomb.push_str("x16) == 0 }\n");
    let bomb_err = check_source(node_bomb.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("let node DoS bomb must hit budget")?;
    assert_eq!(bomb_err.code, "E0102");
    assert!(
        bomb_err.message.contains("complexity budget"),
        "{}",
        bomb_err.message
    );

    let pad = "A".repeat(300 * 1024);
    let byte_bomb = format!(
        "test \"bytes\" {{ assert (let s0 = \"{pad}\" in let s1 = \"${{s0}}${{s0}}\" in let s2 = \"${{s1}}${{s1}}\" in s2.len) > 0 }}\n"
    );
    let byte_err = check_source(byte_bomb.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("let byte amplification DoS bomb must hit byte budget")?;
    assert_eq!(byte_err.code, "E0102");
    assert!(
        byte_err.message.contains("byte budget"),
        "{}",
        byte_err.message
    );

    let mut deep_linear = String::from("test \"deep\" { assert (let x0 = 1 in ");
    for i in 1..=60usize {
        let prev = i - 1;
        deep_linear.push_str(&format!("let x{i} = x{prev} in "));
    }
    deep_linear.push_str("x60) == 1 }\n");
    let deep_sum = run_tests(deep_linear.as_bytes(), &Policy::default(), None)
        .map_err(|d| d.render(Some(&deep_linear)))?;
    assert_eq!(deep_sum.passed, 1);
    Ok(())
}

#[test]
fn params_bind_digest_all_scalar_types_cli_and_reject_invalid() -> Result<(), String> {
    let dir = temp_dir("params")?;
    let root = dir.join("root");
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;
    fs::write(
        root.join("events.csv"),
        "id,day,amount\n1,2026-01-10,10.00\n2,2026-02-15,25.00\n3,2026-03-01,5.00\n",
    )
    .map_err(|e| e.to_string())?;

    let lock_src = "\
file \"events.csv\" {
  row []
  order []
  id: bigint []
  day: date []
  amount: numeric []
  key(.id)
}
";
    let pol_src = "allow read file \"events.csv\" []\n";
    let lock_path = dir.join("schema.lock");
    let pol_path = dir.join("dana.policy");
    fs::write(&lock_path, lock_src).map_err(|e| e.to_string())?;
    fs::write(&pol_path, pol_src).map_err(|e| e.to_string())?;

    let job_src = r#"
param cutoff: Date
param min_amt: Decimal = 0.00
param opt_bonus: Int? = 5
param flag: Bool = true
param weight: Float = 1.5f
param tag_txt: Text = "v1"
param raw_b: Bytes = Bytes("0a0b")
param ts: Timestamp = Timestamp("2026-01-01T00:00:00Z")
param span_d: Duration = Duration("PT60S")
schema Event {
  id: Int
  day: Date
  amount: Decimal
  key(.id)
}
source events = file("events.csv") as Event
pipeline filtered = events.ok
  |> where(flag and .day >= cutoff and .amount >= min_amt)
  |> derive(
    bonus: opt_bonus ?? 0,
    label_txt: tag_txt,
    ok_types: weight > 0.0f and raw_b == Bytes("0a0b") and (ts + span_d).hour == 0
  )
  |> select(.id, .amount, .bonus, .label_txt)
sink out = stdout from filtered
test "param test" {
  fake_file(events, table {
    | id | day | amount |
    | --- | --- | --- |
    | 1 | Date("2026-01-10") | 10.00 |
    | 2 | Date("2026-02-15") | 25.00 |
  })
  assert table(filtered) == table {
    | id | amount | bonus | label_txt |
    | --- | --- | --- | --- |
    | 2 | 25.00 | 5 | "v1" |
  }
}
"#;
    let job_path = dir.join("job.dana");
    fs::write(&job_path, job_src).map_err(|e| e.to_string())?;

    let pol = parse_policy(pol_src.as_bytes()).map_err(|e| e.to_string())?;
    let lock = parse_lock(lock_src.as_bytes()).map_err(|e| e.to_string())?;
    let bundle = SourceBundle::single("job.dana".into(), job_src.as_bytes().to_vec());

    let missing_err = check_bundle(&bundle, &BTreeMap::new(), &pol, Some(&lock))
        .err()
        .ok_or("missing required param must fail")?;
    assert_eq!(missing_err.diagnostic.code, "E0101");
    assert!(
        missing_err
            .render()
            .contains("missing required value for param 'cutoff'")
    );

    let p1 = BTreeMap::from([("cutoff".to_owned(), "2026-02-01".to_owned())]);
    let p2 = BTreeMap::from([("cutoff".to_owned(), "2026-03-01".to_owned())]);
    let u1 = check_bundle(&bundle, &p1, &pol, Some(&lock)).map_err(|d| d.render())?;
    let u2 = check_bundle(&bundle, &p2, &pol, Some(&lock)).map_err(|d| d.render())?;
    assert_ne!(
        hex(&u1.digest),
        hex(&u2.digest),
        "different --param values must produce distinct unit.digest"
    );

    let p_none = BTreeMap::from([
        ("cutoff".to_owned(), "2026-02-01".to_owned()),
        ("opt_bonus".to_owned(), "none".to_owned()),
        ("tag_txt".to_owned(), "".to_owned()),
    ]);
    let _ = check_bundle(&bundle, &p_none, &pol, Some(&lock)).map_err(|d| d.render())?;

    let p_unknown = BTreeMap::from([
        ("cutoff".to_owned(), "2026-02-01".to_owned()),
        ("bogus".to_owned(), "1".to_owned()),
    ]);
    let unk_err = check_bundle(&bundle, &p_unknown, &pol, Some(&lock))
        .err()
        .ok_or("unknown param must fail")?;
    assert_eq!(unk_err.diagnostic.code, "E0101");
    assert!(unk_err.render().contains("unknown parameter 'bogus'"));

    let p_bad_date = BTreeMap::from([("cutoff".to_owned(), "not-a-date".to_owned())]);
    let bad_date_err = check_bundle(&bundle, &p_bad_date, &pol, Some(&lock))
        .err()
        .ok_or("invalid date param must fail")?;
    assert_eq!(bad_date_err.diagnostic.code, "E0102");

    let p_bad_none = BTreeMap::from([
        ("cutoff".to_owned(), "2026-02-01".to_owned()),
        ("min_amt".to_owned(), "none".to_owned()),
    ]);
    assert!(check_bundle(&bundle, &p_bad_none, &pol, Some(&lock)).is_err());

    let bad_default = SourceBundle::single(
        "bad_def.dana".into(),
        b"param x: Int = \"oops\"\ntest \"t\" { assert x == 1 }\n".to_vec(),
    );
    let override_ok = BTreeMap::from([("x".to_owned(), "1".to_owned())]);
    let def_err = check_bundle(&bad_default, &override_ok, &Policy::default(), None)
        .err()
        .ok_or("invalid default literal must still fail even when overridden")?;
    assert_eq!(def_err.diagnostic.code, "E0102");

    let dup_decl = SourceBundle::single(
        "dup.dana".into(),
        b"param x: Int = 1\nparam x: Int = 2\ntest \"t\" { assert x == 1 }\n".to_vec(),
    );
    let dup_err = check_bundle(&dup_decl, &BTreeMap::new(), &Policy::default(), None)
        .err()
        .ok_or("duplicate param declaration must fail")?;
    assert_eq!(dup_err.diagnostic.code, "E0101");

    let bin = dana_bin();
    let chk = Command::new(&bin)
        .args([
            "check",
            job_path.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-02-01",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        chk.status.success(),
        "{}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    assert!(chk_out.contains(&hex(&u1.digest)), "{chk_out}");

    let exp = Command::new(&bin)
        .args([
            "explain",
            job_path.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-02-01",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        exp.status.success(),
        "{}",
        String::from_utf8_lossy(&exp.stderr)
    );
    assert!(String::from_utf8_lossy(&exp.stdout).contains(&hex(&u1.digest)));

    let tst = Command::new(&bin)
        .args([
            "test",
            job_path.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-02-01",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        tst.status.success(),
        "{}",
        String::from_utf8_lossy(&tst.stderr)
    );
    assert!(String::from_utf8_lossy(&tst.stdout).contains("ok (1 passed)"));

    let dry = Command::new(&bin)
        .args([
            "dry-run",
            job_path.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-02-01",
            "--param",
            "min_amt=10.00",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        dry.status.success(),
        "{}",
        String::from_utf8_lossy(&dry.stderr)
    );
    let dry_out = String::from_utf8_lossy(&dry.stdout);
    assert!(dry_out.contains("rows: 1"), "{dry_out}");

    let run = Command::new(&bin)
        .args([
            "run",
            job_path.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
            "--root",
            root.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-02-01",
            "--param",
            "min_amt=10.00",
            "--param",
            "opt_bonus=none",
            "--param",
            "tag_txt=prod",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let run_out = String::from_utf8_lossy(&run.stdout);
    assert!(run_out.contains("2,25.0,0,prod"), "{run_out}");

    let dup_cli = Command::new(&bin)
        .args([
            "check",
            job_path.to_str().ok_or("utf8")?,
            "--param",
            "cutoff=2026-01-01",
            "--param",
            "cutoff=2026-02-01",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(!dup_cli.status.success());
    assert!(String::from_utf8_lossy(&dup_cli.stderr).contains("duplicate --param"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn source_excerpt_diagnostics_align_carets_sanitize_and_clamp() -> Result<(), String> {
    let single = "fn broken() -> Int {\n  let x = 1 in \"oops\"\n}\n";
    let err = check_source(single.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("expected type error")?;
    let rendered = err.render(Some(single));
    assert!(rendered.contains("error[E0102]: 2:"), "{rendered}");
    assert!(
        rendered.contains("2 |   let x = 1 in \"oops\""),
        "{rendered}"
    );
    assert!(rendered.contains("^^^"), "{rendered}");

    let tabbed = "fn f() -> Int {\n\t\"bad\"\n}\n";
    let tab_err = check_source(tabbed.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("expected type error")?;
    let tab_rendered = tab_err.render(Some(tabbed));
    assert!(tab_rendered.contains("\\t\"bad\""), "{tab_rendered}");
    let lines: Vec<&str> = tab_rendered.lines().collect();
    assert!(lines.len() >= 3, "{tab_rendered}");
    let src_pos = lines[1].find("\"bad\"").ok_or("missing token in excerpt")?;
    let caret_pos = lines[2].find('^').ok_or("missing caret")?;
    assert_eq!(
        src_pos, caret_pos,
        "carets must align after tab sanitization:\n{tab_rendered}"
    );

    let long_pad = " ".repeat(220);
    let long_src = format!("fn f() -> Int {{\n{long_pad}\"bad\"\n}}\n");
    let long_err = check_source(long_src.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("expected type error")?;
    let long_rendered = long_err.render(Some(&long_src));
    assert!(long_rendered.contains("..."), "{long_rendered}");
    for line in long_rendered.lines().skip(1) {
        assert!(line.chars().count() <= 175, "excerpt line too wide: {line}");
    }

    let bidi_src = "source x = file(\"a\u{202E}b\") as A\n";
    let bidi_err = check_source(bidi_src.as_bytes(), &Policy::default(), None)
        .err()
        .ok_or("expected forbidden scalar error")?;
    let bidi_rendered = bidi_err.render(Some(bidi_src));
    assert!(!bidi_rendered.contains('\u{202E}'), "{bidi_rendered}");
    assert!(bidi_rendered.contains("\\u{202e}"), "{bidi_rendered}");

    let bundle = SourceBundle::multi(
        "main.dana".into(),
        vec![
            (
                "main.dana".into(),
                b"import \"lib/math.dana\"\ntest \"t\" { assert broken_add(1) == 2 }\n".to_vec(),
            ),
            (
                "lib/math.dana".into(),
                b"fn broken_add(x: Int) -> Int {\n  \"wrong\"\n}\n".to_vec(),
            ),
        ],
        BTreeMap::new(),
    );
    let multi_err = check_bundle(&bundle, &BTreeMap::new(), &Policy::default(), None)
        .err()
        .ok_or("expected error in imported file")?;
    let multi_rendered = multi_err.render();
    assert!(
        multi_rendered.contains("error[E0102]: lib/math.dana:2:3:"),
        "{multi_rendered}"
    );
    assert!(
        multi_rendered.contains("2 |   \"wrong\""),
        "{multi_rendered}"
    );
    assert!(multi_rendered.contains("^^^^^^^"), "{multi_rendered}");

    let prot_fail = r#"
schema S { x: Int [pii] }
source src = file("s.csv") as S
pipeline p = src.ok
test "fail" {
  fake_file(src, table {
    | x |
    | --- |
    | 42 |
  })
  assert table(p) == table {
    | x |
    | --- |
    | 99 |
  }
}
"#;
    let s_pol = parse_policy(b"allow read file \"s.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let s_lock =
        parse_lock(b"file \"s.csv\" {\n  row [pii]\n  order [pii]\n  x: bigint [pii]\n}\n")
            .map_err(|e| e.to_string())?;
    let prot_bundle = SourceBundle::single("prot.dana".into(), prot_fail.as_bytes().to_vec());
    let prot_err = run_tests_bundle(&prot_bundle, &BTreeMap::new(), &s_pol, Some(&s_lock))
        .err()
        .ok_or("expected protected test failure")?;
    let prot_txt = prot_err.render();
    assert!(prot_txt.contains("prot.dana:11:"), "{prot_txt}");
    assert!(prot_txt.contains("expected: | 99 |"), "{prot_txt}");
    assert!(prot_txt.contains("actual:   | 42 |"), "{prot_txt}");
    Ok(())
}
