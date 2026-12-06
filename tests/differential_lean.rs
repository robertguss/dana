#![forbid(unsafe_code)]
use std::{fs, process::Command};

fn compare(input: &str, check: &str, expected: &str) -> std::io::Result<()> {
    compare_modes(input, input, check, expected)
}

fn compare_modes(input: &str, fmt: &str, check: &str, expected: &str) -> std::io::Result<()> {
    let dir = std::env::temp_dir().join(format!(
        "dana-diff-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&dir)?;
    let path = dir.join("case.sexpr");
    fs::write(&path, input)?;
    for bin in [
        "formal/.lake/build/bin/danacore",
        env!("CARGO_BIN_EXE_dana-oracle"),
    ] {
        for (cmd, want) in [("fmt", fmt), ("check", check), ("eval", expected)] {
            let out = Command::new(bin).arg(cmd).arg(&path).output()?;
            assert_eq!(
                out.stdout,
                want.as_bytes(),
                "{bin} {cmd} {input} {:?} got {}",
                out.stderr,
                String::from_utf8_lossy(&out.stdout)
            );
            let expected_code = if want.starts_with("(error ") { 1 } else { 0 };
            assert_eq!(
                out.status.code(),
                Some(expected_code),
                "{bin} {cmd} exit status"
            );
        }
    }
    fs::remove_file(&path)?;
    let _ = fs::remove_dir(&dir);
    Ok(())
}

fn request(mode: &str, pages: &str) -> String {
    let tags = "(\"ferpa\" \"financial\" \"health\" \"pii\" \"secret\")";
    let l = "(() untrusted)";
    let ok = format!(
        "(((\"id\" (int false) (() trusted) (current ((0 ()))) raw)) {l} {l} (() false) {l})"
    );
    let field = |name: &str, ty: &str| {
        format!("(\"{name}\" ({ty} false) {l} (current ((1 (\"line\")))) raw)")
    };
    let bad = format!(
        "(({} {} {}) {l} {l} (((\"line\")) false) {l})",
        field("line", "int"),
        field("column", "text"),
        field("error_kind", "text")
    );
    let endpoint = "\"example.org\" \"/items\" ()";
    let source = format!(
        "(\"s\" ((https {endpoint} {mode} ()) {ok} ({bad})) ((\"id\" \"id\" (int false) (() trusted) current false ())) ())"
    );
    let program = format!(
        "(dana-ir 2.0 {tags} ({source}) ((p {ok} (read 0 ok)) (p {bad} (read 0 bad))) () ())"
    );
    format!(
        "(eval 2.0 {program} (5 false false ((allow-https {endpoint} (\"next\") ())) () ()) (((pages-input 0 ({pages}))) () ()) ())\n"
    )
}

#[test]
fn page_traces() -> std::io::Result<()> {
    let numbered = "(page-number \"p\" 10 \"items\" \"more\" 2)";
    let cursor = "(cursor \"after\" \"items\" \"token\" 3)";
    let link = "(link-header \"items\" 2)";
    let single = "(single \"items\")";
    let first = "((\"p\" \"1\") (\"per_page\" \"10\"))";
    let second = "((\"p\" \"2\") (\"per_page\" \"10\"))";
    for (mode, pages, queries) in [
        (numbered, "(page () (has-more false))", vec![first]),
        (
            numbered,
            "(page () (has-more true)) (page () (has-more false))",
            vec![first, second],
        ),
        (single, "(page () stop)", vec!["()"]),
        (
            cursor,
            "(page () (cursor (\"a&b\"))) (page () (cursor ()))",
            vec!["()", "((\"after\" \"a&b\"))"],
        ),
        (
            link,
            "(page () (link ((link-target \"https\" \"example.org\" 443 \"/items\" ((\"next\" \"2\")))))) (page () (link ()))",
            vec!["()", "((\"next\" \"2\"))"],
        ),
    ] {
        let events = queries
            .iter()
            .map(|q| format!("(req 0 \"example.org\" \"/items\" {q})"))
            .collect::<Vec<_>>()
            .join(" ");
        compare(
            &request(mode, pages),
            "ok\n",
            &format!("(ok 2.0 ((0 ()) (1 ())) ({events}) () ())\n"),
        )?;
    }
    for (mode, pages) in [
        (
            numbered,
            "(page () (has-more true)) (page () (has-more true))",
        ),
        (numbered, "(page () (has-more true))"),
        (numbered, "(page () malformed-meta)"),
        (single, ""),
        (single, "(page () stop) (page () stop)"),
        (
            cursor,
            "(page () (cursor (\"a\"))) (page () (cursor (\"a\")))",
        ),
        (cursor, "(page () (cursor (\"\\u000a\")))"),
        (
            link,
            "(page () (link ((link-target \"https\" \"other.org\" 443 \"/items\" ((\"next\" \"2\"))))))",
        ),
    ] {
        compare(
            &request(mode, pages),
            "ok\n",
            "(error 2.0 pagination (() untrusted))\n",
        )?;
    }
    Ok(())
}

#[test]
fn later_requests_are_independent_of_earlier_rejection() -> dana::ir::Parsed<()> {
    use dana::ir::*;
    let mut r =
        decode::<Request>(request("(single \"items\")", "(page () malformed-meta)").as_bytes())?;
    let mut s = r.0.1[0].clone();
    s.0 = "second".into();
    s.1.1.0[0].3.1.clear();
    if let Some(b) = &mut s.1.2 {
        for f in &mut b.0 {
            f.3.1.clear()
        }
    }
    r.0.1.push(s);
    r.2.0
        .push(Input::PagesInput(1, vec![Page(vec![], PageMeta::Stop)]));
    let mut failed = vec![];
    assert!(matches!(
        dana::oracle::eval(r.clone(), &mut failed),
        Result::Error(Code::Pagination, _)
    ));
    r.2.0[0] = Input::PagesInput(0, vec![Page(vec![], PageMeta::Stop)]);
    let mut passed = vec![];
    assert!(matches!(dana::oracle::eval(r, &mut passed), Result::Ok(..)));
    assert_eq!(failed, passed);
    assert_eq!(failed.len(), 2);
    Ok(())
}

fn closed(ty: dana::ir::Base, term: dana::ir::Term) -> dana::ir::Expr {
    use dana::ir::{check::bottom, *};
    Expr(
        ScalarTy(ty, false),
        bottom(),
        bottom(),
        ColGrain(Risk::Current, vec![]),
        term,
    )
}

#[test]
fn randomized_scalar_and_page_jobs() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut state = 0x5371_a95b_24e8_f62du64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let sample = |n: u64| match n % 8 {
        0 => i64::MIN,
        1 => i64::MAX,
        2 => 0,
        3 => -1,
        _ => n as i64,
    };
    let int = |n| {
        closed(
            Base::Int,
            Term::Lit(Value(ScalarTy(Base::Int, false), Payload::Int(n))),
        )
    };
    for i in 0..320 {
        let (a, b) = (sample(next()), sample(next()));
        let (op, want) = match next() % 4 {
            0 => (Binary::Add, a.checked_add(b)),
            1 => (Binary::Sub, a.checked_sub(b)),
            2 => (Binary::Mul, a.checked_mul(b)),
            _ => (Binary::Div, a.checked_div(b)),
        };
        let value = closed(Base::Int, Term::Bin(op, Box::new(int(a)), Box::new(int(b))));
        let mut assertion = closed(
            Base::Bool,
            Term::Bin(
                Binary::Eq,
                Box::new(value),
                Box::new(int(want.unwrap_or(0))),
            ),
        );
        let invalid = i % 7 == 0;
        if invalid {
            assertion.1.0.push("pii".into())
        }
        let mut r = decode::<Request>(request("(single \"items\")", "(page () stop)").as_bytes())
            .map_err(|_| "fixture")?;
        r.0.4.push(Test(
            format!("case {i}"),
            vec![],
            vec![Assertion::Assert(assertion)],
        ));
        r.3.push(Environment(vec![], vec![], vec![]));
        let mut rows = vec![];
        for _ in 0..next() % 5 {
            rows.push(vec![Value(
                ScalarTy(Base::Int, false),
                Payload::Int(sample(next())),
            )])
        }
        r.2.0[0] = Input::PagesInput(
            0,
            vec![Page(
                rows.iter().cloned().map(Record::Row).collect(),
                PageMeta::Stop,
            )],
        );
        let expected = if invalid {
            Result::Error(Code::Invalid, check::bottom())
        } else if want.is_none() {
            Result::Error(Code::Arithmetic, Label(vec![], Trust::Untrusted))
        } else {
            Result::Ok(
                vec![(0, rows), (1, vec![])],
                vec![RequestEvent(
                    0,
                    "example.org".into(),
                    "/items".into(),
                    vec![],
                )],
                vec![],
                vec![true],
            )
        };
        compare(
            &String::from_utf8(encode(&r))?,
            if invalid {
                "(error 2.0 invalid (() trusted))\n"
            } else {
                "ok\n"
            },
            &String::from_utf8(encode(&expected))?,
        )?;
    }
    Ok(())
}

fn append(p: &mut dana::ir::Program, op: dana::ir::Op) -> dana::ir::Parsed<usize> {
    let i = p.2.len();
    let t = dana::ir::plan::infer(p, i, &op)?;
    p.2.push(dana::ir::Plan(t, op));
    Ok(i)
}

fn field(f: &dana::ir::Field) -> dana::ir::Expr {
    use dana::ir::*;
    Expr(
        f.1,
        f.2.clone(),
        check::bottom(),
        f.3.clone(),
        Term::Field(f.0.clone()),
    )
}

#[test]
fn reductions_and_relations() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut r = decode::<Request>(request("(single \"items\")", "(page () stop)").as_bytes())
        .map_err(|_| "fixture")?;
    let p = &mut r.0;
    let x = field(&p.2[0].0.0[0]);
    let aggs = vec![
        Agg::Count,
        Agg::CountDistinct(x.clone()),
        Agg::Sum(x.clone()),
        Agg::Mean(x.clone()),
        Agg::Variance(x.clone()),
        Agg::Stddev(x.clone()),
        Agg::Min(x.clone()),
        Agg::Max(x.clone()),
        Agg::Median(x.clone()),
        Agg::Percentile(x.clone(), 250000000000000000),
    ];
    let aggs = aggs
        .into_iter()
        .enumerate()
        .map(|(i, a)| (format!("a{i}"), a))
        .collect();
    append(p, Op::Summarize(0, vec![], aggs)).map_err(|_| "summary")?;
    let wins = vec![
        Win::Rank,
        Win::RowNumber,
        Win::Lag(x.clone()),
        Win::Lead(x.clone()),
        Win::RunningSum(x.clone()),
        Win::RollingMean(x, 2),
    ];
    let wins = wins
        .into_iter()
        .enumerate()
        .map(|(i, w)| (format!("w{i}"), w))
        .collect();
    append(
        p,
        Op::Window(0, vec![], vec![Order::Desc("id".into())], wins),
    )
    .map_err(|_| "window")?;
    let names = vec!["id".to_string()];
    let distinct = append(p, Op::Distinct(0)).map_err(|_| "distinct")?;
    for (k, a, b) in [
        (Kind::One, distinct, distinct),
        (Kind::LeftOne, distinct, distinct),
        (Kind::Many, distinct, 0),
        (Kind::LeftMany, distinct, 0),
        (Kind::ManyToOne, 0, distinct),
        (Kind::LeftManyToOne, 0, distinct),
        (Kind::Semi, 0, 0),
        (Kind::Anti, 0, 0),
    ] {
        append(p, Op::Join(k, a, b, names.clone())).map_err(|_| "join")?;
    }
    let copy = field(&p.2[distinct].0.0[0]);
    let distinct =
        append(p, Op::Derive(distinct, vec![("key".into(), copy)])).map_err(|_| "derive")?;
    let long = append(
        p,
        Op::Longer(distinct, names.clone(), "kind".into(), "v".into()),
    )
    .map_err(|_| "longer")?;
    append(p, Op::Wider(long, "kind".into(), "v".into(), names)).map_err(|_| "wider")?;
    for values in [
        vec![],
        vec![1],
        vec![1, 2, 1, -1],
        vec![0, 0, 0],
        vec![i64::MAX, 1],
    ] {
        let rows = values
            .iter()
            .map(|&n| Record::Row(vec![Value(ScalarTy(Base::Int, false), Payload::Int(n))]))
            .collect();
        r.2.0[0] = Input::PagesInput(0, vec![Page(rows, PageMeta::Stop)]);
        let expected = dana::oracle::eval(r.clone(), &mut vec![]);
        if values == [i64::MAX, 1] {
            assert!(matches!(expected, Result::Error(Code::Arithmetic, _)))
        } else {
            let Result::Ok(ref bags, ..) = expected else {
                return Err("unexpected rejection".into());
            };
            assert_eq!(bags[2].1[0][0].1, Payload::Int(values.len() as i64));
            assert_eq!(bags[3].1.len(), values.len());
            assert_eq!(bags[12].1.len(), 0);
            if values == [1, 2, 1, -1] {
                assert_eq!(bags[2].1[0][4].1, Payload::Decimal(1583333333333333333));
                assert_eq!(bags[2].1[0][9].1, Payload::Decimal(500000000000000000));
                assert_eq!(bags[3].1[0][1].1, Payload::Int(2));
            }
        }
        compare(
            &String::from_utf8(encode(&r))?,
            "ok\n",
            &String::from_utf8(encode(&expected))?,
        )?;
    }
    Ok(())
}

#[test]
fn suppression_is_complementary_without_approval()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut r = decode::<Request>(request("(single \"items\")", "(page () stop)").as_bytes())
        .map_err(|_| "fixture")?;
    r.0.1[0].2[0].5 = true;
    let x = field(&r.0.2[0].0.0[0]);
    let group = Expr(
        x.0,
        x.1.clone(),
        x.2.clone(),
        x.3.clone(),
        Term::Bucket(Box::new(x), 10),
    );
    let d = append(&mut r.0, Op::Derive(0, vec![("g".into(), group)])).map_err(|_| "derive")?;
    let s = append(
        &mut r.0,
        Op::Summarize(d, vec!["g".into()], vec![("n".into(), Agg::Count)]),
    )
    .map_err(|_| "summary")?;
    for op in [
        Op::Groups(s, 5, "id".into(), Mode::Drop),
        Op::Groups(s, 5, "id".into(), Mode::Mask),
        Op::Cells(s, 5, "id".into(), vec!["n".into()]),
    ] {
        append(&mut r.0, op).map_err(|_| "suppression")?;
    }
    let rows = [0, 0, 0, 0, 0, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24]
        .into_iter()
        .map(|n| Record::Row(vec![Value(ScalarTy(Base::Int, false), Payload::Int(n))]))
        .collect();
    r.2.0[0] = Input::PagesInput(0, vec![Page(rows, PageMeta::Stop)]);
    let expected = dana::oracle::eval(r.clone(), &mut vec![]);
    let Result::Ok(ref bags, ..) = expected else {
        return Err("suppression rejected".into());
    };
    assert_eq!(bags[4].1.len(), 1);
    assert_eq!(bags[4].1[0][0].1, Payload::Int(20));
    for i in [5, 6] {
        assert_eq!(
            bags[i].1.iter().map(|r| r[1].1.clone()).collect::<Vec<_>>(),
            [Payload::None, Payload::None, Payload::Int(5)]
        )
    }
    compare(
        &String::from_utf8(encode(&r))?,
        "ok\n",
        &String::from_utf8(encode(&expected))?,
    )?;
    r.0.1[0].2[0].5 = false;
    let invalid = "(error 2.0 invalid (() trusted))\n";
    compare(&String::from_utf8(encode(&r))?, invalid, invalid)?;
    Ok(())
}

fn parity(
    r: &dana::ir::Request,
    expected: dana::ir::Result,
) -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let checked = match check::check(&r.0, Some(&r.1)) {
        Ok(()) => "ok\n".into(),
        Err(code) => String::from_utf8(encode(&Result::Error(code, check::bottom())))?,
    };
    compare(
        &String::from_utf8(encode(r))?,
        &checked,
        &String::from_utf8(encode(&expected))?,
    )?;
    Ok(())
}

fn base_request() -> std::result::Result<dana::ir::Request, &'static str> {
    dana::ir::decode(request("(single \"items\")", "(page () stop)").as_bytes())
        .map_err(|_| "fixture")
}

#[test]
fn database_admission_and_grants() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut r = base_request()?;
    let l = check::bottom();
    let s = &mut r.0.1[0];
    s.1.0 = Adapter::Db("store".into(), "items".into());
    s.1.2 = None;
    s.3 = vec![vec!["id".into()]];
    s.1.1.1 = l.clone();
    s.1.1.2 = l.clone();
    s.1.1.4 = l.clone();
    s.1.1.3 = Grain(s.3.clone(), false);
    s.1.1.0[0].3.1[0].1 = s.3[0].clone();
    let x = field(&s.1.1.0[0]);
    let int = |n| Value(ScalarTy(Base::Int, false), Payload::Int(n));
    let zero = closed(Base::Int, Term::Lit(int(0)));
    s.2[0].6 = Some(Expr(
        ScalarTy(Base::Bool, false),
        l.clone(),
        l.clone(),
        x.3.clone(),
        Term::Bin(Binary::Gt, Box::new(x), Box::new(zero)),
    ));
    r.0.2 = vec![Plan(s.1.1.clone(), Op::Read(0, Arm::Ok))];
    r.1.3 = vec![Grant::AllowRead(
        Target::Db("store".into(), "items".into()),
        vec![],
    )];
    let row = |n| Record::Row(vec![int(n)]);
    for (records, code) in [
        (vec![Record::Row(vec![])], Code::Shape),
        (
            vec![Record::Invalid("id".into(), "decode".into())],
            Code::Decode,
        ),
        (vec![row(0)], Code::Constraint),
        (vec![row(1), row(1)], Code::Duplicate),
    ] {
        r.2.0 = vec![Input::RowsInput(0, records)];
        parity(&r, Result::Error(code, l.clone()))?;
    }
    r.2.0 = vec![Input::RowsInput(0, vec![row(2), row(1)])];
    let rows = vec![vec![int(1)], vec![int(2)]];
    r.0.3.push(Sink(
        "write".into(),
        SinkTy(
            Destination::DbUpsert("store".into(), "out".into(), vec!["id".into()]),
            r.0.2[0].0.clone(),
            vec![],
        ),
        0,
    ));
    r.1.3.push(Grant::AllowWrite(
        Target::Db("store".into(), "out".into()),
        vec![],
    ));
    parity(
        &r,
        Result::Ok(
            vec![(0, rows.clone())],
            vec![],
            vec![Intent(0, rows)],
            vec![],
        ),
    )?;
    r.1.3.clear();
    parity(&r, Result::Error(Code::Denied, l))?;
    Ok(())
}

#[test]
fn protected_assertions_and_invalid_pivot() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut r = base_request()?;
    let l = Label(vec![], Trust::Untrusted);
    let text = closed(
        Base::Text,
        Term::Lit(Value(
            ScalarTy(Base::Text, false),
            Payload::Text("bad token".into()),
        )),
    );
    let token = closed(
        Base::Text,
        Term::Un(Unary::ValidateToken, Box::new(text.clone())),
    );
    let eq = closed(
        Base::Bool,
        Term::Bin(Binary::Eq, Box::new(token), Box::new(text)),
    );
    r.0.4
        .push(Test("token".into(), vec![], vec![Assertion::Assert(eq)]));
    r.3.push(Environment(vec![], vec![], vec![]));
    parity(&r, Result::Error(Code::Validation, l.clone()))?;
    r.0.4[0].2[0] = Assertion::Assert(closed(
        Base::Bool,
        Term::Lit(Value(ScalarTy(Base::Bool, false), Payload::Bool(false))),
    ));
    parity(&r, Result::Error(Code::Assertion, l.clone()))?;
    let j = append(
        &mut r.0,
        Op::Longer(0, vec!["id".into()], "kind".into(), "v".into()),
    )
    .map_err(|_| "longer")?;
    append(
        &mut r.0,
        Op::Wider(j, "kind".into(), "v".into(), vec!["other".into()]),
    )
    .map_err(|_| "wider")?;
    r.2.0[0] = Input::PagesInput(
        0,
        vec![Page(
            vec![Record::Row(vec![Value(
                ScalarTy(Base::Int, false),
                Payload::Int(1),
            )])],
            PageMeta::Stop,
        )],
    );
    parity(&r, Result::Error(Code::Pivot, l))?;
    Ok(())
}

#[test]
fn synthetic_mac_shuffle_and_release_binding() -> std::result::Result<(), Box<dyn std::error::Error>>
{
    use dana::ir::*;
    let mut r = base_request()?;
    let tags = vec!["pii".to_string()];
    let l = Label(tags.clone(), Trust::Untrusted);
    let s = &mut r.0.1[0];
    s.2[0].3 = l.clone();
    s.1.1.0[0].2 = l.clone();
    if let Adapter::Https(_, _, _, _, ts) = &mut s.1.0 {
        *ts = tags.clone()
    }
    if let Grant::AllowHttps(_, _, _, _, ts) = &mut r.1.3[0] {
        *ts = tags.clone()
    }
    let b = s.1.2.as_mut().ok_or("bad")?;
    for f in &mut b.0 {
        f.2 = l.clone()
    }
    for t in [&mut s.1.1, &mut *b] {
        t.1 = l.clone();
        t.2 = l.clone();
        t.4 = l.clone()
    }
    r.0.2[0].0 = s.1.1.clone();
    r.0.2[1].0 = b.clone();
    let v = Value(ScalarTy(Base::Int, false), Payload::Int(11));
    r.2.0[0] = Input::PagesInput(
        0,
        vec![Page(vec![Record::Row(vec![v.clone()])], PageMeta::Stop)],
    );
    r.1.3.push(Grant::AllowSecret("k".into()));
    let j = append(&mut r.0, Op::Pseudonymize(0, "id".into(), "k".into(), 1)).map_err(|_| "mac")?;
    let k = append(&mut r.0, Op::Shuffle(j)).map_err(|_| "shuffle")?;
    let digest = approval::approval_digest(&r.0).map_err(|_| "digest")?;
    r.1.4 = vec![
        (j, "pseudonymize".into(), tags.clone()),
        (k, "shuffle".into(), tags),
    ];
    r.0.2[j].0.0[0].2.0.clear();
    r.0.2[k].0.0[0].2.0.clear();
    r.0.2[k].0.2.0.clear();
    assert_eq!(approval::approval_digest(&r.0), Ok(digest));
    r.2.1.push((k, 1, vec![0]));
    r.2.2
        .push(MacEntry("k".into(), 1, "id".into(), v, [0xab; 32]));
    let expected = dana::oracle::eval(r.clone(), &mut vec![]);
    let Result::Ok(ref bags, ..) = expected else {
        return Err("release rejected".into());
    };
    assert_eq!(
        bags[k].1[0][0].1,
        Payload::Text(format!("1-{}", "ab".repeat(32)))
    );
    use dana::oracle::observer::{Transcript, observe};
    assert_eq!(
        observe(&r.0, &expected, &vec![], true),
        Transcript::Withheld
    );
    assert_eq!(
        observe(
            &r.0,
            &Result::Error(Code::Pagination, l.clone()),
            &vec![],
            true
        ),
        Transcript::Withheld
    );
    parity(&r, expected)?;
    r.2.2.clear();
    parity(&r, Result::Error(Code::Invalid, l))?;
    Ok(())
}

#[path = "differential_lean/coverage.rs"]
mod coverage;
#[path = "differential_lean/gaps_ops.rs"]
mod gaps_ops;
#[path = "differential_lean/gaps_security.rs"]
mod gaps_security;

#[test]
fn database_order_uses_first_declared_key() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana::ir::*;
    let mut r = base_request()?;
    let l = check::bottom();
    let keys = vec![vec!["z".to_owned()], vec!["a".to_owned()]];
    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    let origins = grain
        .0
        .iter()
        .map(|k| Origin(0, k.clone()))
        .collect::<Vec<_>>();
    let ty = ScalarTy(Base::Int, false);
    let names = ["z", "a"];
    let fields = names
        .map(|n| {
            Field(
                n.into(),
                ty,
                l.clone(),
                ColGrain(Risk::Current, origins.clone()),
                Gen::Raw,
            )
        })
        .to_vec();
    let columns = names
        .map(|n| {
            Column(
                n.into(),
                n.into(),
                ty,
                l.clone(),
                Risk::Current,
                false,
                None,
            )
        })
        .to_vec();
    let t = TableTy(fields, l.clone(), l.clone(), grain, l);
    r.0.1 = vec![Source(
        "s".into(),
        SourceTy(Adapter::Db("db".into(), "items".into()), t.clone(), None),
        columns,
        keys,
    )];
    r.0.2 = vec![Plan(t, Op::Read(0, Arm::Ok))];
    r.1.3 = vec![Grant::AllowRead(
        Target::Db("db".into(), "items".into()),
        vec![],
    )];
    let row = |z, a| vec![Value(ty, Payload::Int(z)), Value(ty, Payload::Int(a))];
    r.2.0 = vec![Input::RowsInput(
        0,
        vec![Record::Row(row(2, 1)), Record::Row(row(1, 2))],
    )];
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![row(1, 2), row(2, 1)])],
            vec![],
            vec![],
            vec![],
        ),
    )
}
