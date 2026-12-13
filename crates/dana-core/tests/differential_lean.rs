#![forbid(unsafe_code)]
mod common;
use common::repo_root;
use std::{fs, path::PathBuf, process::Command};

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
    let lean_bin = repo_root().join("formal/.lake/build/bin/danacore");
    let oracle_bin = PathBuf::from(env!("CARGO_BIN_EXE_dana-oracle"));
    for bin in [&lean_bin, &oracle_bin] {
        for (cmd, want) in [("fmt", fmt), ("check", check), ("eval", expected)] {
            let out = Command::new(bin).arg(cmd).arg(&path).output()?;
            assert_eq!(
                out.stdout,
                want.as_bytes(),
                "{} {cmd} {input} {:?} got {}",
                bin.display(),
                out.stderr,
                String::from_utf8_lossy(&out.stdout)
            );
            let expected_code = if want.starts_with("(error ") { 1 } else { 0 };
            assert_eq!(
                out.status.code(),
                Some(expected_code),
                "{} {cmd} exit status",
                bin.display()
            );
        }
    }
    fs::remove_file(&path)?;
    let _ = fs::remove_dir(&dir);
    Ok(())
}

fn request() -> String {
    let tags = "(\"ferpa\" \"financial\" \"health\" \"pii\" \"secret\")";
    let l = "(() untrusted)";
    let ok = format!(
        "(((\"id\" (int false) (() trusted) (current ((0 0 ()))) raw)) {l} {l} (() false) {l})"
    );
    let field = |name: &str, ty: &str| {
        format!("(\"{name}\" ({ty} false) {l} (current ((1 0 (\"line\")))) raw)")
    };
    let bad = format!(
        "(({} {} {}) {l} {l} (((\"line\")) false) {l})",
        field("line", "int"),
        field("column", "text"),
        field("error_kind", "text")
    );
    let source = format!(
        "(\"s\" ((file \"source.jsonl\" reject) {ok} ({bad})) ((\"id\" \"id\" (int false) (() trusted) current false ())) ())"
    );
    let program = format!(
        "(dana-ir 2.1 {tags} ({source}) ((p {ok} (read 0 ok)) (p {bad} (read 0 bad))) () ())"
    );
    format!(
        "(eval 2.1 {program} (5 false false ((allow-read (file \"source.jsonl\") ())) () ()) (((rows-input 0 ())) () ()) ())\n"
    )
}

fn closed(ty: dana_core::ir::Base, term: dana_core::ir::Term) -> dana_core::ir::Expr {
    use dana_core::ir::{check::bottom, *};
    Expr {
        ty: ScalarTy {
            base: ty,
            nullable: false,
        },
        label: bottom(),
        failure: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term,
    }
}

#[test]
fn randomized_scalar_and_file_jobs() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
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
            Term::Lit(Value(ScalarTy::required(Base::Int), Payload::Int(n))),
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
            assertion.label.tags.push("pii".into())
        }
        let mut r = decode::<Request>(request().as_bytes()).map_err(|_| "fixture")?;
        r.program.tests.push(Test(
            format!("case {i}"),
            vec![],
            vec![Assertion::Assert(assertion)],
        ));
        r.tests.push(Environment {
            inputs: vec![],
            permutations: vec![],
            macs: vec![],
        });
        let mut rows = vec![];
        for _ in 0..next() % 5 {
            rows.push(vec![Value(
                ScalarTy::required(Base::Int),
                Payload::Int(sample(next())),
            )])
        }
        r.live.inputs[0] = Input::RowsInput(0, rows.iter().cloned().map(Record::Row).collect());
        let expected = if invalid {
            Result::Error(Code::Invalid, check::bottom())
        } else if want.is_none() {
            Result::Error(
                Code::Arithmetic,
                Label {
                    tags: vec![],
                    trust: Trust::Untrusted,
                },
            )
        } else {
            Result::Ok(vec![(0, rows), (1, vec![])], vec![], vec![true])
        };
        compare(
            &String::from_utf8(encode(&r))?,
            if invalid {
                "(error 2.1 invalid (() trusted))\n"
            } else {
                "ok\n"
            },
            &String::from_utf8(encode(&expected))?,
        )?;
    }
    Ok(())
}

fn append(p: &mut dana_core::ir::Program, op: dana_core::ir::Op) -> dana_core::ir::Parsed<usize> {
    let i = p.plans.len();
    let t = dana_core::ir::plan::infer(p, i, &op)?;
    p.plans.push(dana_core::ir::Plan(t, op));
    Ok(i)
}

fn field(f: &dana_core::ir::Field) -> dana_core::ir::Expr {
    use dana_core::ir::*;
    Expr {
        ty: f.ty,
        label: f.label.clone(),
        failure: check::bottom(),
        grain: f.grain.clone(),
        term: Term::Field(f.name.clone()),
    }
}

#[test]
fn reductions_and_relations() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
    let mut r = decode::<Request>(request().as_bytes()).map_err(|_| "fixture")?;
    let p = &mut r.program;
    let x = field(&p.plans[0].0.fields[0]);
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
    let copy = field(&p.plans[distinct].0.fields[0]);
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
            .map(|&n| Record::Row(vec![Value(ScalarTy::required(Base::Int), Payload::Int(n))]))
            .collect();
        r.live.inputs[0] = Input::RowsInput(0, rows);
        let expected = dana_core::oracle::eval(r.clone());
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
    use dana_core::ir::*;
    let mut r = decode::<Request>(request().as_bytes()).map_err(|_| "fixture")?;
    r.program.sources[0].columns[0].person = true;
    let x = field(&r.program.plans[0].0.fields[0]);
    let group = Expr {
        ty: x.ty,
        label: x.label.clone(),
        failure: x.failure.clone(),
        grain: x.grain.clone(),
        term: Term::Bucket(Box::new(x), 10),
    };
    let d =
        append(&mut r.program, Op::Derive(0, vec![("g".into(), group)])).map_err(|_| "derive")?;
    let s = append(
        &mut r.program,
        Op::Summarize(d, vec!["g".into()], vec![("n".into(), Agg::Count)]),
    )
    .map_err(|_| "summary")?;
    for op in [
        Op::Groups(s, 5, "id".into(), Mode::Drop),
        Op::Groups(s, 5, "id".into(), Mode::Mask),
        Op::Cells(s, 5, "id".into(), vec!["n".into()]),
    ] {
        append(&mut r.program, op).map_err(|_| "suppression")?;
    }
    let rows = [0, 0, 0, 0, 0, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24]
        .into_iter()
        .map(|n| Record::Row(vec![Value(ScalarTy::required(Base::Int), Payload::Int(n))]))
        .collect();
    r.live.inputs[0] = Input::RowsInput(0, rows);
    let expected = dana_core::oracle::eval(r.clone());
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
    r.program.sources[0].columns[0].person = false;
    let invalid = "(error 2.1 invalid (() trusted))\n";
    compare(&String::from_utf8(encode(&r))?, invalid, invalid)?;
    Ok(())
}

fn parity(
    r: &dana_core::ir::Request,
    expected: dana_core::ir::Result,
) -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
    let checked = match check::check(&r.program, Some(&r.context)) {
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

fn base_request() -> std::result::Result<dana_core::ir::Request, &'static str> {
    dana_core::ir::decode(request().as_bytes()).map_err(|_| "fixture")
}

#[test]
fn database_admission_and_grants() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
    let mut r = base_request()?;
    let l = check::bottom();
    let s = &mut r.program.sources[0];
    s.ty.0 = Adapter::Db("store".into(), "items".into());
    s.ty.2 = None;
    s.keys = vec![vec!["id".into()]];
    s.ty.1.membership = l.clone();
    s.ty.1.order = l.clone();
    s.ty.1.outcome = l.clone();
    s.ty.1.grain = Grain {
        keys: s.keys.clone(),
        singleton: false,
    };
    s.ty.1.fields[0].grain.origins[0].determinant = s.keys[0].clone();
    let x = field(&s.ty.1.fields[0]);
    let int = |n| Value(ScalarTy::required(Base::Int), Payload::Int(n));
    let zero = closed(Base::Int, Term::Lit(int(0)));
    s.columns[0].predicate = Some(Expr {
        ty: ScalarTy::required(Base::Bool),
        label: l.clone(),
        failure: l.clone(),
        grain: x.grain.clone(),
        term: Term::Bin(Binary::Gt, Box::new(x), Box::new(zero)),
    });
    r.program.plans = vec![Plan(s.ty.1.clone(), Op::Read(0, Arm::Ok))];
    r.context.grants = vec![Grant::AllowRead(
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
        r.live.inputs = vec![Input::RowsInput(0, records)];
        parity(&r, Result::Error(code, l.clone()))?;
    }
    r.live.inputs = vec![Input::RowsInput(0, vec![row(2), row(1)])];
    let rows = vec![vec![int(1)], vec![int(2)]];
    r.program.sinks.push(Sink {
        name: "write".into(),
        ty: SinkTy(
            Destination::DbUpsert("store".into(), "out".into(), vec!["id".into()]),
            r.program.plans[0].0.clone(),
            vec![],
        ),
        plan: 0,
    });
    r.context.grants.push(Grant::AllowWrite(
        Target::Db("store".into(), "out".into()),
        vec![],
    ));
    parity(
        &r,
        Result::Ok(vec![(0, rows.clone())], vec![Intent(0, rows)], vec![]),
    )?;
    r.context.grants.clear();
    parity(&r, Result::Error(Code::Denied, l))?;
    Ok(())
}

#[test]
fn protected_assertions_and_invalid_pivot() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
    let mut r = base_request()?;
    let l = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    let text = closed(
        Base::Text,
        Term::Lit(Value(
            ScalarTy::required(Base::Text),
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
    r.program
        .tests
        .push(Test("token".into(), vec![], vec![Assertion::Assert(eq)]));
    r.tests.push(Environment {
        inputs: vec![],
        permutations: vec![],
        macs: vec![],
    });
    parity(&r, Result::Error(Code::Validation, l.clone()))?;
    r.program.tests[0].2[0] = Assertion::Assert(closed(
        Base::Bool,
        Term::Lit(Value(ScalarTy::required(Base::Bool), Payload::Bool(false))),
    ));
    parity(&r, Result::Error(Code::Assertion, l.clone()))?;
    let j = append(
        &mut r.program,
        Op::Longer(0, vec!["id".into()], "kind".into(), "v".into()),
    )
    .map_err(|_| "longer")?;
    append(
        &mut r.program,
        Op::Wider(j, "kind".into(), "v".into(), vec!["other".into()]),
    )
    .map_err(|_| "wider")?;
    r.live.inputs[0] = Input::RowsInput(
        0,
        vec![Record::Row(vec![Value(
            ScalarTy::required(Base::Int),
            Payload::Int(1),
        )])],
    );
    parity(&r, Result::Error(Code::Pivot, l))?;
    Ok(())
}

#[test]
fn synthetic_mac_shuffle_and_release_binding() -> std::result::Result<(), Box<dyn std::error::Error>>
{
    use dana_core::ir::*;
    let mut r = base_request()?;
    let tags = vec!["pii".to_string()];
    let l = Label {
        tags: tags.clone(),
        trust: Trust::Untrusted,
    };
    let s = &mut r.program.sources[0];
    s.columns[0].label = l.clone();
    s.ty.1.fields[0].label = l.clone();
    if let Grant::AllowRead(_, ts) = &mut r.context.grants[0] {
        *ts = tags.clone()
    }
    let b = s.ty.2.as_mut().ok_or("bad")?;
    for f in &mut b.fields {
        f.label = l.clone()
    }
    for t in [&mut s.ty.1, &mut *b] {
        t.membership = l.clone();
        t.order = l.clone();
        t.outcome = l.clone()
    }
    r.program.plans[0].0 = s.ty.1.clone();
    r.program.plans[1].0 = b.clone();
    let v = Value(ScalarTy::required(Base::Int), Payload::Int(11));
    r.live.inputs[0] = Input::RowsInput(0, vec![Record::Row(vec![v.clone()])]);
    r.context.grants.push(Grant::AllowSecret("k".into()));
    let j = append(
        &mut r.program,
        Op::Pseudonymize(0, "id".into(), "k".into(), 1),
    )
    .map_err(|_| "mac")?;
    let k = append(&mut r.program, Op::Shuffle(j)).map_err(|_| "shuffle")?;
    let digest = approval::approval_digest(&r.program).map_err(|_| "digest")?;
    r.context.approvals = vec![
        (j, "pseudonymize".into(), tags.clone()),
        (k, "shuffle".into(), tags),
    ];
    r.program.plans[j].0.fields[0].label.tags.clear();
    r.program.plans[k].0.fields[0].label.tags.clear();
    r.program.plans[k].0.order.tags.clear();
    assert_eq!(approval::approval_digest(&r.program), Ok(digest));
    r.live.permutations.push((k, 1, vec![0]));
    r.live
        .macs
        .push(MacEntry("k".into(), 1, "id".into(), v, [0xab; 32]));
    let expected = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, ..) = expected else {
        return Err("release rejected".into());
    };
    assert_eq!(
        bags[k].1[0][0].1,
        Payload::Text(format!("1-{}", "ab".repeat(32)))
    );
    use dana_core::oracle::observer::{Transcript, observe};
    assert_eq!(
        observe(&r.program, &expected, &vec![], true),
        Transcript::Withheld
    );
    assert_eq!(
        observe(
            &r.program,
            &Result::Error(Code::Decode, l.clone()),
            &vec![],
            true
        ),
        Transcript::Withheld
    );
    parity(&r, expected)?;
    r.live.macs.clear();
    parity(&r, Result::Error(Code::Invalid, l))?;
    Ok(())
}

#[path = "differential_lean/coverage.rs"]
mod coverage;
#[path = "differential_lean/gaps_ops.rs"]
mod gaps_ops;
#[path = "differential_lean/gaps_security.rs"]
mod gaps_security;
#[path = "differential_lean/grain_origins.rs"]
mod grain_origins;
#[path = "differential_lean/remediation_r1.rs"]
mod remediation_r1;
#[path = "differential_lean/slice1b.rs"]
mod slice1b;
#[path = "differential_lean/slice1c.rs"]
mod slice1c;

#[test]
fn database_order_uses_first_declared_key() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use dana_core::ir::*;
    let mut r = base_request()?;
    let l = check::bottom();
    let keys = vec![vec!["z".to_owned()], vec!["a".to_owned()]];
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
    let origins = grain
        .keys
        .iter()
        .map(|k| Origin {
            plan: 0,
            stream: 0,
            determinant: k.clone(),
        })
        .collect::<Vec<_>>();
    let ty = ScalarTy::required(Base::Int);
    let names = ["z", "a"];
    let fields = names
        .map(|n| Field {
            name: n.into(),
            ty,
            label: l.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: origins.clone(),
            },
            generation: Gen::Raw,
        })
        .to_vec();
    let columns = names
        .map(|n| Column {
            name: n.into(),
            raw: n.into(),
            ty,
            label: l.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        })
        .to_vec();
    let t = TableTy {
        fields,
        membership: l.clone(),
        order: l.clone(),
        grain,
        outcome: l,
    };
    r.program.sources = vec![Source {
        name: "s".into(),
        ty: SourceTy(Adapter::Db("db".into(), "items".into()), t.clone(), None),
        columns,
        keys,
    }];
    r.program.plans = vec![Plan(t, Op::Read(0, Arm::Ok))];
    r.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "items".into()),
        vec![],
    )];
    let row = |z, a| vec![Value(ty, Payload::Int(z)), Value(ty, Payload::Int(a))];
    r.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(row(2, 1)), Record::Row(row(1, 2))],
    )];
    parity(
        &r,
        Result::Ok(vec![(0, vec![row(1, 2), row(2, 1)])], vec![], vec![]),
    )
}
