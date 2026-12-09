#![forbid(unsafe_code)]
use super::*;
use dana_core::ir::{check::bottom, *};
type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

fn literal(ty: ScalarTy, p: Payload) -> Expr {
    Expr {
        ty,
        label: bottom(),
        failure: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term: Term::Lit(Value(ty, p)),
    }
}
fn lit(b: Base, p: Payload) -> Expr {
    literal(
        ScalarTy {
            base: b,
            nullable: false,
        },
        p,
    )
}
fn int(n: i64) -> Expr {
    lit(Base::Int, Payload::Int(n))
}
fn text(s: &str) -> Expr {
    lit(Base::Text, Payload::Text(s.into()))
}
fn boolean(b: bool) -> Expr {
    lit(Base::Bool, Payload::Bool(b))
}
fn bin(op: Binary, a: Expr, b: Expr) -> Expr {
    closed(Base::Bool, Term::Bin(op, Box::new(a), Box::new(b)))
}
fn un(op: Unary, x: Expr) -> Expr {
    closed(Base::Bool, Term::Un(op, Box::new(x)))
}
fn assertion(x: Expr, want: Expr) -> Assertion {
    let mut e = bin(Binary::Eq, x, want);
    assert_eq!(expr::annotate(&mut e, &[]), Ok(()));
    Assertion::Assert(e)
}

#[test]
fn all_scalar_forms() -> TestResult {
    let mut r = base_request()?;
    let decimal = |n| lit(Base::Decimal, Payload::Decimal(n));
    let date = |n| lit(Base::Date, Payload::Date(n));
    let float = |n: f64| lit(Base::Float, Payload::Float(n.to_bits()));
    let null = || literal(ScalarTy::optional(Base::Int), Payload::None);
    let mut tests = vec![
        assertion(un(Unary::Neg, int(9)), int(-9)),
        assertion(un(Unary::Not, boolean(false)), boolean(true)),
        assertion(un(Unary::Trim, text(" \té\r")), text("é")),
        assertion(un(Unary::Lower, text("ÉABC")), text("Éabc")),
        assertion(un(Unary::Empty, text("")), boolean(true)),
        assertion(un(Unary::Coarsen, date(11016)), date(10988)),
        assertion(un(Unary::ValidateToken, text("A_9")), text("A_9")),
        assertion(
            un(Unary::ToDecimal, int(-2)),
            decimal(-2_000_000_000_000_000_000),
        ),
        assertion(bin(Binary::Contains, text("aβ"), text("β")), boolean(true)),
        assertion(bin(Binary::Default, null(), int(7)), int(7)),
        assertion(bin(Binary::Eq, null(), null()), boolean(true)),
        assertion(
            bin(Binary::And, boolean(true), boolean(false)),
            boolean(false),
        ),
        assertion(
            bin(Binary::Or, boolean(false), boolean(true)),
            boolean(true),
        ),
        assertion(
            bin(Binary::Add, decimal(i128::MAX), decimal(-1)),
            decimal(i128::MAX - 1),
        ),
        assertion(
            bin(Binary::Mul, decimal(5), decimal(500_000_000_000_000_000)),
            decimal(2),
        ),
        assertion(bin(Binary::Div, float(1.0), float(10.0)), float(0.1)),
        assertion(bin(Binary::Sub, float(-1.0), float(-1.0)), float(0.0)),
        assertion(
            closed(Base::Int, Term::Bucket(Box::new(int(-1)), 5)),
            int(-5),
        ),
        assertion(
            closed(Base::Decimal, Term::Round(Box::new(decimal(35)), 17)),
            decimal(40),
        ),
        assertion(
            closed(
                Base::Int,
                Term::If(
                    Box::new(boolean(true)),
                    Box::new(int(3)),
                    Box::new(bin(Binary::Div, int(1), int(0))),
                ),
            ),
            int(3),
        ),
    ];
    for (op, want) in [
        (Binary::Ne, true),
        (Binary::Lt, true),
        (Binary::Le, true),
        (Binary::Gt, false),
        (Binary::Ge, false),
    ] {
        tests.push(assertion(bin(op, int(1), int(2)), boolean(want)))
    }
    let parts = vec![
        (lit(Base::Bytes, Payload::Bytes(vec![0, 255])), " ".into()),
        (lit(Base::Timestamp, Payload::Timestamp(-1)), " ".into()),
        (lit(Base::Duration, Payload::Duration(-1)), " ".into()),
        (float(0.1), "".into()),
    ];
    tests.push(assertion(closed(Base::Text,Term::Interpolate(String::new(),parts)),text("Bytes(\"00ff\") Timestamp(\"1969-12-31T23:59:59.999999Z\") Duration(\"-PT0.000001S\") 0.1f")));
    r.program.tests.push(Test("scalars".into(), vec![], tests));
    r.tests.push(Environment {
        inputs: vec![],
        permutations: vec![],
        macs: vec![],
    });
    parity(
        &r,
        Result::Ok(vec![(0, vec![]), (1, vec![])], vec![], vec![true]),
    )
}

#[test]
fn file_double_and_sink_contracts() -> TestResult {
    let mut r = base_request()?;
    let s = &mut r.program.sources[0];
    s.ty.0 = Adapter::File("in.csv".into(), ExtraColumns::Reject);
    r.context.grants = vec![
        Grant::AllowRead(Target::File("in.csv".into()), vec![]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec![]),
    ];
    let ty = ScalarTy::required(Base::Text);
    let l = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    s.columns[0].ty = ty;
    s.columns[0].label = l.clone();
    s.ty.1.fields[0].ty = ty;
    s.ty.1.fields[0].label = l;
    r.program.plans[0].0 = s.ty.1.clone();
    let row = vec![Value(ty, Payload::Text("safe".into()))];
    let env = Environment {
        inputs: vec![Input::RowsInput(0, vec![Record::Row(row.clone())])],
        permutations: vec![],
        macs: vec![],
    };
    r.live = env.clone();
    r.tests.push(env);
    let fixture = vec![vec![text("safe")]];
    r.program.tests.push(Test(
        "file".into(),
        vec![Fake::Rows(0, fixture.clone())],
        vec![Assertion::Equal(0, fixture)],
    ));
    r.program.sinks.push(Sink {
        name: "fileOut".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, true),
            s.ty.1.clone(),
            vec![],
        ),
        plan: 0,
    });
    r.program.sinks.push(Sink {
        name: "preview".into(),
        ty: SinkTy(Destination::Stdout, s.ty.1.clone(), vec![]),
        plan: 0,
    });
    let sanitized = vec![Value(ty, Payload::Text("'safe".into()))];
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![row.clone()]), (1, vec![])],
            vec![Intent(0, vec![sanitized]), Intent(1, vec![row])],
            vec![true],
        ),
    )?;
    r.program.sinks[0].ty.0 = Destination::File("out.csv".into(), false, false);
    parity(&r, Result::Error(Code::Denied, bottom()))
}

#[test]
fn transforms_and_manual_release() -> TestResult {
    let mut r = base_request()?;
    let s = &mut r.program.sources[0];
    let tags = vec!["health".to_string()];
    let l = Label {
        tags: tags.clone(),
        trust: Trust::Untrusted,
    };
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
    let add = |p: &mut Program, op| append(p, op).map_err(|_| "transform");
    let a = add(&mut r.program, Op::Where(0, boolean(true)))?;
    let b = add(&mut r.program, Op::Union(a, a))?;
    let c = add(&mut r.program, Op::Dedupe(b, vec!["id".into()]))?;
    let d = add(
        &mut r.program,
        Op::Rename(c, vec![("x".into(), "id".into())]),
    )?;
    let e = add(&mut r.program, Op::Sort(d, vec![Order::Asc("x".into())]))?;
    let f = add(&mut r.program, Op::Limit(e, 1))?;
    let g = add(
        &mut r.program,
        Op::Derive(f, vec![("extra".into(), boolean(true))]),
    )?;
    let h = add(
        &mut r.program,
        Op::Select(g, vec!["extra".into(), "x".into()]),
    )?;
    let j = add(&mut r.program, Op::Drop(h, vec!["extra".into()]))?;
    add(&mut r.program, Op::Redact(j, vec!["x".into()]))?;
    add(
        &mut r.program,
        Op::Summarize(j, vec![], vec![("n".into(), Agg::CountIf(boolean(true)))]),
    )?;
    let k = add(
        &mut r.program,
        Op::Declassify(j, "x".into(), "ticket".into()),
    )?;
    r.program.plans[k].0.fields[0].label.tags.clear();
    let row = |n| Record::Row(vec![Value(ScalarTy::required(Base::Int), Payload::Int(n))]);
    r.live.inputs[0] = Input::RowsInput(0, vec![row(2), row(1)]);
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.context.approvals.push((k, "ticket".into(), tags));
    let result = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, ..) = result else {
        return Err("release failed".into());
    };
    assert_eq!(bags[k].1[0][0].1, Payload::Int(1));
    assert_eq!(r.program.plans[k].0.membership, l);
    parity(&r, result)?;
    r.context.forbid_manual = true;
    parity(&r, Result::Error(Code::Denied, bottom()))
}

fn harness(args: &[&str], input: &str) -> std::io::Result<String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new("python3")
        .arg(repo_root().join("tests/frame_fixtures.py"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| std::io::Error::other("stdin"))?
        .write_all(input.as_bytes())?;
    let out = child.wait_with_output()?;
    assert!(out.status.success());
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn file_and_secret_doubles() -> TestResult {
    let key = "0123456789abcdef0123456789abcdef";
    let mut r = base_request()?;
    r.context.grants.push(Grant::AllowSecret("k".into()));
    let j = append(
        &mut r.program,
        Op::Pseudonymize(0, "id".into(), "k".into(), 1),
    )
    .map_err(|_| "mac")?;
    let v = Value(ScalarTy::required(Base::Int), Payload::Int(7));
    let mac = harness(
        &[key],
        &format!(
            "(pseudonym 1 \"id\" {})
",
            v.render()
        ),
    )?;
    let digest: Digest = unhex(mac.trim_end())
        .map_err(|_| "hex")?
        .try_into()
        .map_err(|_| "length")?;
    r.live.inputs[0] = Input::RowsInput(0, vec![Record::Row(vec![v.clone()])]);
    r.live
        .macs
        .push(MacEntry("k".into(), 1, "id".into(), v, digest));
    r.tests.push(r.live.clone());
    let expected = format!("1-{}", hex(&digest));
    r.program.tests.push(Test(
        "pseudonymize a fixture".into(),
        vec![
            Fake::Rows(0, vec![vec![int(7)]]),
            Fake::Secret("k".into(), key.into()),
        ],
        vec![
            Assertion::Equal(0, vec![vec![int(7)]]),
            Assertion::Equal(1, vec![]),
            Assertion::Equal(j, vec![vec![text(&expected)]]),
        ],
    ));
    let result = dana_core::oracle::eval(r.clone());
    let Result::Ok(_, _, ref tests) = result else {
        return Err("fixture rejected".into());
    };
    assert_eq!(tests, &[true]);
    parity(&r, result)
}

#[test]
fn randomized_relational_jobs() -> TestResult {
    let mut seed = 0x156d_2b79_96ea_b41fu64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 17
    };
    for case in 0..320 {
        let mut r = base_request()?;
        let mut rows = vec![];
        for _ in 0..draw() % 9 {
            let n = (draw() % 5) as i64 - 2;
            rows.push(Record::Row(vec![Value(
                ScalarTy::required(Base::Int),
                Payload::Int(n),
            )]))
        }
        r.live.inputs[0] = Input::RowsInput(0, rows);
        let p = &mut r.program;
        let add = |p: &mut Program, op| append(p, op).map_err(|_| "generated invalid plan");
        let x = field(&p.plans[0].0.fields[0]);
        let value = match draw() % 5 {
            0 => Payload::None,
            1 => Payload::Decimal(i128::MAX),
            2 => Payload::Decimal(-i128::MAX),
            _ => Payload::Decimal(draw() as i128),
        };
        let nullable = literal(ScalarTy::optional(Base::Decimal), value);
        let mut cond = bin(Binary::Lt, x.clone(), int((draw() % 4) as i64 - 1));
        expr::annotate(&mut cond, &p.plans[0].0.fields).map_err(|_| "condition")?;
        let mut choice = closed(
            Base::Decimal,
            Term::If(
                Box::new(cond),
                Box::new(nullable),
                Box::new(lit(Base::Decimal, Payload::Decimal(1))),
            ),
        );
        expr::annotate(&mut choice, &p.plans[0].0.fields).map_err(|_| "choice")?;
        let d = add(p, Op::Derive(0, vec![("measure".into(), choice)]))?;
        let m = field(&p.plans[d].0.fields[1]);
        let ns = vec!["id".to_string()];
        match draw() % 4 {
            0 => {
                let distinct = add(p, Op::Distinct(0))?;
                let kind = [Kind::ManyToOne, Kind::LeftManyToOne, Kind::Semi, Kind::Anti]
                    [draw() as usize % 4];
                add(p, Op::Join(kind, d, distinct, ns))?;
            }
            1 => {
                let order = if draw() % 2 == 0 {
                    Order::Asc("id".into())
                } else {
                    Order::Desc("id".into())
                };
                add(
                    p,
                    Op::Window(
                        d,
                        vec![],
                        vec![order],
                        vec![
                            ("r".into(), Win::Rank),
                            ("mean".into(), Win::RollingMean(m, 1 + draw() as usize % 4)),
                        ],
                    ),
                )?;
            }
            2 => {
                let long = add(
                    p,
                    Op::Longer(d, vec!["measure".into()], "name".into(), "value".into()),
                )?;
                add(
                    p,
                    Op::Wider(long, "name".into(), "value".into(), vec!["measure".into()]),
                )?;
            }
            _ => {
                let agg = match draw() % 5 {
                    0 => Agg::Sum(m),
                    1 => Agg::Mean(m),
                    2 => Agg::Median(m),
                    3 => Agg::Stddev(m),
                    _ => Agg::Variance(m),
                };
                add(
                    p,
                    Op::Summarize(
                        d,
                        if draw() % 2 == 0 { ns } else { vec![] },
                        vec![("v".into(), agg)],
                    ),
                )?;
            }
        }
        if case % 11 == 0 {
            p.plans[d].0.fields[1].grain.risk = Risk::FannedOut
        }
        let expected = dana_core::oracle::eval(r.clone());
        if case % 11 == 0 {
            assert_eq!(expected, Result::Error(Code::Invalid, bottom()))
        } else {
            assert!(matches!(
                expected,
                Result::Ok(..) | Result::Error(Code::Arithmetic | Code::Pivot, _)
            ))
        }
        parity(&r, expected)?;
    }
    Ok(())
}

#[test]
fn conflicting_host_grants() -> TestResult {
    let mut r = base_request()?;
    let mut extra = r.context.grants[0].clone();
    if let Grant::AllowRead(_, tags) = &mut extra {
        tags.push("pii".into());
    }
    r.context.grants.push(extra);
    let invalid = "(error 2.1 invalid (() trusted))\n";
    compare_modes(&String::from_utf8(encode(&r))?, invalid, invalid, invalid)?;
    Ok(())
}

#[test]
fn certified_dedupe_and_repeated_measures() -> TestResult {
    let mut r = base_request()?;
    let key = vec!["id".to_owned()];
    let s = &mut r.program.sources[0];
    s.keys = vec![key.clone()];
    s.ty.1.grain = Grain {
        keys: s.keys.clone(),
        singleton: false,
    };
    s.ty.1.fields[0].grain.origins[0].determinant = key.clone();
    r.program.plans[0].0 = s.ty.1.clone();
    r.live.inputs[0] = Input::RowsInput(
        0,
        vec![Record::Row(vec![Value(
            ScalarTy::required(Base::Int),
            Payload::Int(7),
        )])],
    );
    let add = |p: &mut Program, op| append(p, op).map_err(|_| "unexpected rejection");
    let copy = field(&r.program.plans[0].0.fields[0]);
    let left = add(&mut r.program, Op::Derive(0, vec![("amount".into(), copy)]))?;
    let right = add(&mut r.program, Op::Union(0, 0))?;
    let joined = add(
        &mut r.program,
        Op::Join(Kind::Many, left, right, key.clone()),
    )?;
    let wrong = add(&mut r.program, Op::Dedupe(joined, vec!["amount".into()]))?;
    let recovered = add(&mut r.program, Op::Dedupe(joined, key.clone()))?;
    let amount = |p: &Program, j: usize| field(&p.plans[j].0.fields[1]);
    let e = amount(&r.program, recovered);
    assert_eq!(e.grain.risk, Risk::Current);
    let total = add(
        &mut r.program,
        Op::Summarize(
            recovered,
            vec![],
            vec![
                ("total".into(), Agg::Sum(e.clone())),
                ("avg".into(), Agg::Mean(e)),
            ],
        ),
    )?;
    let expected = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, ..) = expected else {
        return Err("certified recovery failed".into());
    };
    assert_eq!(bags[joined].1.len(), 2);
    assert_eq!(bags[total].1[0][0].1, Payload::Int(7));
    parity(&r, expected)?;
    let avg = field(&r.program.plans[total].0.fields[1]);
    let mut cases = vec![Op::Summarize(
        total,
        vec![],
        vec![("avg".into(), Agg::Mean(avg))],
    )];
    for j in [joined, wrong] {
        let x = amount(&r.program, j);
        assert_eq!(x.grain.risk, Risk::FannedOut);
        for agg in [Agg::Sum(x.clone()), Agg::Mean(x.clone())] {
            cases.push(Op::Summarize(j, vec![], vec![("value".into(), agg)]));
        }
        for win in [Win::RunningSum(x.clone()), Win::RollingMean(x, 2)] {
            cases.push(Op::Window(
                j,
                vec![],
                vec![Order::Asc("id".into())],
                vec![("value".into(), win)],
            ));
        }
    }
    for op in cases {
        assert_eq!(
            plan::infer(&r.program, r.program.plans.len(), &op),
            Err(Code::Invalid)
        );
        let mut forged = r.clone();
        let mut shadow = r.program.clone();
        let mut accepted = op.clone();
        let (j, x) = match &mut accepted {
            Op::Summarize(j, _, a) => (
                *j,
                match &mut a[0].1 {
                    Agg::Mean(x) | Agg::Sum(x) => x,
                    _ => return Err("aggregate".into()),
                },
            ),
            Op::Window(j, _, _, w) => (
                *j,
                match &mut w[0].1 {
                    Win::RunningSum(x) | Win::RollingMean(x, _) => x,
                    _ => return Err("window".into()),
                },
            ),
            _ => return Err("case".into()),
        };
        shadow.plans[j].0.fields[1].grain.risk = Risk::Current;
        x.grain.risk = Risk::Current;
        let ty =
            plan::infer(&shadow, shadow.plans.len(), &accepted).map_err(|_| "invalid control")?;
        forged.program.plans.push(Plan(ty, op));
        parity(&forged, Result::Error(Code::Invalid, bottom()))?;
    }
    Ok(())
}

fn sensitive() -> std::result::Result<Request, &'static str> {
    let mut r = base_request()?;
    let tags = vec!["health".to_string()];
    let l = Label {
        tags: tags.clone(),
        trust: Trust::Untrusted,
    };
    let s = &mut r.program.sources[0];
    s.columns[0].label = l.clone();
    s.columns[0].person = true;
    if let Grant::AllowRead(_, ts) = &mut r.context.grants[0] {
        *ts = tags
    }
    let bad = s.ty.2.as_mut().ok_or("bad")?;
    for t in [&mut s.ty.1, &mut *bad] {
        for f in &mut t.fields {
            f.label = l.clone()
        }
        t.membership = l.clone();
        t.order = l.clone();
        t.outcome = l.clone();
    }
    r.program.plans[0].0 = s.ty.1.clone();
    r.program.plans[1].0 = bad.clone();
    Ok(r)
}

#[test]
fn forged_visibility() -> TestResult {
    let r = sensitive()?;
    for arm in [0, 1] {
        for axis in 0..4 {
            let mut forged = r.clone();
            let t = &mut forged.program.plans[arm].0;
            match axis {
                0 => t.fields[0].label.tags.clear(),
                1 => t.membership.tags.clear(),
                2 => t.order.tags.clear(),
                _ => t.outcome.tags.clear(),
            }
            parity(&forged, Result::Error(Code::Invalid, bottom()))?;
        }
    }
    Ok(())
}

#[test]
fn suppression_clearance_requires_blending_and_real_coarsening() -> TestResult {
    let mut r = sensitive()?;
    let x = field(&r.program.plans[0].0.fields[0]);
    let mut group = closed(Base::Int, Term::Bucket(Box::new(x.clone()), 10));
    expr::annotate(&mut group, &r.program.plans[0].0.fields).map_err(|_| "bucket")?;
    let d =
        append(&mut r.program, Op::Derive(0, vec![("g".into(), group)])).map_err(|_| "derive")?;
    let aggs = vec![
        Agg::Count,
        Agg::Min(x.clone()),
        Agg::Max(x.clone()),
        Agg::Median(x.clone()),
        Agg::Percentile(x, 0),
    ];
    let s = append(
        &mut r.program,
        Op::Summarize(
            d,
            vec!["g".into()],
            aggs.into_iter()
                .enumerate()
                .map(|(i, a)| (format!("m{i}"), a))
                .collect(),
        ),
    )
    .map_err(|_| "summary")?;
    let j =
        append(&mut r.program, Op::Groups(s, 5, "id".into(), Mode::Mask)).map_err(|_| "mask")?;
    r.context
        .approvals
        .push((j, "suppression".into(), vec!["health".into()]));
    r.context.coarser.push((j, vec!["g".into()]));
    let t = &mut r.program.plans[j].0;
    t.fields[0].label.tags.clear();
    t.fields[1].label.tags.clear();
    r.live.inputs[0] = Input::RowsInput(
        0,
        (0..5)
            .map(|n| Record::Row(vec![Value(ScalarTy::required(Base::Int), Payload::Int(n))]))
            .collect(),
    );
    let expected = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, ..) = expected else {
        return Err("approved coarsening failed".into());
    };
    assert_eq!(bags[j].1[0][1].1, Payload::Int(5));
    parity(&r, expected)?;
    for idx in 2..6 {
        let mut forged = r.clone();
        forged.program.plans[j].0.fields[idx].label.tags.clear();
        parity(&forged, Result::Error(Code::Invalid, bottom()))?;
    }
    let mut missing = r.clone();
    missing.context.coarser.clear();
    parity(&missing, Result::Error(Code::Invalid, bottom()))?;
    if let Op::Derive(_, xs) = &mut r.program.plans[d].1
        && let Term::Bucket(_, width) = &mut xs[0].1.term
    {
        *width = 1
    }
    parity(&r, Result::Error(Code::Denied, bottom()))
}

#[test]
fn overlapping_origins() -> TestResult {
    for input in [include_str!("alias.eval"), include_str!("overlap.eval")] {
        let invalid = "(error 2.1 invalid (() trusted))\n";
        compare(input, invalid, invalid)?;
        let mut r = decode::<Request>(input.as_bytes()).map_err(|_| "fixture")?;
        let Plan(_, Op::Summarize(_, _, _)) = r.program.plans.pop().ok_or("missing reduction")?
        else {
            return Err("summary".into());
        };
        let Plan(_, Op::Derive(j, mut assignments)) =
            r.program.plans.pop().ok_or("missing conditional")?
        else {
            return Err("derive".into());
        };
        let e = &mut assignments[0].1;
        expr::annotate(e, &r.program.plans[j].0.fields).map_err(|_| "conditional")?;
        assert_eq!(e.grain.risk, Risk::NonAdditive);
        let picked =
            append(&mut r.program, Op::Derive(j, assignments)).map_err(|_| "materialization")?;
        let result = dana_core::oracle::eval(r.clone());
        assert!(matches!(result, Result::Ok(..)));
        parity(&r, result)?;
        let x = field(
            r.program.plans[picked]
                .0
                .fields
                .last()
                .ok_or("picked field")?,
        );
        let reductions = |e: Expr| {
            [
                Op::Summarize(picked, vec![], vec![("total".into(), Agg::Sum(e.clone()))]),
                Op::Window(
                    picked,
                    vec![],
                    vec![Order::Asc("id".into())],
                    vec![("total".into(), Win::RunningSum(e))],
                ),
            ]
        };
        let mut shadow = r.program.clone();
        let f = shadow.plans[picked]
            .0
            .fields
            .last_mut()
            .ok_or("picked field")?;
        f.grain.risk = Risk::Current;
        let control = reductions(field(f));
        for (op, allowed) in reductions(x).into_iter().zip(control) {
            assert_eq!(
                plan::infer(&r.program, r.program.plans.len(), &op),
                Err(Code::Invalid)
            );
            let ty = plan::infer(&shadow, shadow.plans.len(), &allowed).map_err(|_| "control")?;
            let mut rejected = r.clone();
            rejected.program.plans.push(Plan(ty, op));
            parity(&rejected, Result::Error(Code::Invalid, bottom()))?;
        }
    }
    Ok(())
}

#[test]
fn operand_domains_ignore_determinant_spelling() -> TestResult {
    let r = base_request()?;
    let mut a = r.program.plans[0].0.fields[0].clone();
    a.grain.origins = vec![
        Origin {
            plan: 0,
            stream: 0,
            determinant: vec!["id".into()],
        },
        Origin {
            plan: 0,
            stream: 0,
            determinant: vec!["alternate".into()],
        },
    ];
    let mut b = a.clone();
    b.name = "other".into();
    for (domain, stream, risk) in [
        (0, 0, Risk::Current),
        (0, 1, Risk::NonAdditive),
        (1, 0, Risk::Current),
    ] {
        b.grain.origins = vec![Origin {
            plan: domain,
            stream,
            determinant: vec![],
        }];
        let mut e = bin(Binary::Add, field(&a), field(&b));
        expr::annotate(&mut e, &[a.clone(), b.clone()]).map_err(|_| "annotation")?;
        assert_eq!(e.grain.risk, risk);
    }
    Ok(())
}
