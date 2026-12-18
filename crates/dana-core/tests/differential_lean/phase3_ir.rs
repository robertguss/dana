#![forbid(unsafe_code)]
use super::release_and_authz::{ann, append_plan, db_source, fld};
use super::*;
use dana_core::ir::{check::bottom, pattern, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

fn field_expr(fields: &[Field], name: &str) -> std::result::Result<Expr, &'static str> {
    let f = fields.iter().find(|f| f.name == name).ok_or("field")?;
    Ok(fld(f))
}

fn make_un(fields: &[Field], op: Unary, arg: Expr) -> Expr {
    let ty = match &op {
        Unary::ToInt => ScalarTy {
            base: Base::Int,
            nullable: arg.ty.nullable,
        },
        Unary::ToFloat => ScalarTy {
            base: Base::Float,
            nullable: arg.ty.nullable,
        },
        _ => arg.ty,
    };
    ann(
        Expr {
            ty,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Un(op, Box::new(arg)),
        },
        fields,
    )
}

#[test]
fn phase3b_to_int_and_to_float_lean_oracle_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let dt = ScalarTy::required(Base::Decimal);
    let ft = ScalarTy::required(Base::Float);
    let d_opt = ScalarTy::optional(Base::Decimal);
    let f_opt = ScalarTy::optional(Base::Float);
    let i_opt = ScalarTy::optional(Base::Int);
    let untrusted = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };

    let (s0, t0) = db_source(
        "nums",
        "nums",
        0,
        vec![
            ("id", it, bottom()),
            ("i", it, untrusted.clone()),
            ("d", dt, untrusted.clone()),
            ("f", ft, untrusted.clone()),
            ("d_opt", d_opt, untrusted.clone()),
            ("f_opt", f_opt, untrusted.clone()),
            ("i_opt", i_opt, untrusted.clone()),
        ],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0];
    r.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    r.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "nums".into()),
        vec![],
    )];

    let derive = Op::Derive(
        0,
        vec![
            (
                "d_to_i".into(),
                make_un(&t0.fields, Unary::ToInt, field_expr(&t0.fields, "d")?),
            ),
            (
                "f_to_i".into(),
                make_un(&t0.fields, Unary::ToInt, field_expr(&t0.fields, "f")?),
            ),
            (
                "i_to_f".into(),
                make_un(&t0.fields, Unary::ToFloat, field_expr(&t0.fields, "i")?),
            ),
            (
                "d_to_f".into(),
                make_un(&t0.fields, Unary::ToFloat, field_expr(&t0.fields, "d")?),
            ),
            (
                "d_opt_i".into(),
                make_un(&t0.fields, Unary::ToInt, field_expr(&t0.fields, "d_opt")?),
            ),
            (
                "f_opt_i".into(),
                make_un(&t0.fields, Unary::ToInt, field_expr(&t0.fields, "f_opt")?),
            ),
            (
                "i_opt_f".into(),
                make_un(&t0.fields, Unary::ToFloat, field_expr(&t0.fields, "i_opt")?),
            ),
        ],
    );
    let p1 = append_plan(&mut r.program, Some(&r.context), derive)?;

    let scale: i128 = 1_000_000_000_000_000_000;
    let row0 = vec![
        Value(it, Payload::Int(1)),
        Value(it, Payload::Int(42)),
        Value(dt, Payload::Decimal(3 * scale + 900_000_000_000_000_000)),
        Value(ft, Payload::Float((-7.9_f64).to_bits())),
        Value(d_opt, Payload::None),
        Value(
            f_opt,
            Payload::Float((-9_223_372_036_854_775_808.0_f64).to_bits()),
        ),
        Value(i_opt, Payload::None),
    ];
    let row1 = vec![
        Value(it, Payload::Int(2)),
        Value(it, Payload::Int(i64::MAX)),
        Value(dt, Payload::Decimal(-12 * scale - 750_000_000_000_000_000)),
        Value(ft, Payload::Float(0.0_f64.to_bits())),
        Value(d_opt, Payload::Decimal(5 * scale + 500_000_000_000_000_000)),
        Value(f_opt, Payload::None),
        Value(i_opt, Payload::Int(-99)),
    ];
    r.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(row0.clone()), Record::Row(row1.clone())],
    )];

    let mut out0 = row0.clone();
    out0.extend([
        Value(it, Payload::Int(3)),
        Value(it, Payload::Int(-7)),
        Value(ft, Payload::Float(42.0_f64.to_bits())),
        Value(ft, Payload::Float(3.9_f64.to_bits())),
        Value(i_opt, Payload::None),
        Value(i_opt, Payload::Int(i64::MIN)),
        Value(f_opt, Payload::None),
    ]);
    let mut out1 = row1.clone();
    out1.extend([
        Value(it, Payload::Int(-12)),
        Value(it, Payload::Int(0)),
        Value(ft, Payload::Float((i64::MAX as f64).to_bits())),
        Value(ft, Payload::Float((-12.75_f64).to_bits())),
        Value(i_opt, Payload::Int(5)),
        Value(i_opt, Payload::None),
        Value(f_opt, Payload::Float((-99.0_f64).to_bits())),
    ]);
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![row0, row1]), (p1, vec![out0, out1])],
            vec![],
            vec![],
        ),
    )?;

    let mut overflow_float = r.clone();
    overflow_float.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(1)),
            Value(dt, Payload::Decimal(scale)),
            Value(
                ft,
                Payload::Float(9_223_372_036_854_775_808.0_f64.to_bits()),
            ),
            Value(d_opt, Payload::None),
            Value(f_opt, Payload::None),
            Value(i_opt, Payload::None),
        ])],
    )];
    parity(
        &overflow_float,
        Result::Error(Code::Arithmetic, untrusted.clone()),
    )?;

    let mut overflow_dec = r.clone();
    overflow_dec.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(1)),
            Value(dt, Payload::Decimal((i128::from(i64::MAX) + 1) * scale)),
            Value(ft, Payload::Float(1.0_f64.to_bits())),
            Value(d_opt, Payload::None),
            Value(f_opt, Payload::None),
            Value(i_opt, Payload::None),
        ])],
    )];
    parity(&overflow_dec, Result::Error(Code::Arithmetic, untrusted))
}

#[test]
fn phase3b_validate_pattern_trust_discharge_and_rejection_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let tt = ScalarTy::required(Base::Text);
    let t_opt = ScalarTy::optional(Base::Text);
    let untrusted = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };

    let (s0, t0) = db_source(
        "codes",
        "codes",
        0,
        vec![
            ("id", it, bottom()),
            ("req", tt, untrusted.clone()),
            ("opt", t_opt, untrusted.clone()),
        ],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0];
    r.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    r.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "codes".into()),
        vec![],
    )];

    let pat = "^[A-Z]{2}-[0-9]{4}\\$$".to_owned();
    let req_e = make_un(
        &t0.fields,
        Unary::ValidatePattern(pat.clone()),
        field_expr(&t0.fields, "req")?,
    );
    let opt_e = make_un(
        &t0.fields,
        Unary::ValidatePattern(pat.clone()),
        field_expr(&t0.fields, "opt")?,
    );
    assert_eq!(req_e.label.trust, Trust::Trusted);
    assert_eq!(opt_e.label.trust, Trust::Untrusted);

    let p1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Derive(0, vec![("req_ok".into(), req_e), ("opt_ok".into(), opt_e)]),
    )?;

    let good_row = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text("AB-1234$".into())),
        Value(t_opt, Payload::None),
    ];
    r.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(good_row.clone())])];
    let mut expected_out = good_row.clone();
    expected_out.extend([
        Value(tt, Payload::Text("AB-1234$".into())),
        Value(t_opt, Payload::None),
    ]);
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![good_row]), (p1, vec![expected_out])],
            vec![],
            vec![],
        ),
    )?;

    let mut bad_val = r.clone();
    bad_val.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(it, Payload::Int(1)),
            Value(tt, Payload::Text("ab-1234$".into())),
            Value(t_opt, Payload::None),
        ])],
    )];
    parity(&bad_val, Result::Error(Code::Validation, untrusted.clone()))?;

    let mut invalid_pat = base_request()?;
    invalid_pat.program.sources = r.program.sources.clone();
    invalid_pat.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    invalid_pat.context.grants = r.context.grants.clone();
    let bad_expr = Expr {
        ty: tt,
        label: bottom(),
        failure: untrusted.clone(),
        grain: t0.fields[1].grain.clone(),
        term: Term::Un(
            Unary::ValidatePattern("[a-z".into()),
            Box::new(field_expr(&t0.fields, "req")?),
        ),
    };
    let mut bad_ty = t0.clone();
    bad_ty.fields.push(Field {
        name: "bad".into(),
        ty: tt,
        label: bottom(),
        grain: t0.fields[1].grain.clone(),
        generation: Gen::Raw,
    });
    bad_ty.outcome = untrusted.clone();
    invalid_pat
        .program
        .plans
        .push(Plan(bad_ty, Op::Derive(0, vec![("bad".into(), bad_expr)])));
    parity(&invalid_pat, Result::Error(Code::Invalid, bottom()))?;

    for bad in [
        "",
        "^$",
        "[a-z",
        "(abc",
        "a{65}",
        "a{5,2}",
        "\\z",
        "a\nb",
        &"a".repeat(129),
        "(((((((((((((((((a)))))))))))))))))",
        "(a|b|c|d){64}",
    ] {
        assert!(!pattern::valid_pattern(bad), "should reject {bad:?}");
    }
    assert!(pattern::valid_pattern("(a+)+b"));
    assert!(!pattern::match_pattern("(a+)+b", &"a".repeat(5_000)));

    for nested_empty in [
        "((((()){64}){64}){64}){64}",
        "((((a{0}){64}){64}){64}){64}",
        "((((|){64}){64}){64}){64}",
    ] {
        assert!(
            pattern::valid_pattern(nested_empty),
            "nested empty pattern should normalize cleanly: {nested_empty}"
        );
        assert!(pattern::match_pattern(nested_empty, ""));
        assert!(!pattern::match_pattern(nested_empty, "a"));
    }

    let mut nested_req = base_request()?;
    nested_req.program.sources = r.program.sources.clone();
    nested_req.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    nested_req.context.grants = r.context.grants.clone();
    let nested_e = make_un(
        &t0.fields,
        Unary::ValidatePattern("((((()){64}){64}){64}){64}".into()),
        field_expr(&t0.fields, "req")?,
    );
    let nested_p = append_plan(
        &mut nested_req.program,
        Some(&nested_req.context),
        Op::Derive(0, vec![("empty_ok".into(), nested_e)]),
    )?;
    let empty_row = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text(String::new())),
        Value(t_opt, Payload::None),
    ];
    nested_req.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(empty_row.clone())])];
    let mut empty_out = empty_row.clone();
    empty_out.push(Value(tt, Payload::Text(String::new())));
    parity(
        &nested_req,
        Result::Ok(
            vec![(0, vec![empty_row]), (nested_p, vec![empty_out])],
            vec![],
            vec![],
        ),
    )?;

    let boundary_ok_pat = format!("(a{}){{64}}", "()".repeat(13));
    let boundary_bad_pat = format!("(a{}){{64}}", "()".repeat(14));
    assert!(pattern::valid_pattern(&boundary_ok_pat));
    assert!(!pattern::valid_pattern(&boundary_bad_pat));

    let mut b_ok = base_request()?;
    b_ok.program.sources = r.program.sources.clone();
    b_ok.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    b_ok.context.grants = r.context.grants.clone();
    let b_ok_e = make_un(
        &t0.fields,
        Unary::ValidatePattern(boundary_ok_pat),
        field_expr(&t0.fields, "req")?,
    );
    let b_ok_p = append_plan(
        &mut b_ok.program,
        Some(&b_ok.context),
        Op::Derive(0, vec![("ok".into(), b_ok_e)]),
    )?;
    let a64 = "a".repeat(64);
    let a64_row = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text(a64.clone())),
        Value(t_opt, Payload::None),
    ];
    b_ok.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(a64_row.clone())])];
    let mut a64_out = a64_row.clone();
    a64_out.push(Value(tt, Payload::Text(a64)));
    parity(
        &b_ok,
        Result::Ok(
            vec![(0, vec![a64_row]), (b_ok_p, vec![a64_out])],
            vec![],
            vec![],
        ),
    )?;

    let mut b_bad = base_request()?;
    b_bad.program.sources = r.program.sources.clone();
    b_bad.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    b_bad.context.grants = r.context.grants.clone();
    let b_bad_e = Expr {
        ty: tt,
        label: bottom(),
        failure: untrusted,
        grain: t0.fields[1].grain.clone(),
        term: Term::Un(
            Unary::ValidatePattern(boundary_bad_pat),
            Box::new(field_expr(&t0.fields, "req")?),
        ),
    };
    let mut b_bad_ty = t0.clone();
    b_bad_ty.fields.push(Field {
        name: "bad".into(),
        ty: tt,
        label: bottom(),
        grain: t0.fields[1].grain.clone(),
        generation: Gen::Raw,
    });
    b_bad_ty.outcome = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    b_bad
        .program
        .plans
        .push(Plan(b_bad_ty, Op::Derive(0, vec![("bad".into(), b_bad_e)])));
    parity(&b_bad, Result::Error(Code::Invalid, bottom()))?;
    Ok(())
}

#[test]
fn phase3b_nullable_join_and_summary_subkey_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let i_opt = ScalarTy::optional(Base::Int);

    let (mut s0, t0) = db_source(
        "people",
        "people",
        0,
        vec![("person_id", it, bottom()), ("grp", it, bottom())],
        vec![vec!["person_id".into()]],
    );
    s0.columns[0].person = true;
    let (s1, t1) = db_source(
        "events",
        "events",
        1,
        vec![("person_id", i_opt, bottom()), ("pts", it, bottom())],
        vec![],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0, s1];
    r.program.plans = vec![
        Plan(t0.clone(), Op::Read(0, Arm::Ok)),
        Plan(t1.clone(), Op::Read(1, Arm::Ok)),
    ];
    r.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "people".into()), vec![]),
        Grant::AllowRead(Target::Db("db".into(), "events".into()), vec![]),
    ];

    let direct_sum = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(
            0,
            vec!["person_id".into(), "grp".into()],
            vec![("n".into(), Agg::Count)],
        ),
    )?;
    assert!(
        r.program.plans[direct_sum]
            .0
            .grain
            .covers(&["person_id".into()]),
        "retained subkey person_id must survive summarize"
    );

    let joined = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Join(Kind::Many, 0, 1, vec!["person_id".into()]),
    )?;
    let joined_ty = r.program.plans[joined].0.clone();
    let summed = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(
            joined,
            vec!["person_id".into()],
            vec![(
                "total".into(),
                Agg::Sum(field_expr(&joined_ty.fields, "pts")?),
            )],
        ),
    )?;
    assert!(
        r.program.plans[summed]
            .0
            .grain
            .covers(&["person_id".into()]),
        "post-join summarize on person_id must be keyed by person_id"
    );

    let p_rows = vec![
        vec![Value(it, Payload::Int(1)), Value(it, Payload::Int(10))],
        vec![Value(it, Payload::Int(2)), Value(it, Payload::Int(20))],
    ];
    let e_rows = vec![
        vec![Value(i_opt, Payload::Int(1)), Value(it, Payload::Int(5))],
        vec![Value(i_opt, Payload::Int(1)), Value(it, Payload::Int(7))],
        vec![Value(i_opt, Payload::None), Value(it, Payload::Int(99))],
    ];
    r.live.inputs = vec![
        Input::RowsInput(0, p_rows.iter().cloned().map(Record::Row).collect()),
        Input::RowsInput(1, e_rows.iter().cloned().map(Record::Row).collect()),
    ];

    let direct_rows = vec![
        vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(10)),
            Value(it, Payload::Int(1)),
        ],
        vec![
            Value(it, Payload::Int(2)),
            Value(it, Payload::Int(20)),
            Value(it, Payload::Int(1)),
        ],
    ];
    let joined_rows = vec![
        vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(10)),
            Value(it, Payload::Int(5)),
        ],
        vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(10)),
            Value(it, Payload::Int(7)),
        ],
    ];
    let sum_rows = vec![vec![
        Value(it, Payload::Int(1)),
        Value(it, Payload::Int(12)),
    ]];
    parity(
        &r,
        Result::Ok(
            vec![
                (0, p_rows),
                (1, e_rows),
                (direct_sum, direct_rows),
                (joined, joined_rows),
                (summed, sum_rows),
            ],
            vec![],
            vec![],
        ),
    )
}
