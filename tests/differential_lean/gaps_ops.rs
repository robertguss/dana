#![forbid(unsafe_code)]
use super::gaps_security::{ann, db_request, int_lit};
use super::*;
use dana::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn float_aggregations_and_boundaries() -> TestResult {
    let it = ScalarTy(Base::Int, false);
    let ft = ScalarTy(Base::Float, false);
    let fval = |x: f64| Value(ft, Payload::Float(x.to_bits()));
    let rows = vec![
        vec![Value(it, Payload::Int(1)), fval(1.0)],
        vec![Value(it, Payload::Int(2)), fval(3.0)],
        vec![Value(it, Payload::Int(3)), fval(f64::from_bits(1))],
    ];
    let mut r = db_request(
        vec![("id", it, bottom(), None), ("x", ft, bottom(), None)],
        vec![vec!["id".into()]],
        rows,
    )?;
    let fx = field(&r.0.2[0].0.0[1]);
    let s = append(
        &mut r.0,
        Op::Summarize(
            0,
            vec![],
            vec![
                ("sm".into(), Agg::Sum(fx.clone())),
                ("mn".into(), Agg::Mean(fx.clone())),
                ("vr".into(), Agg::Variance(fx.clone())),
                ("sd".into(), Agg::Stddev(fx.clone())),
                ("md".into(), Agg::Median(fx.clone())),
                (
                    "p25".into(),
                    Agg::Percentile(fx.clone(), 250_000_000_000_000_000),
                ),
            ],
        ),
    )
    .map_err(|_| "summarize")?;
    let res = dana::oracle::eval(r.clone(), &mut vec![]);
    let Result::Ok(ref bags, ..) = res else {
        return Err("float summarize failed".into());
    };
    assert_eq!(bags[s].1.len(), 1);
    assert_eq!(bags[s].1[0].len(), 6);
    parity(&r, res)?;

    let mut r_ovf = db_request(
        vec![("id", it, bottom(), None), ("x", ft, bottom(), None)],
        vec![vec!["id".into()]],
        vec![
            vec![Value(it, Payload::Int(1)), fval(f64::MAX)],
            vec![Value(it, Payload::Int(2)), fval(f64::MAX)],
        ],
    )?;
    let fx2 = field(&r_ovf.0.2[0].0.0[1]);
    append(
        &mut r_ovf.0,
        Op::Summarize(0, vec![], vec![("sm".into(), Agg::Sum(fx2))]),
    )
    .map_err(|_| "sum")?;
    parity(&r_ovf, Result::Error(Code::Arithmetic, bottom()))
}

#[test]
fn coarsened_rounded_and_mode_drop() -> TestResult {
    let it = ScalarTy(Base::Int, false);
    let dt = ScalarTy(Base::Date, false);
    let dct = ScalarTy(Base::Decimal, false);
    let pii = Label(vec!["pii".into()], Trust::Trusted);
    let mut rows = vec![];
    for i in 1..=5 {
        rows.push(vec![
            Value(it, Payload::Int(i)),
            Value(dt, Payload::Date(11016)),
            Value(dct, Payload::Decimal(1_550_000_000_000_000_000)),
        ]);
    }
    rows.push(vec![
        Value(it, Payload::Int(6)),
        Value(dt, Payload::Date(11047)),
        Value(dct, Payload::Decimal(2_550_000_000_000_000_000)),
    ]);
    let mut r = db_request(
        vec![
            ("person", it, pii.clone(), None),
            ("d", dt, pii.clone(), None),
            ("amt", dct, pii.clone(), None),
        ],
        vec![vec!["person".into()]],
        rows,
    )?;
    r.0.1[0].2[0].5 = true;
    r.1.3 = vec![Grant::AllowRead(
        Target::Db("db".into(), "items".into()),
        vec!["pii".into()],
    )];
    let co = ann(
        closed(
            Base::Date,
            Term::Un(Unary::Coarsen, Box::new(field(&r.0.2[0].0.0[1]))),
        ),
        &r.0.2[0].0.0,
    );
    let rd = ann(
        closed(
            Base::Decimal,
            Term::Round(Box::new(field(&r.0.2[0].0.0[2])), 1),
        ),
        &r.0.2[0].0.0,
    );
    let d1 = append(
        &mut r.0,
        Op::Derive(0, vec![("mo".into(), co), ("amt_r".into(), rd)]),
    )
    .map_err(|_| "derive")?;
    assert_eq!(r.0.2[d1].0.0[3].4, Gen::Coarsened);
    assert_eq!(r.0.2[d1].0.0[4].4, Gen::Rounded);
    let sm = append(
        &mut r.0,
        Op::Summarize(
            d1,
            vec!["mo".into(), "amt_r".into()],
            vec![("n".into(), Agg::Count)],
        ),
    )
    .map_err(|_| "summarize")?;
    let grp = r.0.2.len();
    r.1.4.push((grp, "suppression".into(), vec!["pii".into()]));
    r.1.5.push((grp, vec!["mo".into(), "amt_r".into()]));
    let grp_op = Op::Groups(sm, 5, "person".into(), Mode::Drop);
    let grp_ty =
        dana::ir::plan::infer_with(&r.0, grp, &grp_op, Some(&r.1)).map_err(|_| "groups")?;
    r.0.2.push(Plan(grp_ty, grp_op));
    assert!(r.0.2[grp].0.1.0.is_empty());
    let res = dana::oracle::eval(r.clone(), &mut vec![]);
    let Result::Ok(ref bags, ..) = res else {
        return Err("mode drop failed".into());
    };
    assert!(bags[grp].1.is_empty());
    parity(&r, res)?;

    let mut r_id = db_request(
        vec![
            ("person", it, pii.clone(), None),
            ("amt", dct, pii.clone(), None),
        ],
        vec![vec!["person".into()]],
        vec![],
    )?;
    r_id.0.1[0].2[0].5 = true;
    r_id.1.3 = vec![Grant::AllowRead(
        Target::Db("db".into(), "items".into()),
        vec!["pii".into()],
    )];
    let rd18 = ann(
        closed(
            Base::Decimal,
            Term::Round(Box::new(field(&r_id.0.2[0].0.0[1])), 18),
        ),
        &r_id.0.2[0].0.0,
    );
    let di =
        append(&mut r_id.0, Op::Derive(0, vec![("amt18".into(), rd18)])).map_err(|_| "derive")?;
    assert_eq!(r_id.0.2[di].0.0[2].4, Gen::Rounded);
    let si = append(
        &mut r_id.0,
        Op::Summarize(di, vec!["amt18".into()], vec![("n".into(), Agg::Count)]),
    )
    .map_err(|_| "summarize")?;
    let mut g_ty = r_id.0.2[si].0.clone();
    g_ty.0[0].2.0.clear();
    g_ty.0[1].2.0.clear();
    g_ty.1.0.clear();
    g_ty.2.0.clear();
    let gi = r_id.0.2.len();
    r_id.0
        .2
        .push(Plan(g_ty, Op::Groups(si, 5, "person".into(), Mode::Drop)));
    r_id.1
        .4
        .push((gi, "suppression".into(), vec!["pii".into()]));
    r_id.1.5.push((gi, vec!["amt18".into()]));
    parity(&r_id, Result::Error(Code::Denied, bottom()))?;

    let mut r_int_dec = r_id.clone();
    r_int_dec.0.2.truncate(1);
    r_int_dec.1.4.clear();
    r_int_dec.1.5.clear();
    let td = ann(
        closed(
            Base::Decimal,
            Term::Round(
                Box::new(closed(
                    Base::Decimal,
                    Term::Un(Unary::ToDecimal, Box::new(field(&r_int_dec.0.2[0].0.0[0]))),
                )),
                0,
            ),
        ),
        &r_int_dec.0.2[0].0.0,
    );
    let d_td = append(&mut r_int_dec.0, Op::Derive(0, vec![("exact".into(), td)]))
        .map_err(|_| "derive")?;
    let s_td = append(
        &mut r_int_dec.0,
        Op::Summarize(d_td, vec!["exact".into()], vec![("n".into(), Agg::Count)]),
    )
    .map_err(|_| "summarize")?;
    let mut g_td = r_int_dec.0.2[s_td].0.clone();
    g_td.0[0].2.0.clear();
    g_td.0[1].2.0.clear();
    g_td.1.0.clear();
    let gi_td = r_int_dec.0.2.len();
    r_int_dec
        .0
        .2
        .push(Plan(g_td, Op::Groups(s_td, 5, "person".into(), Mode::Drop)));
    r_int_dec
        .1
        .4
        .push((gi_td, "suppression".into(), vec!["pii".into()]));
    r_int_dec.1.5.push((gi_td, vec!["exact".into()]));
    parity(&r_int_dec, Result::Error(Code::Denied, bottom()))?;

    let mut r_cells = r.clone();
    r_cells.0.2.pop();
    r_cells.1.4.clear();
    r_cells.1.5.clear();
    let mut c_ty = r_cells.0.2[sm].0.clone();
    c_ty.0[0].2.0.clear();
    c_ty.0[2].1.1 = true;
    c_ty.0[2].2.0.clear();
    let ci = r_cells.0.2.len();
    r_cells.0.2.push(Plan(
        c_ty,
        Op::Cells(sm, 5, "person".into(), vec!["n".into()]),
    ));
    r_cells
        .1
        .4
        .push((ci, "suppression".into(), vec!["pii".into()]));
    r_cells.1.5.push((ci, vec!["mo".into()]));
    parity(&r_cells, Result::Error(Code::Denied, bottom()))?;

    let mut r_shadow = r_id.clone();
    r_shadow.0.2.truncate(1);
    r_shadow.1.4.clear();
    r_shadow.1.5.clear();
    let dr = append(&mut r_shadow.0, Op::Drop(0, vec!["person".into()])).map_err(|_| "drop")?;
    let wn = append(
        &mut r_shadow.0,
        Op::Window(
            dr,
            vec![],
            vec![Order::Asc("amt".into())],
            vec![("person".into(), Win::RowNumber)],
        ),
    )
    .map_err(|_| "window")?;
    let sw = append(
        &mut r_shadow.0,
        Op::Summarize(wn, vec![], vec![("n".into(), Agg::Count)]),
    )
    .map_err(|_| "summarize")?;
    let shadow_ty = r_shadow.0.2[sw].0.clone();
    r_shadow.0.2.push(Plan(
        shadow_ty,
        Op::Groups(sw, 5, "person".into(), Mode::Drop),
    ));
    parity(&r_shadow, Result::Error(Code::Invalid, bottom()))
}

#[test]
fn relational_and_grain_edge_cases() -> TestResult {
    let it = ScalarTy(Base::Int, false);
    let mut r = db_request(
        vec![
            ("k", it, bottom(), None),
            ("grp", it, bottom(), None),
            ("v", it, bottom(), None),
        ],
        vec![vec!["k".into()]],
        vec![
            vec![
                Value(it, Payload::Int(1)),
                Value(it, Payload::Int(10)),
                Value(it, Payload::Int(5)),
            ],
            vec![
                Value(it, Payload::Int(2)),
                Value(it, Payload::Int(10)),
                Value(it, Payload::Int(15)),
            ],
            vec![
                Value(it, Payload::Int(3)),
                Value(it, Payload::Int(20)),
                Value(it, Payload::Int(30)),
            ],
        ],
    )?;
    let r2_fields = vec![
        Field(
            "k".into(),
            it,
            bottom(),
            ColGrain(Risk::Current, vec![Origin(1, vec![])]),
            Gen::Raw,
        ),
        Field(
            "rv".into(),
            it,
            bottom(),
            ColGrain(Risk::Current, vec![Origin(1, vec![])]),
            Gen::Raw,
        ),
    ];
    let r2_cols = vec![
        Column(
            "k".into(),
            "k".into(),
            it,
            bottom(),
            Risk::Current,
            false,
            None,
        ),
        Column(
            "rv".into(),
            "rv".into(),
            it,
            bottom(),
            Risk::Current,
            false,
            None,
        ),
    ];
    let r2_ty = TableTy(
        r2_fields,
        bottom(),
        bottom(),
        Grain(vec![], false),
        bottom(),
    );
    r.0.1.push(Source(
        "right".into(),
        SourceTy(
            Adapter::Db("db".into(), "right".into()),
            r2_ty.clone(),
            None,
        ),
        r2_cols,
        vec![],
    ));
    r.1.3.push(Grant::AllowRead(
        Target::Db("db".into(), "right".into()),
        vec![],
    ));
    r.2.0.push(Input::RowsInput(
        1,
        vec![
            Record::Row(vec![
                Value(it, Payload::Int(1)),
                Value(it, Payload::Int(100)),
            ]),
            Record::Row(vec![
                Value(it, Payload::Int(1)),
                Value(it, Payload::Int(200)),
            ]),
        ],
    ));
    let right_plan = append(&mut r.0, Op::Read(1, Arm::Ok)).map_err(|_| "read")?;
    let lj = append(
        &mut r.0,
        Op::Join(Kind::LeftMany, 0, right_plan, vec!["k".into()]),
    )
    .map_err(|_| "left")?;
    let aj = append(
        &mut r.0,
        Op::Join(Kind::Anti, 0, right_plan, vec!["k".into()]),
    )
    .map_err(|_| "anti")?;
    let fv = field(&r.0.2[0].0.0[2]);
    let w = append(
        &mut r.0,
        Op::Window(
            0,
            vec!["grp".into()],
            vec![Order::Asc("v".into())],
            vec![
                ("rn".into(), Win::RowNumber),
                ("rk".into(), Win::Rank),
                ("rs".into(), Win::RunningSum(fv.clone())),
                ("rm".into(), Win::RollingMean(fv.clone(), 2)),
                ("lg".into(), Win::Lag(fv.clone())),
                ("ld".into(), Win::Lead(fv.clone())),
            ],
        ),
    )
    .map_err(|_| "window")?;
    let cond = ann(
        closed(
            Base::Bool,
            Term::Bin(Binary::Gt, Box::new(fv.clone()), Box::new(int_lit(10))),
        ),
        &r.0.2[0].0.0,
    );
    let flt = append(&mut r.0, Op::Where(0, cond.clone())).map_err(|_| "where")?;
    let ci = append(
        &mut r.0,
        Op::Summarize(0, vec![], vec![("big".into(), Agg::CountIf(cond))]),
    )
    .map_err(|_| "count_if")?;
    let sh = append(&mut r.0, Op::Shuffle(0)).map_err(|_| "shuffle")?;
    r.2.1.push((sh, 3, vec![2, 0, 1]));
    let res = dana::oracle::eval(r.clone(), &mut vec![]);
    let Result::Ok(ref bags, ..) = res else {
        return Err("relational edge cases failed".into());
    };
    assert_eq!(bags[lj].1.len(), 4);
    assert_eq!(bags[lj].1[2][3].1, Payload::None);
    assert_eq!(bags[aj].1.len(), 2);
    assert_eq!(bags[w].1.len(), 3);
    assert_eq!(bags[flt].1.len(), 2);
    assert_eq!(bags[ci].1[0][0].1, Payload::Int(2));
    assert_eq!(bags[sh].1[0][0].1, Payload::Int(3));
    assert_eq!(bags[sh].1[1][0].1, Payload::Int(1));
    assert_eq!(bags[sh].1[2][0].1, Payload::Int(2));
    parity(&r, res)?;

    let fv_fan = field(&r.0.2[lj].0.0[2]);
    let pred_fan = ann(
        closed(
            Base::Bool,
            Term::Bin(Binary::Gt, Box::new(fv_fan.clone()), Box::new(int_lit(0))),
        ),
        &r.0.2[lj].0.0,
    );
    for agg in [
        Agg::Stddev(fv_fan.clone()),
        Agg::Variance(fv_fan.clone()),
        Agg::Median(fv_fan.clone()),
        Agg::Percentile(fv_fan.clone(), 500_000_000_000_000_000),
        Agg::CountIf(pred_fan),
    ] {
        let mut r_bad = r.clone();
        r_bad.0.2.push(Plan(
            r.0.2[ci].0.clone(),
            Op::Summarize(lj, vec![], vec![("m".into(), agg)]),
        ));
        parity(&r_bad, Result::Error(Code::Invalid, bottom()))?;
    }
    Ok(())
}

#[test]
fn hazardous_csv_db_upsert_and_divergence_regressions() -> TestResult {
    let it = ScalarTy(Base::Int, false);
    let tt = ScalarTy(Base::Text, false);
    let cells = [
        "=1+1",
        "+cmd",
        "-2",
        "@sum",
        "\tfoo",
        "  =1+1",
        "\u{00a0}=1+1",
        "plain",
    ];
    let rows = cells
        .iter()
        .enumerate()
        .map(|(i, s)| {
            vec![
                Value(it, Payload::Int(i as i64 + 1)),
                Value(tt, Payload::Text((*s).into())),
            ]
        })
        .collect::<Vec<_>>();
    let mut r = db_request(
        vec![("id", it, bottom(), None), ("txt", tt, bottom(), None)],
        vec![vec!["id".into()]],
        rows.clone(),
    )?;
    r.1.3
        .push(Grant::AllowWrite(Target::File("out.csv".into()), vec![]));
    r.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, true),
            r.0.2[0].0.clone(),
            vec![],
        ),
        0,
    )];
    let expected_rows = cells
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let out = if *s == "plain" {
                (*s).to_string()
            } else {
                format!("'{s}")
            };
            vec![
                Value(it, Payload::Int(i as i64 + 1)),
                Value(tt, Payload::Text(out)),
            ]
        })
        .collect::<Vec<_>>();
    parity(
        &r,
        Result::Ok(
            vec![(0, rows)],
            vec![],
            vec![Intent(0, expected_rows)],
            vec![],
        ),
    )?;

    let mut r_dup = db_request(
        vec![("k", it, bottom(), None)],
        vec![],
        vec![
            vec![Value(it, Payload::Int(1))],
            vec![Value(it, Payload::Int(1))],
        ],
    )?;
    r_dup.1.3.push(Grant::AllowWrite(
        Target::Db("db".into(), "out".into()),
        vec![],
    ));
    r_dup.0.3 = vec![Sink(
        "up".into(),
        SinkTy(
            Destination::DbUpsert("db".into(), "out".into(), vec!["k".into()]),
            r_dup.0.2[0].0.clone(),
            vec![],
        ),
        0,
    )];
    parity(&r_dup, Result::Error(Code::Duplicate, bottom()))?;
    r_dup.2.0[0] = Input::RowsInput(
        0,
        vec![
            Record::Row(vec![Value(it, Payload::Int(1))]),
            Record::Row(vec![Value(it, Payload::Int(2))]),
        ],
    );
    let ok_rows = vec![
        vec![Value(it, Payload::Int(1))],
        vec![Value(it, Payload::Int(2))],
    ];
    parity(
        &r_dup,
        Result::Ok(
            vec![(0, ok_rows.clone())],
            vec![],
            vec![Intent(0, ok_rows)],
            vec![],
        ),
    )?;

    let pii = Label(vec!["pii".into()], Trust::Trusted);
    let mut r_nbsp = db_request(vec![("id", it, pii, None)], vec![vec!["id".into()]], vec![])?;
    r_nbsp.1.3 = vec![Grant::AllowRead(
        Target::Db("db".into(), "items".into()),
        vec!["pii".into()],
    )];
    let mut dec_ty = r_nbsp.0.2[0].0.clone();
    dec_ty.0[0].2.0.clear();
    r_nbsp.0.2.push(Plan(
        dec_ty,
        Op::Declassify(0, "id".into(), "\u{00a0}".into()),
    ));
    r_nbsp.1.4.push((1, "\u{00a0}".into(), vec!["pii".into()]));
    parity(&r_nbsp, Result::Error(Code::Denied, bottom()))?;

    let mut r_fix = db_request(vec![("id", it, bottom(), None)], vec![], vec![])?;
    let div0 = ann(
        closed(
            Base::Int,
            Term::Bin(Binary::Div, Box::new(int_lit(1)), Box::new(int_lit(0))),
        ),
        &[],
    );
    r_fix.0.4.push(Test(
        "precedence".into(),
        vec![Fake::Rows(0, vec![vec![div0]])],
        vec![],
    ));
    r_fix.3.push(Environment(
        vec![Input::RowsInput(1, vec![])],
        vec![],
        vec![],
    ));
    parity(&r_fix, Result::Error(Code::Invalid, bottom()))
}
