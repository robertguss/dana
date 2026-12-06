#![forbid(unsafe_code)]
use super::*;
use dana::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

pub(super) fn lit(ty: ScalarTy, p: Payload) -> Expr {
    Expr(
        ty,
        bottom(),
        bottom(),
        ColGrain(Risk::Current, vec![]),
        Term::Lit(Value(ty, p)),
    )
}

pub(super) fn int_lit(n: i64) -> Expr {
    lit(ScalarTy(Base::Int, false), Payload::Int(n))
}

pub(super) fn text_lit(s: &str) -> Expr {
    lit(ScalarTy(Base::Text, false), Payload::Text(s.into()))
}

pub(super) fn ann(mut e: Expr, fs: &[Field]) -> Expr {
    assert_eq!(expr::annotate(&mut e, fs), Ok(()));
    e
}

pub(super) fn db_request(
    cols: Vec<(&str, ScalarTy, Label, Option<Expr>)>,
    keys: Vec<Vec<String>>,
    rows: Vec<Vec<Value>>,
) -> std::result::Result<Request, Box<dyn std::error::Error>> {
    let mut r = base_request()?;
    let l = bottom();
    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    let origins = if grain.0.is_empty() {
        vec![Origin(0, vec![])]
    } else {
        grain.0.iter().map(|k| Origin(0, k.clone())).collect()
    };
    let fields = cols
        .iter()
        .map(|(n, ty, lab, _)| {
            Field(
                (*n).into(),
                *ty,
                lab.clone(),
                ColGrain(Risk::Current, origins.clone()),
                Gen::Raw,
            )
        })
        .collect::<Vec<_>>();
    let columns = cols
        .into_iter()
        .map(|(n, ty, lab, pred)| {
            let p = pred.map(|e| ann(e, &fields));
            Column(n.into(), n.into(), ty, lab, Risk::Current, false, p)
        })
        .collect::<Vec<_>>();
    let order = keys
        .first()
        .map(|k| {
            k.iter()
                .filter_map(|n| fields.iter().find(|f| &f.0 == n))
                .fold(l.clone(), |acc, f| acc.join(&f.2))
        })
        .unwrap_or_else(|| fields.iter().fold(l.clone(), |acc, f| acc.join(&f.2)));
    let outcome = fields.iter().fold(l.join(&order), |acc, f| acc.join(&f.2));
    let t = TableTy(fields, l.clone(), order, grain, outcome);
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
    r.2 = Environment(
        vec![Input::RowsInput(
            0,
            rows.into_iter().map(Record::Row).collect(),
        )],
        vec![],
        vec![],
    );
    Ok(r)
}

#[test]
fn export_gate_and_post_release_export() -> TestResult {
    let pii = Label(vec!["pii".into()], Trust::Trusted);
    let ty = ScalarTy(Base::Int, false);
    let row = vec![Value(ty, Payload::Int(42))];
    let mut r = db_request(
        vec![("id", ty, pii.clone(), None)],
        vec![vec!["id".into()]],
        vec![row.clone()],
    )?;
    r.1.3 = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec!["pii".into()]),
    ];
    r.0.3 = vec![Sink(
        "out".into(),
        SinkTy(
            Destination::File("out.csv".into(), true, true),
            r.0.2[0].0.clone(),
            vec!["pii".into()],
        ),
        0,
    )];
    r.1.2 = false;
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.1.2 = true;
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.1.3.push(Grant::AllowExport(
        Target::File("out.csv".into()),
        vec!["health".into()],
    ));
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.1.3.pop();
    r.1.3.push(Grant::AllowExport(
        Target::File("out.csv".into()),
        vec!["pii".into()],
    ));
    r.0.3[0].1.0 = Destination::File("out.csv".into(), false, true);
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.0.3[0].1.0 = Destination::File("out.csv".into(), true, true);
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![row.clone()])],
            vec![],
            vec![Intent(0, vec![row.clone()])],
            vec![],
        ),
    )?;
    let k = append(&mut r.0, Op::Declassify(0, "id".into(), "approved".into()))
        .map_err(|_| "declassify")?;
    r.0.2[k].0.0[0].2.0.clear();
    r.0.2[k].0.2.0.clear();
    r.0.2[k].0.4.0.clear();
    r.0.1[0].1.1.2.0.clear();
    r.0.1[0].1.1.4.0.clear();
    r.0.1[0].3.clear();
    r.0.1[0].1.1.3 = Grain(vec![], false);
    r.0.1[0].1.1.0[0].3.1.clear();
    r.0.2[0].0 = r.0.1[0].1.1.clone();
    r.0.2.truncate(1);
    let mut r2 = db_request(
        vec![
            ("id", ty, bottom(), None),
            ("secret_num", ty, pii.clone(), None),
        ],
        vec![vec!["id".into()]],
        vec![vec![Value(ty, Payload::Int(1)), Value(ty, Payload::Int(9))]],
    )?;
    r2.1.3 = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("rel.csv".into()), vec!["pii".into()]),
    ];
    let dec = append(
        &mut r2.0,
        Op::Declassify(0, "secret_num".into(), "ticket".into()),
    )
    .map_err(|_| "declassify")?;
    r2.0.2[dec].0.0[1].2.0.clear();
    r2.1.4 = vec![(dec, "ticket".into(), vec!["pii".into()])];
    r2.0.3 = vec![Sink(
        "rel".into(),
        SinkTy(
            Destination::File("rel.csv".into(), true, true),
            r2.0.2[dec].0.clone(),
            vec!["pii".into()],
        ),
        dec,
    )];
    r2.1.2 = false;
    parity(&r2, Result::Error(Code::Denied, bottom()))?;
    r2.1.2 = true;
    parity(&r2, Result::Error(Code::Denied, bottom()))?;
    r2.1.3.push(Grant::AllowExport(
        Target::File("rel.csv".into()),
        vec!["pii".into()],
    ));
    let expected_row = vec![Value(ty, Payload::Int(1)), Value(ty, Payload::Int(9))];
    parity(
        &r2,
        Result::Ok(
            vec![
                (0, vec![expected_row.clone()]),
                (1, vec![expected_row.clone()]),
            ],
            vec![],
            vec![Intent(0, vec![expected_row])],
            vec![],
        ),
    )
}

#[test]
fn validate_token_discharge_and_unsanitized_csv_control() -> TestResult {
    let it = ScalarTy(Base::Int, false);
    let tt = ScalarTy(Base::Text, false);
    let ntt = ScalarTy(Base::Text, true);
    let unt = Label(vec![], Trust::Untrusted);
    let row = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text("ok_token".into())),
        Value(ntt, Payload::Text("ok_null".into())),
        Value(it, Payload::Int(2)),
    ];
    let make_base = || {
        let mut r = db_request(
            vec![
                ("id", it, bottom(), None),
                ("raw_tag", tt, unt.clone(), None),
                ("null_tag", ntt, unt.clone(), None),
                ("raw_num", it, unt.clone(), None),
            ],
            vec![vec!["id".into()]],
            vec![row.clone()],
        )?;
        r.1.3
            .push(Grant::AllowWrite(Target::File("out.csv".into()), vec![]));
        Ok::<Request, Box<dyn std::error::Error>>(r)
    };
    let mut r = make_base()?;
    let vt = ann(
        closed(
            Base::Text,
            Term::Un(Unary::ValidateToken, Box::new(field(&r.0.2[0].0.0[1]))),
        ),
        &r.0.2[0].0.0,
    );
    let d = append(&mut r.0, Op::Derive(0, vec![("tok".into(), vt)])).map_err(|_| "derive")?;
    let sel =
        append(&mut r.0, Op::Select(d, vec!["id".into(), "tok".into()])).map_err(|_| "select")?;
    r.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r.0.2[sel].0.clone(),
            vec![],
        ),
        sel,
    )];
    let out_row = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text("ok_token".into())),
    ];
    let d_row = vec![
        row[0].clone(),
        row[1].clone(),
        row[2].clone(),
        row[3].clone(),
        Value(tt, Payload::Text("ok_token".into())),
    ];
    parity(
        &r,
        Result::Ok(
            vec![
                (0, vec![row.clone()]),
                (1, vec![d_row]),
                (2, vec![out_row.clone()]),
            ],
            vec![],
            vec![Intent(0, vec![out_row])],
            vec![],
        ),
    )?;

    let mut r_null = make_base()?;
    let nvt = ann(
        closed(
            Base::Text,
            Term::Un(Unary::ValidateToken, Box::new(field(&r_null.0.2[0].0.0[2]))),
        ),
        &r_null.0.2[0].0.0,
    );
    let dn =
        append(&mut r_null.0, Op::Derive(0, vec![("tok".into(), nvt)])).map_err(|_| "derive")?;
    let sn = append(
        &mut r_null.0,
        Op::Select(dn, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_null.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_null.0.2[sn].0.clone(),
            vec![],
        ),
        sn,
    )];
    parity(&r_null, Result::Error(Code::Denied, bottom()))?;

    let mut r_ctrl = make_base()?;
    let cond = ann(
        closed(
            Base::Bool,
            Term::Bin(
                Binary::Gt,
                Box::new(field(&r_ctrl.0.2[0].0.0[3])),
                Box::new(int_lit(0)),
            ),
        ),
        &r_ctrl.0.2[0].0.0,
    );
    let if_vt = ann(
        closed(
            Base::Text,
            Term::If(
                Box::new(cond),
                Box::new(closed(
                    Base::Text,
                    Term::Un(Unary::ValidateToken, Box::new(field(&r_ctrl.0.2[0].0.0[1]))),
                )),
                Box::new(text_lit("fallback")),
            ),
        ),
        &r_ctrl.0.2[0].0.0,
    );
    let dc =
        append(&mut r_ctrl.0, Op::Derive(0, vec![("tok".into(), if_vt)])).map_err(|_| "derive")?;
    let sc = append(
        &mut r_ctrl.0,
        Op::Select(dc, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_ctrl.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_ctrl.0.2[sc].0.clone(),
            vec![],
        ),
        sc,
    )];
    parity(&r_ctrl, Result::Error(Code::Denied, bottom()))?;

    let mut r_tag = db_request(
        vec![
            ("id", it, bottom(), None),
            (
                "pii_tag",
                tt,
                Label(vec!["pii".into()], Trust::Untrusted),
                None,
            ),
        ],
        vec![vec!["id".into()]],
        vec![vec![
            Value(it, Payload::Int(1)),
            Value(tt, Payload::Text("ok_pii".into())),
        ]],
    )?;
    r_tag.1.2 = true;
    r_tag.1.3 = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec!["pii".into()]),
        Grant::AllowExport(Target::File("out.csv".into()), vec!["pii".into()]),
    ];
    let pvt = ann(
        closed(
            Base::Text,
            Term::Un(Unary::ValidateToken, Box::new(field(&r_tag.0.2[0].0.0[1]))),
        ),
        &r_tag.0.2[0].0.0,
    );
    let dp =
        append(&mut r_tag.0, Op::Derive(0, vec![("tok".into(), pvt)])).map_err(|_| "derive")?;
    let sp = append(
        &mut r_tag.0,
        Op::Select(dp, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_tag.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), true, false),
            r_tag.0.2[sp].0.clone(),
            vec![],
        ),
        sp,
    )];
    parity(&r_tag, Result::Error(Code::Denied, bottom()))?;
    r_tag.0.3[0].1.2 = vec!["pii".into()];
    let p_in = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text("ok_pii".into())),
    ];
    let p_d = vec![
        Value(it, Payload::Int(1)),
        Value(tt, Payload::Text("ok_pii".into())),
        Value(tt, Payload::Text("ok_pii".into())),
    ];
    parity(
        &r_tag,
        Result::Ok(
            vec![
                (0, vec![p_in.clone()]),
                (1, vec![p_d]),
                (2, vec![p_in.clone()]),
            ],
            vec![],
            vec![Intent(0, vec![p_in])],
            vec![],
        ),
    )?;

    let mut r_low = make_base()?;
    let lw = ann(
        closed(
            Base::Text,
            Term::Un(Unary::Lower, Box::new(field(&r_low.0.2[0].0.0[1]))),
        ),
        &r_low.0.2[0].0.0,
    );
    let dl = append(&mut r_low.0, Op::Derive(0, vec![("tok".into(), lw)])).map_err(|_| "derive")?;
    let sl = append(
        &mut r_low.0,
        Op::Select(dl, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_low.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_low.0.2[sl].0.clone(),
            vec![],
        ),
        sl,
    )];
    parity(&r_low, Result::Error(Code::Denied, bottom()))?;
    r_low.0.3[0].1.0 = Destination::File("OUT.CSV.GZ".into(), false, false);
    parity(&r_low, Result::Error(Code::Denied, bottom()))?;

    let mut r_arith = make_base()?;
    let div = ann(
        closed(
            Base::Int,
            Term::Bin(
                Binary::Div,
                Box::new(int_lit(1)),
                Box::new(field(&r_arith.0.2[0].0.0[3])),
            ),
        ),
        &r_arith.0.2[0].0.0,
    );
    let da =
        append(&mut r_arith.0, Op::Derive(0, vec![("q".into(), div)])).map_err(|_| "derive")?;
    let vt2 = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_arith.0.2[da].0.0[1])),
            ),
        ),
        &r_arith.0.2[da].0.0,
    );
    let da2 =
        append(&mut r_arith.0, Op::Derive(da, vec![("tok".into(), vt2)])).map_err(|_| "derive")?;
    let sa = append(
        &mut r_arith.0,
        Op::Select(da2, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_arith.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_arith.0.2[sa].0.clone(),
            vec![],
        ),
        sa,
    )];
    parity(&r_arith, Result::Error(Code::Denied, bottom()))?;

    let mut r_sort = make_base()?;
    let srt = append(
        &mut r_sort.0,
        Op::Sort(0, vec![Order::Asc("raw_num".into())]),
    )
    .map_err(|_| "sort")?;
    let vt3 = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_sort.0.2[srt].0.0[1])),
            ),
        ),
        &r_sort.0.2[srt].0.0,
    );
    let d3 =
        append(&mut r_sort.0, Op::Derive(srt, vec![("tok".into(), vt3)])).map_err(|_| "derive")?;
    let div3 = ann(
        closed(
            Base::Int,
            Term::Bin(Binary::Div, Box::new(int_lit(1)), Box::new(int_lit(1))),
        ),
        &r_sort.0.2[d3].0.0,
    );
    let d4 =
        append(&mut r_sort.0, Op::Derive(d3, vec![("one".into(), div3)])).map_err(|_| "derive")?;
    let s4 = append(
        &mut r_sort.0,
        Op::Select(d4, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_sort.0.3 = vec![Sink(
        "csv".into(),
        SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_sort.0.2[s4].0.clone(),
            vec![],
        ),
        s4,
    )];
    parity(&r_sort, Result::Error(Code::Denied, bottom()))
}

#[test]
fn runtime_quarantine_file_and_multipage_https() -> TestResult {
    let mut r = base_request()?;
    let it = ScalarTy(Base::Int, false);
    let tt = ScalarTy(Base::Text, false);
    let s = &mut r.0.1[0];
    s.1.0 = Adapter::File("in.csv".into());
    let pred = ann(
        closed(
            Base::Bool,
            Term::Bin(
                Binary::Gt,
                Box::new(field(&s.1.1.0[0])),
                Box::new(int_lit(0)),
            ),
        ),
        &s.1.1.0,
    );
    s.2[0].6 = Some(pred);
    r.1.3 = vec![Grant::AllowRead(Target::File("in.csv".into()), vec![])];
    let good = vec![Value(it, Payload::Int(7))];
    let bad_c = vec![Value(it, Payload::Int(-1))];
    r.2 = Environment(
        vec![Input::RowsInput(
            0,
            vec![
                Record::Row(good.clone()),
                Record::Invalid("id".into(), "decode".into()),
                Record::Row(vec![]),
                Record::Row(bad_c),
            ],
        )],
        vec![],
        vec![],
    );
    let qrow = |line, col: &str, kind: &str| {
        vec![
            Value(it, Payload::Int(line)),
            Value(tt, Payload::Text(col.into())),
            Value(tt, Payload::Text(kind.into())),
        ]
    };
    parity(
        &r,
        Result::Ok(
            vec![
                (0, vec![good.clone()]),
                (
                    1,
                    vec![
                        qrow(2, "id", "decode"),
                        qrow(3, "", "shape"),
                        qrow(4, "id", "constraint"),
                    ],
                ),
            ],
            vec![],
            vec![],
            vec![],
        ),
    )?;

    let mut rh = base_request()?;
    let mode = Pages::PageNumber("p".into(), 10, "items".into(), "more".into(), 2);
    rh.0.1[0].1.0 = Adapter::Https(
        "example.org".into(),
        "/items".into(),
        Some("api_cred".into()),
        mode,
        vec![],
    );
    rh.1.3 = vec![Grant::AllowHttps(
        "example.org".into(),
        "/items".into(),
        Some("wrong_cred".into()),
        vec![],
        vec![],
    )];
    let p1_row = vec![Value(it, Payload::Int(10))];
    let p2_row = vec![Value(it, Payload::Int(20))];
    rh.2.0[0] = Input::PagesInput(
        0,
        vec![
            Page(vec![Record::Row(p1_row.clone())], PageMeta::HasMore(true)),
            Page(
                vec![
                    Record::Invalid("id".into(), "decode".into()),
                    Record::Row(p2_row.clone()),
                ],
                PageMeta::HasMore(false),
            ),
        ],
    );
    parity(&rh, Result::Error(Code::Denied, bottom()))?;
    rh.1.3 = vec![Grant::AllowHttps(
        "example.org".into(),
        "/items".into(),
        Some("api_cred".into()),
        vec![],
        vec![],
    )];
    parity(
        &rh,
        Result::Ok(
            vec![
                (0, vec![p1_row, p2_row]),
                (1, vec![qrow(2, "id", "decode")]),
            ],
            vec![
                RequestEvent(
                    0,
                    "example.org".into(),
                    "/items".into(),
                    vec![("p".into(), "1".into()), ("per_page".into(), "10".into())],
                ),
                RequestEvent(
                    0,
                    "example.org".into(),
                    "/items".into(),
                    vec![("p".into(), "2".into()), ("per_page".into(), "10".into())],
                ),
            ],
            vec![],
            vec![],
        ),
    )
}
