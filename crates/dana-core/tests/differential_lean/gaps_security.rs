#![forbid(unsafe_code)]
use super::*;
use dana_core::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

pub(super) fn lit(ty: ScalarTy, p: Payload) -> Expr {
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

pub(super) fn int_lit(n: i64) -> Expr {
    lit(ScalarTy::required(Base::Int), Payload::Int(n))
}

pub(super) fn text_lit(s: &str) -> Expr {
    lit(ScalarTy::required(Base::Text), Payload::Text(s.into()))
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
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
    let origins = if grain.keys.is_empty() {
        vec![Origin {
            plan: 0,
            stream: 0,
            determinant: vec![],
        }]
    } else {
        grain
            .keys
            .iter()
            .map(|k| Origin {
                plan: 0,
                stream: 0,
                determinant: k.clone(),
            })
            .collect()
    };
    let fields = cols
        .iter()
        .map(|(n, ty, lab, _)| Field {
            name: (*n).into(),
            ty: *ty,
            label: lab.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: origins.clone(),
            },
            generation: Gen::Raw,
        })
        .collect::<Vec<_>>();
    let columns = cols
        .into_iter()
        .map(|(n, ty, lab, pred)| {
            let p = pred.map(|e| ann(e, &fields));
            Column {
                name: n.into(),
                raw: n.into(),
                ty,
                label: lab,
                risk: Risk::Current,
                person: false,
                predicate: p,
            }
        })
        .collect::<Vec<_>>();
    let order = keys
        .first()
        .map(|k| {
            k.iter()
                .filter_map(|n| fields.iter().find(|f| &f.name == n))
                .fold(l.clone(), |acc, f| acc.join(&f.label))
        })
        .unwrap_or_else(|| fields.iter().fold(l.clone(), |acc, f| acc.join(&f.label)));
    let outcome = fields
        .iter()
        .fold(l.join(&order), |acc, f| acc.join(&f.label));
    let t = TableTy {
        fields,
        membership: l.clone(),
        order,
        grain,
        outcome,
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
    r.live = Environment {
        inputs: vec![Input::RowsInput(
            0,
            rows.into_iter().map(Record::Row).collect(),
        )],
        permutations: vec![],
        macs: vec![],
    };
    Ok(r)
}

#[test]
fn export_gate_and_post_release_export() -> TestResult {
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let ty = ScalarTy::required(Base::Int);
    let row = vec![Value(ty, Payload::Int(42))];
    let mut r = db_request(
        vec![("id", ty, pii.clone(), None)],
        vec![vec!["id".into()]],
        vec![row.clone()],
    )?;
    r.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec!["pii".into()]),
    ];
    r.program.sinks = vec![Sink {
        name: "out".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), true, true),
            r.program.plans[0].0.clone(),
            vec!["pii".into()],
        ),
        plan: 0,
    }];
    r.context.export_enabled = false;
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.context.export_enabled = true;
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.context.grants.push(Grant::AllowExport(
        Target::File("out.csv".into()),
        vec!["health".into()],
    ));
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.context.grants.pop();
    r.context.grants.push(Grant::AllowExport(
        Target::File("out.csv".into()),
        vec!["pii".into()],
    ));
    r.program.sinks[0].ty.0 = Destination::File("out.csv".into(), false, true);
    parity(&r, Result::Error(Code::Denied, bottom()))?;
    r.program.sinks[0].ty.0 = Destination::File("out.csv".into(), true, true);
    parity(
        &r,
        Result::Ok(
            vec![(0, vec![row.clone()])],
            vec![Intent(0, vec![row.clone()])],
            vec![],
        ),
    )?;
    let k = append(
        &mut r.program,
        Op::Declassify(0, "id".into(), "approved".into()),
    )
    .map_err(|_| "declassify")?;
    r.program.plans[k].0.fields[0].label.tags.clear();
    r.program.plans[k].0.order.tags.clear();
    r.program.plans[k].0.outcome.tags.clear();
    r.program.sources[0].ty.1.order.tags.clear();
    r.program.sources[0].ty.1.outcome.tags.clear();
    r.program.sources[0].keys.clear();
    r.program.sources[0].ty.1.grain = Grain {
        keys: vec![],
        singleton: false,
    };
    r.program.sources[0].ty.1.fields[0].grain.origins.clear();
    r.program.plans[0].0 = r.program.sources[0].ty.1.clone();
    r.program.plans.truncate(1);
    let mut r2 = db_request(
        vec![
            ("id", ty, bottom(), None),
            ("secret_num", ty, pii.clone(), None),
        ],
        vec![vec!["id".into()]],
        vec![vec![Value(ty, Payload::Int(1)), Value(ty, Payload::Int(9))]],
    )?;
    r2.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("rel.csv".into()), vec!["pii".into()]),
    ];
    let dec = append(
        &mut r2.program,
        Op::Declassify(0, "secret_num".into(), "ticket".into()),
    )
    .map_err(|_| "declassify")?;
    r2.program.plans[dec].0.fields[1].label.tags.clear();
    r2.context.approvals = vec![(dec, "ticket".into(), vec!["pii".into()])];
    r2.program.sinks = vec![Sink {
        name: "rel".into(),
        ty: SinkTy(
            Destination::File("rel.csv".into(), true, true),
            r2.program.plans[dec].0.clone(),
            vec!["pii".into()],
        ),
        plan: dec,
    }];
    r2.context.export_enabled = false;
    parity(&r2, Result::Error(Code::Denied, bottom()))?;
    r2.context.export_enabled = true;
    parity(&r2, Result::Error(Code::Denied, bottom()))?;
    r2.context.grants.push(Grant::AllowExport(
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
            vec![Intent(0, vec![expected_row])],
            vec![],
        ),
    )
}

#[test]
fn validate_token_discharge_and_unsanitized_csv_control() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let tt = ScalarTy::required(Base::Text);
    let ntt = ScalarTy::optional(Base::Text);
    let unt = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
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
        r.context
            .grants
            .push(Grant::AllowWrite(Target::File("out.csv".into()), vec![]));
        Ok::<Request, Box<dyn std::error::Error>>(r)
    };
    let mut r = make_base()?;
    let vt = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r.program.plans[0].0.fields[1])),
            ),
        ),
        &r.program.plans[0].0.fields,
    );
    let d =
        append(&mut r.program, Op::Derive(0, vec![("tok".into(), vt)])).map_err(|_| "derive")?;
    let sel = append(
        &mut r.program,
        Op::Select(d, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r.program.plans[sel].0.clone(),
            vec![],
        ),
        plan: sel,
    }];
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
            vec![Intent(0, vec![out_row])],
            vec![],
        ),
    )?;

    let mut r_null = make_base()?;
    let nvt = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_null.program.plans[0].0.fields[2])),
            ),
        ),
        &r_null.program.plans[0].0.fields,
    );
    let dn = append(
        &mut r_null.program,
        Op::Derive(0, vec![("tok".into(), nvt)]),
    )
    .map_err(|_| "derive")?;
    let sn = append(
        &mut r_null.program,
        Op::Select(dn, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_null.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_null.program.plans[sn].0.clone(),
            vec![],
        ),
        plan: sn,
    }];
    parity(&r_null, Result::Error(Code::Denied, bottom()))?;

    let mut r_ctrl = make_base()?;
    let cond = ann(
        closed(
            Base::Bool,
            Term::Bin(
                Binary::Gt,
                Box::new(field(&r_ctrl.program.plans[0].0.fields[3])),
                Box::new(int_lit(0)),
            ),
        ),
        &r_ctrl.program.plans[0].0.fields,
    );
    let if_vt = ann(
        closed(
            Base::Text,
            Term::If(
                Box::new(cond),
                Box::new(closed(
                    Base::Text,
                    Term::Un(
                        Unary::ValidateToken,
                        Box::new(field(&r_ctrl.program.plans[0].0.fields[1])),
                    ),
                )),
                Box::new(text_lit("fallback")),
            ),
        ),
        &r_ctrl.program.plans[0].0.fields,
    );
    let dc = append(
        &mut r_ctrl.program,
        Op::Derive(0, vec![("tok".into(), if_vt)]),
    )
    .map_err(|_| "derive")?;
    let sc = append(
        &mut r_ctrl.program,
        Op::Select(dc, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_ctrl.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_ctrl.program.plans[sc].0.clone(),
            vec![],
        ),
        plan: sc,
    }];
    parity(&r_ctrl, Result::Error(Code::Denied, bottom()))?;

    let mut r_tag = db_request(
        vec![
            ("id", it, bottom(), None),
            (
                "pii_tag",
                tt,
                Label {
                    tags: vec!["pii".into()],
                    trust: Trust::Untrusted,
                },
                None,
            ),
        ],
        vec![vec!["id".into()]],
        vec![vec![
            Value(it, Payload::Int(1)),
            Value(tt, Payload::Text("ok_pii".into())),
        ]],
    )?;
    r_tag.context.export_enabled = true;
    r_tag.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "items".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec!["pii".into()]),
        Grant::AllowExport(Target::File("out.csv".into()), vec!["pii".into()]),
    ];
    let pvt = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_tag.program.plans[0].0.fields[1])),
            ),
        ),
        &r_tag.program.plans[0].0.fields,
    );
    let dp = append(&mut r_tag.program, Op::Derive(0, vec![("tok".into(), pvt)]))
        .map_err(|_| "derive")?;
    let sp = append(
        &mut r_tag.program,
        Op::Select(dp, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_tag.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), true, false),
            r_tag.program.plans[sp].0.clone(),
            vec![],
        ),
        plan: sp,
    }];
    parity(&r_tag, Result::Error(Code::Denied, bottom()))?;
    r_tag.program.sinks[0].ty.2 = vec!["pii".into()];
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
            vec![Intent(0, vec![p_in])],
            vec![],
        ),
    )?;

    let mut r_low = make_base()?;
    let lw = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::Lower,
                Box::new(field(&r_low.program.plans[0].0.fields[1])),
            ),
        ),
        &r_low.program.plans[0].0.fields,
    );
    let dl = append(&mut r_low.program, Op::Derive(0, vec![("tok".into(), lw)]))
        .map_err(|_| "derive")?;
    let sl = append(
        &mut r_low.program,
        Op::Select(dl, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_low.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_low.program.plans[sl].0.clone(),
            vec![],
        ),
        plan: sl,
    }];
    parity(&r_low, Result::Error(Code::Denied, bottom()))?;
    r_low.program.sinks[0].ty.0 = Destination::File("OUT.CSV.GZ".into(), false, false);
    parity(&r_low, Result::Error(Code::Denied, bottom()))?;

    let mut r_arith = make_base()?;
    let div = ann(
        closed(
            Base::Int,
            Term::Bin(
                Binary::Div,
                Box::new(int_lit(1)),
                Box::new(field(&r_arith.program.plans[0].0.fields[3])),
            ),
        ),
        &r_arith.program.plans[0].0.fields,
    );
    let da = append(&mut r_arith.program, Op::Derive(0, vec![("q".into(), div)]))
        .map_err(|_| "derive")?;
    let vt2 = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_arith.program.plans[da].0.fields[1])),
            ),
        ),
        &r_arith.program.plans[da].0.fields,
    );
    let da2 = append(
        &mut r_arith.program,
        Op::Derive(da, vec![("tok".into(), vt2)]),
    )
    .map_err(|_| "derive")?;
    let sa = append(
        &mut r_arith.program,
        Op::Select(da2, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_arith.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_arith.program.plans[sa].0.clone(),
            vec![],
        ),
        plan: sa,
    }];
    parity(&r_arith, Result::Error(Code::Denied, bottom()))?;

    let mut r_sort = make_base()?;
    let srt = append(
        &mut r_sort.program,
        Op::Sort(0, vec![Order::Asc("raw_num".into())]),
    )
    .map_err(|_| "sort")?;
    let vt3 = ann(
        closed(
            Base::Text,
            Term::Un(
                Unary::ValidateToken,
                Box::new(field(&r_sort.program.plans[srt].0.fields[1])),
            ),
        ),
        &r_sort.program.plans[srt].0.fields,
    );
    let d3 = append(
        &mut r_sort.program,
        Op::Derive(srt, vec![("tok".into(), vt3)]),
    )
    .map_err(|_| "derive")?;
    let div3 = ann(
        closed(
            Base::Int,
            Term::Bin(Binary::Div, Box::new(int_lit(1)), Box::new(int_lit(1))),
        ),
        &r_sort.program.plans[d3].0.fields,
    );
    let d4 = append(
        &mut r_sort.program,
        Op::Derive(d3, vec![("one".into(), div3)]),
    )
    .map_err(|_| "derive")?;
    let s4 = append(
        &mut r_sort.program,
        Op::Select(d4, vec!["id".into(), "tok".into()]),
    )
    .map_err(|_| "select")?;
    r_sort.program.sinks = vec![Sink {
        name: "csv".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), false, false),
            r_sort.program.plans[s4].0.clone(),
            vec![],
        ),
        plan: s4,
    }];
    parity(&r_sort, Result::Error(Code::Denied, bottom()))
}

#[test]
fn runtime_quarantine_file() -> TestResult {
    let mut r = base_request()?;
    let it = ScalarTy::required(Base::Int);
    let tt = ScalarTy::required(Base::Text);
    let s = &mut r.program.sources[0];
    s.ty.0 = Adapter::File("in.csv".into(), ExtraColumns::Reject);
    let pred = ann(
        closed(
            Base::Bool,
            Term::Bin(
                Binary::Gt,
                Box::new(field(&s.ty.1.fields[0])),
                Box::new(int_lit(0)),
            ),
        ),
        &s.ty.1.fields,
    );
    s.columns[0].predicate = Some(pred);
    r.context.grants = vec![Grant::AllowRead(Target::File("in.csv".into()), vec![])];
    let good = vec![Value(it, Payload::Int(7))];
    let bad_c = vec![Value(it, Payload::Int(-1))];
    r.live = Environment {
        inputs: vec![Input::RowsInput(
            0,
            vec![
                Record::Row(good.clone()),
                Record::Invalid("id".into(), "decode".into()),
                Record::Row(vec![]),
                Record::Row(bad_c),
            ],
        )],
        permutations: vec![],
        macs: vec![],
    };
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
        ),
    )
}

#[test]
fn release_error_code_parity_under_conflicting_violations() -> TestResult {
    let mut r_groups = base_request()?;
    let read_ty = r_groups.program.plans[0].0.clone();
    let sum_idx = r_groups.program.plans.len();
    let sum_op = Op::Summarize(0, vec![], vec![("n".into(), Agg::Count)]);
    let sum_ty = plan::infer(&r_groups.program, sum_idx, &sum_op).map_err(|c| format!("{c:?}"))?;
    r_groups.program.plans.push(Plan(sum_ty.clone(), sum_op));
    let grp_idx = r_groups.program.plans.len();
    r_groups.program.plans.push(Plan(
        sum_ty,
        Op::Groups(sum_idx, 3, "id".into(), Mode::Drop),
    ));
    r_groups
        .context
        .approvals
        .push((grp_idx, "wrong".into(), vec!["pii".into()]));
    parity(&r_groups, Result::Error(Code::Denied, bottom()))?;

    let mut r_declass = base_request()?;
    r_declass.context.forbid_manual = true;
    let bad_parent = r_declass.program.plans.len() + 5;
    r_declass.program.plans.push(Plan(
        read_ty.clone(),
        Op::Declassify(bad_parent, "id".into(), "manual".into()),
    ));
    parity(&r_declass, Result::Error(Code::Invalid, bottom()))?;

    let mut r_pseudo = base_request()?;
    r_pseudo.program.plans.push(Plan(
        read_ty,
        Op::Pseudonymize(0, "id".into(), "missing_key".into(), 0),
    ));
    parity(&r_pseudo, Result::Error(Code::Invalid, bottom()))
}
