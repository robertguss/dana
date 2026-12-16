#![forbid(unsafe_code)]
use super::*;
use dana_core::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

pub(super) fn fld(f: &Field) -> Expr {
    Expr {
        ty: f.ty,
        label: f.label.clone(),
        failure: bottom(),
        grain: f.grain.clone(),
        term: Term::Field(f.name.clone()),
    }
}

pub(super) fn ann(mut e: Expr, fs: &[Field]) -> Expr {
    assert_eq!(expr::annotate(&mut e, fs), Ok(()));
    e
}

pub(super) fn append_plan(
    p: &mut Program,
    ctx: Option<&Context>,
    op: Op,
) -> std::result::Result<usize, Box<dyn std::error::Error>> {
    let i = p.plans.len();
    let t = plan::infer_with(p, i, &op, ctx).map_err(|e| format!("{e:?}"))?;
    p.plans.push(Plan(t, op));
    Ok(i)
}

pub(super) fn db_source(
    name: &str,
    table: &str,
    plan_idx: usize,
    cols: Vec<(&str, ScalarTy, Label)>,
    keys: Vec<Vec<String>>,
) -> (Source, TableTy) {
    let l = bottom();
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
    let origins = if grain.keys.is_empty() {
        vec![Origin {
            plan: plan_idx,
            stream: 0,
            determinant: vec![],
        }]
    } else {
        grain
            .keys
            .iter()
            .map(|k| Origin {
                plan: plan_idx,
                stream: 0,
                determinant: k.clone(),
            })
            .collect()
    };
    let fields: Vec<Field> = cols
        .iter()
        .map(|(n, ty, lab)| Field {
            name: (*n).into(),
            ty: *ty,
            label: lab.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: origins.clone(),
            },
            generation: Gen::Raw,
        })
        .collect();
    let columns: Vec<Column> = cols
        .into_iter()
        .map(|(n, ty, lab)| Column {
            name: n.into(),
            raw: n.into(),
            ty,
            label: lab,
            risk: Risk::Current,
            person: false,
            predicate: None,
        })
        .collect();
    let mut all = l.clone();
    for f in &fields {
        all = all.join(&f.label);
    }
    let mut order = l.clone();
    if let Some(first_key) = keys.first() {
        for k in first_key {
            if let Some(f) = fields.iter().find(|f| f.name == *k) {
                order = order.join(&f.label);
            }
        }
    }
    let ty = TableTy {
        fields,
        membership: l,
        order,
        grain,
        outcome: all,
    };
    let src = Source {
        name: name.into(),
        ty: SourceTy(Adapter::Db("db".into(), table.into()), ty.clone(), None),
        columns,
        keys,
    };
    (src, ty)
}

#[test]
fn c1_per_sink_ancestor_clearance_blocks_cross_pipeline_and_dead_plan_bleed_parity() -> TestResult {
    let int_ty = ScalarTy::required(Base::Int);
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let pub_l = bottom();

    let (src_a, _) = db_source(
        "a",
        "tbl_a",
        0,
        vec![("id", int_ty, pub_l.clone()), ("secret_num", int_ty, pii)],
        vec![vec!["id".into()]],
    );
    let (src_b, _) = db_source(
        "b",
        "tbl_b",
        2,
        vec![("id", int_ty, pub_l.clone())],
        vec![vec!["id".into()]],
    );

    let mut req = base_request()?;
    req.program.sources = vec![src_a, src_b];
    req.program.plans = vec![];
    req.program.sinks = vec![];
    req.program.tests = vec![];
    req.context.export_enabled = true;
    req.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "tbl_a".into()), vec!["pii".into()]),
        Grant::AllowRead(Target::Db("db".into(), "tbl_b".into()), vec![]),
        Grant::AllowWrite(Target::File("a.csv".into()), vec![]),
        Grant::AllowExport(Target::File("a.csv".into()), vec![]),
        Grant::AllowWrite(Target::File("b.csv".into()), vec![]),
        Grant::AllowExport(Target::File("b.csv".into()), vec![]),
    ];
    req.context.approvals = vec![(1, "release_a".into(), vec!["pii".into()])];

    let pa0 = append_plan(&mut req.program, Some(&req.context), Op::Read(0, Arm::Ok))?;
    let pa1 = append_plan(
        &mut req.program,
        Some(&req.context),
        Op::Declassify(pa0, "secret_num".into(), "release_a".into()),
    )?;
    let pb0 = append_plan(&mut req.program, Some(&req.context), Op::Read(1, Arm::Ok))?;

    let sink_a = Sink {
        name: "sink_a".into(),
        ty: SinkTy(
            Destination::File("a.csv".into(), false, false),
            req.program.plans[pa1].0.clone(),
            vec![],
        ),
        plan: pa1,
    };
    let sink_b = Sink {
        name: "sink_b".into(),
        ty: SinkTy(
            Destination::File("b.csv".into(), false, false),
            req.program.plans[pb0].0.clone(),
            vec![],
        ),
        plan: pb0,
    };

    let row_a = vec![
        Value(int_ty, Payload::Int(1)),
        Value(int_ty, Payload::Int(42)),
    ];
    let row_b = vec![Value(int_ty, Payload::Int(2))];
    req.live.inputs = vec![
        Input::RowsInput(0, vec![Record::Row(row_a.clone())]),
        Input::RowsInput(1, vec![Record::Row(row_b.clone())]),
    ];

    req.program.sinks = vec![sink_a.clone(), sink_b];
    parity(&req, Result::Error(Code::Denied, bottom()))?;

    let mut req_dead = base_request()?;
    let (src_b_dead, _) = db_source(
        "b",
        "tbl_b",
        0,
        vec![("id", int_ty, bottom())],
        vec![vec!["id".into()]],
    );
    let (src_a_dead, _) = db_source(
        "a",
        "tbl_a",
        1,
        vec![
            ("id", int_ty, bottom()),
            (
                "secret_num",
                int_ty,
                Label {
                    tags: vec!["pii".into()],
                    trust: Trust::Trusted,
                },
            ),
        ],
        vec![vec!["id".into()]],
    );
    req_dead.program.sources = vec![src_b_dead, src_a_dead];
    req_dead.program.plans = vec![];
    req_dead.context.export_enabled = true;
    req_dead.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "tbl_b".into()), vec![]),
        Grant::AllowRead(Target::Db("db".into(), "tbl_a".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("b.csv".into()), vec![]),
        Grant::AllowExport(Target::File("b.csv".into()), vec![]),
    ];
    req_dead.context.approvals = vec![(2, "release_dead".into(), vec!["pii".into()])];
    let db0 = append_plan(
        &mut req_dead.program,
        Some(&req_dead.context),
        Op::Read(0, Arm::Ok),
    )?;
    let da0 = append_plan(
        &mut req_dead.program,
        Some(&req_dead.context),
        Op::Read(1, Arm::Ok),
    )?;
    let da1 = append_plan(
        &mut req_dead.program,
        Some(&req_dead.context),
        Op::Declassify(da0, "secret_num".into(), "release_dead".into()),
    )?;
    req_dead.program.sinks = vec![Sink {
        name: "sink_b".into(),
        ty: SinkTy(
            Destination::File("b.csv".into(), false, false),
            req_dead.program.plans[db0].0.clone(),
            vec![],
        ),
        plan: db0,
    }];
    let lit_int = |n: i64| Expr {
        ty: int_ty,
        label: bottom(),
        failure: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term: Term::Lit(Value(int_ty, Payload::Int(n))),
    };
    req_dead.program.tests = vec![Test(
        "dead_plan".into(),
        vec![Fake::Rows(1, vec![vec![lit_int(1), lit_int(42)]])],
        vec![Assertion::Equal(da1, vec![vec![lit_int(1), lit_int(42)]])],
    )];
    req_dead.live.inputs = vec![
        Input::RowsInput(0, vec![Record::Row(row_b.clone())]),
        Input::RowsInput(1, vec![Record::Row(row_a.clone())]),
    ];
    req_dead.tests = vec![Environment {
        inputs: vec![Input::RowsInput(1, vec![Record::Row(row_a.clone())])],
        permutations: vec![],
        macs: vec![],
    }];
    parity(&req_dead, Result::Error(Code::Denied, bottom()))?;

    let mut req_a_only = base_request()?;
    let (src_a_only, _) = db_source(
        "a",
        "tbl_a",
        0,
        vec![
            ("id", int_ty, bottom()),
            (
                "secret_num",
                int_ty,
                Label {
                    tags: vec!["pii".into()],
                    trust: Trust::Trusted,
                },
            ),
        ],
        vec![vec!["id".into()]],
    );
    req_a_only.program.sources = vec![src_a_only];
    req_a_only.program.plans = vec![];
    req_a_only.program.tests = vec![];
    req_a_only.context.export_enabled = true;
    req_a_only.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "tbl_a".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("a.csv".into()), vec![]),
        Grant::AllowExport(Target::File("a.csv".into()), vec![]),
    ];
    req_a_only.context.approvals = vec![(1, "release_a".into(), vec!["pii".into()])];
    let p0 = append_plan(
        &mut req_a_only.program,
        Some(&req_a_only.context),
        Op::Read(0, Arm::Ok),
    )?;
    let p1 = append_plan(
        &mut req_a_only.program,
        Some(&req_a_only.context),
        Op::Declassify(p0, "secret_num".into(), "release_a".into()),
    )?;
    req_a_only.program.sinks = vec![Sink {
        name: "sink_a".into(),
        ty: SinkTy(
            Destination::File("a.csv".into(), false, false),
            req_a_only.program.plans[p1].0.clone(),
            vec![],
        ),
        plan: p1,
    }];
    req_a_only.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(row_a.clone())])];
    parity(
        &req_a_only,
        Result::Ok(
            vec![(0, vec![row_a.clone()]), (1, vec![row_a.clone()])],
            vec![Intent(0, vec![row_a])],
            vec![],
        ),
    )?;
    Ok(())
}

#[test]
fn h1_regulated_stdout_enforces_export_enabled_parity() -> TestResult {
    let int_ty = ScalarTy::required(Base::Int);
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };

    let (src_pii, _) = db_source(
        "s",
        "tbl",
        0,
        vec![("id", int_ty, bottom()), ("v", int_ty, pii)],
        vec![vec!["id".into()]],
    );
    let mut req = base_request()?;
    req.program.sources = vec![src_pii];
    req.program.plans = vec![];
    req.program.tests = vec![];
    req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "tbl".into()),
        vec!["pii".into()],
    )];
    req.context.approvals = vec![(1, "release_v".into(), vec!["pii".into()])];
    let p0 = append_plan(&mut req.program, Some(&req.context), Op::Read(0, Arm::Ok))?;
    let p1 = append_plan(
        &mut req.program,
        Some(&req.context),
        Op::Declassify(p0, "v".into(), "release_v".into()),
    )?;
    req.program.sinks = vec![Sink {
        name: "out".into(),
        ty: SinkTy(Destination::Stdout, req.program.plans[p1].0.clone(), vec![]),
        plan: p1,
    }];
    let row = vec![
        Value(int_ty, Payload::Int(1)),
        Value(int_ty, Payload::Int(9)),
    ];
    req.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(row.clone())])];

    req.context.export_enabled = false;
    parity(&req, Result::Error(Code::Denied, bottom()))?;

    req.context.export_enabled = true;
    parity(
        &req,
        Result::Ok(
            vec![(0, vec![row.clone()]), (1, vec![row.clone()])],
            vec![Intent(0, vec![row.clone()])],
            vec![],
        ),
    )?;

    let (src_pub, _) = db_source(
        "pub_s",
        "pub_tbl",
        0,
        vec![("id", int_ty, bottom())],
        vec![vec!["id".into()]],
    );
    let mut pub_req = base_request()?;
    pub_req.program.sources = vec![src_pub];
    pub_req.program.plans = vec![];
    pub_req.program.tests = vec![];
    pub_req.context.export_enabled = false;
    pub_req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "pub_tbl".into()),
        vec![],
    )];
    let q0 = append_plan(
        &mut pub_req.program,
        Some(&pub_req.context),
        Op::Read(0, Arm::Ok),
    )?;
    pub_req.program.sinks = vec![Sink {
        name: "pub_out".into(),
        ty: SinkTy(
            Destination::Stdout,
            pub_req.program.plans[q0].0.clone(),
            vec![],
        ),
        plan: q0,
    }];
    let prow = vec![Value(int_ty, Payload::Int(3))];
    pub_req.live.inputs = vec![Input::RowsInput(0, vec![Record::Row(prow.clone())])];
    parity(
        &pub_req,
        Result::Ok(
            vec![(0, vec![prow.clone()])],
            vec![Intent(0, vec![prow])],
            vec![],
        ),
    )?;
    Ok(())
}

#[test]
fn c2_allow_read_checked_before_undeclared_source_tag_parity() -> TestResult {
    let int_ty = ScalarTy::required(Base::Int);
    let hidden = Label {
        tags: vec!["secret_hr".into()],
        trust: Trust::Trusted,
    };
    let (src, _) = db_source(
        "hr",
        "hr_tbl",
        0,
        vec![("id", int_ty, bottom()), ("sal", int_ty, hidden)],
        vec![vec!["id".into()]],
    );
    let mut req = base_request()?;
    req.program.sources = vec![src];
    req.program.plans = vec![];
    req.program.sinks = vec![];
    req.program.tests = vec![];
    req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "hr_tbl".into()),
        vec!["pii".into()],
    )];
    let p0 = append_plan(&mut req.program, Some(&req.context), Op::Read(0, Arm::Ok))?;
    req.program.sinks = vec![Sink {
        name: "out".into(),
        ty: SinkTy(Destination::Stdout, req.program.plans[p0].0.clone(), vec![]),
        plan: p0,
    }];
    req.context.export_enabled = true;
    req.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(int_ty, Payload::Int(1)),
            Value(int_ty, Payload::Int(100)),
        ])],
    )];

    parity(&req, Result::Error(Code::Denied, bottom()))?;

    req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "hr_tbl".into()),
        vec!["pii".into(), "secret_hr".into()],
    )];
    parity(&req, Result::Error(Code::Invalid, bottom()))?;
    Ok(())
}

#[test]
fn h2_try_parse_requires_non_null_input_for_trust_discharge_parity() -> TestResult {
    let int_ty = ScalarTy::required(Base::Int);
    let text_req = ScalarTy::required(Base::Text);
    let text_opt = ScalarTy::optional(Base::Text);
    let untrusted = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    let (src, src_ty) = db_source(
        "raw",
        "raw_tbl",
        0,
        vec![
            ("id", int_ty, bottom()),
            ("req_s", text_req, untrusted.clone()),
            ("opt_s", text_opt, untrusted),
        ],
        vec![vec!["id".into()]],
    );
    let make_req = |col_idx: usize,
                    forge_trusted: bool|
     -> std::result::Result<Request, Box<dyn std::error::Error>> {
        let mut req = base_request()?;
        req.program.sources = vec![src.clone()];
        req.program.plans = vec![];
        req.program.tests = vec![];
        req.context.grants = vec![
            Grant::AllowRead(Target::Db("db".into(), "raw_tbl".into()), vec![]),
            Grant::AllowWrite(Target::File("out.csv".into()), vec![]),
        ];
        let p0 = append_plan(&mut req.program, Some(&req.context), Op::Read(0, Arm::Ok))?;
        let mut parse_e = ann(
            Expr {
                ty: ScalarTy::optional(Base::Int),
                label: bottom(),
                failure: bottom(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: vec![],
                },
                term: Term::Un(Unary::TryParseInt, Box::new(fld(&src_ty.fields[col_idx]))),
            },
            &src_ty.fields,
        );
        let p1 = if forge_trusted {
            let mut ty1 = plan::infer_with(
                &req.program,
                1,
                &Op::Derive(p0, vec![("n".into(), parse_e.clone())]),
                Some(&req.context),
            )
            .map_err(|e| format!("{e:?}"))?;
            parse_e.label.trust = Trust::Trusted;
            if let Some(f) = ty1.fields.last_mut() {
                f.label.trust = Trust::Trusted;
            }
            req.program
                .plans
                .push(Plan(ty1, Op::Derive(p0, vec![("n".into(), parse_e)])));
            1
        } else {
            append_plan(
                &mut req.program,
                Some(&req.context),
                Op::Derive(p0, vec![("n".into(), parse_e)]),
            )?
        };
        let n_field = req.program.plans[p1].0.fields[3].clone();
        let zero = Expr {
            ty: int_ty,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Lit(Value(int_ty, Payload::Int(0))),
        };
        let n_default = ann(
            Expr {
                ty: int_ty,
                label: bottom(),
                failure: bottom(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: vec![],
                },
                term: Term::Bin(Binary::Default, Box::new(fld(&n_field)), Box::new(zero)),
            },
            &req.program.plans[p1].0.fields,
        );
        let str_e = ann(
            Expr {
                ty: text_req,
                label: bottom(),
                failure: bottom(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: vec![],
                },
                term: Term::Interpolate("v=".into(), vec![(n_default, "".into())]),
            },
            &req.program.plans[p1].0.fields,
        );
        let p2 = append_plan(
            &mut req.program,
            Some(&req.context),
            Op::Derive(p1, vec![("cell".into(), str_e)]),
        )?;
        let p3 = append_plan(
            &mut req.program,
            Some(&req.context),
            Op::Select(p2, vec!["id".into(), "cell".into()]),
        )?;
        req.program.sinks = vec![Sink {
            name: "csv_out".into(),
            ty: SinkTy(
                Destination::File("out.csv".into(), false, false),
                req.program.plans[p3].0.clone(),
                vec![],
            ),
            plan: p3,
        }];
        req.live.inputs = vec![Input::RowsInput(
            0,
            vec![Record::Row(vec![
                Value(int_ty, Payload::Int(1)),
                Value(text_req, Payload::Text("42".into())),
                Value(text_opt, Payload::Text("42".into())),
            ])],
        )];
        Ok(req)
    };

    let req_ok = make_req(1, false)?;
    assert_eq!(
        req_ok.program.plans[1].0.fields[3].label.trust,
        Trust::Trusted
    );
    let out_row = vec![
        Value(int_ty, Payload::Int(1)),
        Value(text_req, Payload::Text("v=42".into())),
    ];
    let p0_row = vec![
        Value(int_ty, Payload::Int(1)),
        Value(text_req, Payload::Text("42".into())),
        Value(text_opt, Payload::Text("42".into())),
    ];
    let mut p1_row = p0_row.clone();
    p1_row.push(Value(ScalarTy::optional(Base::Int), Payload::Int(42)));
    let mut p2_row = p1_row.clone();
    p2_row.push(Value(text_req, Payload::Text("v=42".into())));
    parity(
        &req_ok,
        Result::Ok(
            vec![
                (0, vec![p0_row]),
                (1, vec![p1_row]),
                (2, vec![p2_row]),
                (3, vec![out_row.clone()]),
            ],
            vec![Intent(0, vec![out_row])],
            vec![],
        ),
    )?;

    let req_opt_denied = make_req(2, false)?;
    assert_eq!(
        req_opt_denied.program.plans[1].0.fields[3].label.trust,
        Trust::Untrusted
    );
    parity(&req_opt_denied, Result::Error(Code::Denied, bottom()))?;

    let req_opt_forged = make_req(2, true)?;
    parity(&req_opt_forged, Result::Error(Code::Invalid, bottom()))?;
    Ok(())
}
