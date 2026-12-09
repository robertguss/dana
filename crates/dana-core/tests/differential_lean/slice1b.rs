#![forbid(unsafe_code)]
use super::*;
use dana_core::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

fn lit(ty: ScalarTy, p: Payload) -> Expr {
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

fn fld(f: &Field) -> Expr {
    Expr {
        ty: f.ty,
        label: f.label.clone(),
        failure: bottom(),
        grain: f.grain.clone(),
        term: Term::Field(f.name.clone()),
    }
}

fn ann(mut e: Expr, fs: &[Field]) -> Expr {
    assert_eq!(expr::annotate(&mut e, fs), Ok(()));
    e
}

fn append_plan(p: &mut Program, ctx: Option<&Context>, op: Op) -> Parsed<usize> {
    let i = p.plans.len();
    let t = plan::infer_with(p, i, &op, ctx)?;
    p.plans.push(Plan(t, op));
    Ok(i)
}

fn db_source(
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
    let ty = TableTy {
        fields,
        membership: l,
        order,
        grain,
        outcome,
    };
    let src = Source {
        name: name.into(),
        ty: SourceTy(Adapter::Db("store".into(), table.into()), ty.clone(), None),
        columns,
        keys,
    };
    (src, ty)
}

#[test]
fn d07_intra_row_arithmetic_conditionals_count_if_and_resum_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let dt = ScalarTy::required(Base::Decimal);
    let bt = ScalarTy::required(Base::Bool);
    let (src, t0) = db_source(
        "lineitem",
        "lineitem",
        0,
        vec![
            ("id", it, bottom()),
            ("gross", dt, bottom()),
            ("tax", dt, bottom()),
            ("qty", it, bottom()),
            ("price", dt, bottom()),
            ("active", bt, bottom()),
            ("a", bt, bottom()),
            ("b", bt, bottom()),
        ],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![src];
    r.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    r.context.grants = vec![Grant::AllowRead(
        Target::Db("store".into(), "lineitem".into()),
        vec![],
    )];

    let f_gross = fld(&t0.fields[1]);
    let f_tax = fld(&t0.fields[2]);
    let f_qty = fld(&t0.fields[3]);
    let f_price = fld(&t0.fields[4]);
    let f_active = fld(&t0.fields[5]);
    let f_a = fld(&t0.fields[6]);
    let f_b = fld(&t0.fields[7]);

    let net_expr = ann(
        Expr {
            ty: dt,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(Binary::Sub, Box::new(f_gross.clone()), Box::new(f_tax)),
        },
        &t0.fields,
    );
    let rev_expr = ann(
        Expr {
            ty: dt,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(
                Binary::Mul,
                Box::new(Expr {
                    ty: dt,
                    label: bottom(),
                    failure: bottom(),
                    grain: ColGrain {
                        risk: Risk::Current,
                        origins: vec![],
                    },
                    term: Term::Un(Unary::ToDecimal, Box::new(f_qty.clone())),
                }),
                Box::new(f_price),
            ),
        },
        &t0.fields,
    );
    let cond_expr = ann(
        Expr {
            ty: dt,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::If(
                Box::new(f_active),
                Box::new(f_gross.clone()),
                Box::new(lit(dt, Payload::Decimal(0))),
            ),
        },
        &t0.fields,
    );
    let both_expr = ann(
        Expr {
            ty: bt,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(Binary::And, Box::new(f_a), Box::new(f_b)),
        },
        &t0.fields,
    );
    let div_const = ann(
        Expr {
            ty: it,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(
                Binary::Div,
                Box::new(f_qty.clone()),
                Box::new(lit(it, Payload::Int(2))),
            ),
        },
        &t0.fields,
    );

    let s1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(
            0,
            vec!["id".into()],
            vec![
                ("net".into(), Agg::Sum(net_expr)),
                ("rev".into(), Agg::Sum(rev_expr)),
                ("act_gross".into(), Agg::Sum(cond_expr)),
                ("both_n".into(), Agg::CountIf(both_expr)),
                ("half_qty".into(), Agg::Sum(div_const)),
            ],
        ),
    )
    .map_err(|e| format!("s1 failed: {e:?}"))?;
    assert_eq!(r.program.plans[s1].0.fields[4].grain.risk, Risk::Current);
    let f_both = fld(&r.program.plans[s1].0.fields[4]);
    let s2 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(s1, vec![], vec![("tot_both".into(), Agg::Sum(f_both))]),
    )
    .map_err(|e| format!("s2 resum count_if failed: {e:?}"))?;

    let scale: i128 = 1_000_000_000_000_000_000;
    r.live.inputs = vec![Input::RowsInput(
        0,
        vec![
            Record::Row(vec![
                Value(it, Payload::Int(1)),
                Value(dt, Payload::Decimal(100 * scale)),
                Value(dt, Payload::Decimal(15 * scale)),
                Value(it, Payload::Int(4)),
                Value(dt, Payload::Decimal(25 * scale)),
                Value(bt, Payload::Bool(true)),
                Value(bt, Payload::Bool(true)),
                Value(bt, Payload::Bool(true)),
            ]),
            Record::Row(vec![
                Value(it, Payload::Int(2)),
                Value(dt, Payload::Decimal(50 * scale)),
                Value(dt, Payload::Decimal(5 * scale)),
                Value(it, Payload::Int(2)),
                Value(dt, Payload::Decimal(10 * scale)),
                Value(bt, Payload::Bool(false)),
                Value(bt, Payload::Bool(true)),
                Value(bt, Payload::Bool(false)),
            ]),
        ],
    )];
    let res = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, _, _) = res else {
        return Err(format!("expected ok, got {res:?}").into());
    };
    assert_eq!(bags[s2].1[0][0].1, Payload::Int(1));
    parity(&r, res)?;

    let div_var = ann(
        Expr {
            ty: dt,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(Binary::Div, Box::new(f_gross), Box::new(fld(&t0.fields[2]))),
        },
        &t0.fields,
    );
    assert_eq!(div_var.grain.risk, Risk::NonAdditive);
    let mut bad_div = r.clone();
    let mut forged = div_var.clone();
    forged.grain.risk = Risk::Current;
    let bad_op = Op::Summarize(0, vec![], vec![("q".into(), Agg::Sum(forged))]);
    assert_eq!(
        plan::infer_with(
            &bad_div.program,
            bad_div.program.plans.len(),
            &bad_op,
            Some(&bad_div.context)
        ),
        Err(Code::Invalid)
    );
    let dummy_ty = bad_div.program.plans[s2].0.clone();
    bad_div.program.plans.push(Plan(dummy_ty, bad_op));
    parity(&bad_div, Result::Error(Code::Invalid, bottom()))?;
    Ok(())
}

#[test]
fn d07_union_disjoint_current_same_source_dedupe_and_swapped_rejections_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let (s0, t0) = db_source(
        "a",
        "a",
        0,
        vec![
            ("id", it, bottom()),
            ("x", it, bottom()),
            ("y", it, bottom()),
        ],
        vec![vec!["id".into()]],
    );
    let (s1, t1) = db_source(
        "b",
        "b",
        1,
        vec![
            ("id", it, bottom()),
            ("x", it, bottom()),
            ("y", it, bottom()),
        ],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0, s1];
    r.program.plans = vec![
        Plan(t0.clone(), Op::Read(0, Arm::Ok)),
        Plan(t1.clone(), Op::Read(1, Arm::Ok)),
    ];
    r.context.grants = vec![
        Grant::AllowRead(Target::Db("store".into(), "a".into()), vec![]),
        Grant::AllowRead(Target::Db("store".into(), "b".into()), vec![]),
    ];

    let u_disj = append_plan(&mut r.program, Some(&r.context), Op::Union(0, 1))
        .map_err(|e| format!("disjoint union failed: {e:?}"))?;
    assert_eq!(
        r.program.plans[u_disj].0.fields[1].grain.risk,
        Risk::Current
    );
    let fx_disj = fld(&r.program.plans[u_disj].0.fields[1]);
    let s_disj = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(u_disj, vec![], vec![("tot".into(), Agg::Sum(fx_disj))]),
    )
    .map_err(|e| format!("sum over disjoint union failed: {e:?}"))?;

    let u_same = append_plan(&mut r.program, Some(&r.context), Op::Union(0, 0))
        .map_err(|e| format!("same union failed: {e:?}"))?;
    assert_eq!(
        r.program.plans[u_same].0.fields[1].grain.risk,
        Risk::FannedOut
    );
    let ded_same = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Dedupe(u_same, vec!["id".into()]),
    )
    .map_err(|e| format!("dedupe same union failed: {e:?}"))?;
    assert_eq!(
        r.program.plans[ded_same].0.fields[1].grain.risk,
        Risk::Current
    );
    let fx_rec = fld(&r.program.plans[ded_same].0.fields[1]);
    let s_rec = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(ded_same, vec![], vec![("tot".into(), Agg::Sum(fx_rec))]),
    )
    .map_err(|e| format!("sum over recovered union failed: {e:?}"))?;

    r.live.inputs = vec![
        Input::RowsInput(
            0,
            vec![Record::Row(vec![
                Value(it, Payload::Int(1)),
                Value(it, Payload::Int(10)),
                Value(it, Payload::Int(20)),
            ])],
        ),
        Input::RowsInput(
            1,
            vec![Record::Row(vec![
                Value(it, Payload::Int(2)),
                Value(it, Payload::Int(30)),
                Value(it, Payload::Int(40)),
            ])],
        ),
    ];
    let res = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, _, _) = res else {
        return Err(format!("expected ok, got {res:?}").into());
    };
    assert_eq!(bags[s_disj].1[0][0].1, Payload::Int(40));
    assert_eq!(bags[s_rec].1[0][0].1, Payload::Int(10));
    parity(&r, res)?;

    let swapped_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Rename(0, vec![("x".into(), "y".into()), ("y".into(), "x".into())]),
    )
    .map_err(|e| format!("rename swap failed: {e:?}"))?;
    let swapped_sel = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Select(swapped_b, vec!["id".into(), "x".into(), "y".into()]),
    )
    .map_err(|e| format!("select swap failed: {e:?}"))?;
    let u_swap = append_plan(&mut r.program, Some(&r.context), Op::Union(0, swapped_sel))
        .map_err(|e| format!("union swap failed: {e:?}"))?;
    let ded_swap = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Dedupe(u_swap, vec!["id".into()]),
    )
    .map_err(|e| format!("dedupe swap failed: {e:?}"))?;
    let swap_fields = &r.program.plans[ded_swap].0.fields;
    let sum_xy = ann(
        Expr {
            ty: it,
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            term: Term::Bin(
                Binary::Add,
                Box::new(fld(&swap_fields[1])),
                Box::new(fld(&swap_fields[2])),
            ),
        },
        swap_fields,
    );
    assert_eq!(sum_xy.grain.risk, Risk::NonAdditive);
    let mut forged_xy = sum_xy;
    forged_xy.grain.risk = Risk::Current;
    let bad_xy_op = Op::Summarize(ded_swap, vec![], vec![("bad".into(), Agg::Sum(forged_xy))]);
    assert_eq!(
        plan::infer_with(
            &r.program,
            r.program.plans.len(),
            &bad_xy_op,
            Some(&r.context)
        ),
        Err(Code::Invalid)
    );
    let mut r_bad_xy = r.clone();
    let dummy_ty = r_bad_xy.program.plans[s_rec].0.clone();
    r_bad_xy.program.plans.push(Plan(dummy_ty, bad_xy_op));
    parity(&r_bad_xy, Result::Error(Code::Invalid, bottom()))?;

    let (sc, tc) = db_source(
        "comp",
        "comp",
        0,
        vec![
            ("a", it, bottom()),
            ("b", it, bottom()),
            ("v", it, bottom()),
        ],
        vec![vec!["a".into(), "b".into()]],
    );
    let mut rc = base_request()?;
    rc.program.sources = vec![sc];
    rc.program.plans = vec![Plan(tc, Op::Read(0, Arm::Ok))];
    rc.context.grants = vec![Grant::AllowRead(
        Target::Db("store".into(), "comp".into()),
        vec![],
    )];
    let r_left = append_plan(
        &mut rc.program,
        Some(&rc.context),
        Op::Rename(
            0,
            vec![("k1".into(), "a".into()), ("k2".into(), "b".into())],
        ),
    )
    .map_err(|e| format!("{e:?}"))?;
    let r_right = append_plan(
        &mut rc.program,
        Some(&rc.context),
        Op::Rename(
            0,
            vec![("k1".into(), "b".into()), ("k2".into(), "a".into())],
        ),
    )
    .map_err(|e| format!("{e:?}"))?;
    let r_right_sel = append_plan(
        &mut rc.program,
        Some(&rc.context),
        Op::Select(r_right, vec!["k1".into(), "k2".into(), "v".into()]),
    )
    .map_err(|e| format!("{e:?}"))?;
    let u_comp = append_plan(
        &mut rc.program,
        Some(&rc.context),
        Op::Union(r_left, r_right_sel),
    )
    .map_err(|e| format!("{e:?}"))?;
    let ded_comp = append_plan(
        &mut rc.program,
        Some(&rc.context),
        Op::Dedupe(u_comp, vec!["k1".into(), "k2".into()]),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        rc.program.plans[ded_comp].0.fields[2].grain.risk,
        Risk::FannedOut
    );
    let bad_comp_op = Op::Summarize(
        ded_comp,
        vec![],
        vec![(
            "tot".into(),
            Agg::Sum(fld(&rc.program.plans[ded_comp].0.fields[2])),
        )],
    );
    assert_eq!(
        plan::infer_with(
            &rc.program,
            rc.program.plans.len(),
            &bad_comp_op,
            Some(&rc.context)
        ),
        Err(Code::Invalid)
    );
    rc.live.inputs = vec![Input::RowsInput(0, vec![])];
    let ok_comp = dana_core::oracle::eval(rc.clone());
    assert!(matches!(ok_comp, Result::Ok(..)));
    parity(&rc, ok_comp)?;
    Ok(())
}

#[test]
fn d08_post_release_public_file_and_secret_denial_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let (src, t0) = db_source(
        "people",
        "people",
        0,
        vec![("id", it, bottom()), ("val", it, pii.clone())],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![src];
    r.program.plans = vec![Plan(t0, Op::Read(0, Arm::Ok))];
    r.context = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: true,
        grants: vec![
            Grant::AllowRead(
                Target::Db("store".into(), "people".into()),
                vec!["pii".into()],
            ),
            Grant::AllowWrite(Target::File("public.csv".into()), vec![]),
            Grant::AllowExport(Target::File("public.csv".into()), vec![]),
        ],
        approvals: vec![(1, "public_release".into(), vec!["pii".into()])],
        coarser: vec![],
    };
    let d1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Declassify(0, "val".into(), "public_release".into()),
    )
    .map_err(|e| format!("declassify failed: {e:?}"))?;
    let cleared_ty = r.program.plans[d1].0.clone();
    assert!(cleared_ty.all().tags.is_empty());
    r.program.sinks = vec![
        Sink {
            name: "pub_file".into(),
            ty: SinkTy(
                Destination::File("public.csv".into(), false, false),
                cleared_ty.clone(),
                vec![],
            ),
            plan: d1,
        },
        Sink {
            name: "preview".into(),
            ty: SinkTy(Destination::Stdout, cleared_ty, vec![]),
            plan: d1,
        },
    ];
    r.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(it, Payload::Int(1)),
            Value(it, Payload::Int(42)),
        ])],
    )];
    let ok_res = dana_core::oracle::eval(r.clone());
    assert!(matches!(ok_res, Result::Ok(_, ref intents, _) if intents.len() == 2));
    parity(&r, ok_res)?;

    let mut no_export_flag = r.clone();
    no_export_flag.context.export_enabled = false;
    parity(&no_export_flag, Result::Error(Code::Denied, bottom()))?;

    let mut no_export_grant = r.clone();
    no_export_grant
        .context
        .grants
        .retain(|g| !matches!(g, Grant::AllowExport(..)));
    parity(&no_export_grant, Result::Error(Code::Denied, bottom()))?;

    let mut unapproved_public = r.clone();
    unapproved_public.context.approvals.clear();
    unapproved_public.program.plans.pop();
    let raw_ty = unapproved_public.program.plans[0].0.clone();
    unapproved_public.program.sinks = vec![Sink {
        name: "pub_file".into(),
        ty: SinkTy(
            Destination::File("public.csv".into(), false, false),
            raw_ty,
            vec!["pii".into()],
        ),
        plan: 0,
    }];
    unapproved_public.context.grants = vec![
        Grant::AllowRead(
            Target::Db("store".into(), "people".into()),
            vec!["pii".into()],
        ),
        Grant::AllowWrite(Target::File("public.csv".into()), vec!["pii".into()]),
        Grant::AllowExport(Target::File("public.csv".into()), vec!["pii".into()]),
    ];
    parity(&unapproved_public, Result::Error(Code::Denied, bottom()))?;

    let secret = Label {
        tags: vec!["secret".into()],
        trust: Trust::Trusted,
    };
    let (s_sec, t_sec) = db_source(
        "vault",
        "vault",
        0,
        vec![("id", it, bottom()), ("tok", it, secret)],
        vec![vec!["id".into()]],
    );
    let mut r_sec = base_request()?;
    r_sec.program.sources = vec![s_sec];
    let mut cleared_sec = t_sec.clone();
    cleared_sec.fields[1].label = bottom();
    r_sec.program.plans = vec![
        Plan(t_sec, Op::Read(0, Arm::Ok)),
        Plan(cleared_sec, Op::Declassify(0, "tok".into(), "bad".into())),
    ];
    r_sec.context = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: true,
        grants: vec![Grant::AllowRead(
            Target::Db("store".into(), "vault".into()),
            vec!["secret".into()],
        )],
        approvals: vec![(1, "bad".into(), vec!["secret".into()])],
        coarser: vec![],
    };
    parity(&r_sec, Result::Error(Code::Denied, bottom()))?;
    Ok(())
}
