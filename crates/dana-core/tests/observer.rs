#![forbid(unsafe_code)]

use dana_core::ir::*;
use dana_core::oracle::observer::{Transcript, observe, observe_released, render};

fn fixture() -> Parsed<Request> {
    let input = include_str!("../../../formal/DanaCore/witnesses.sexpr")
        .lines()
        .next()
        .ok_or(Code::Invalid)?;
    decode(format!("{input}\n").as_bytes())
}

#[test]
fn filter_before_sorting_or_hashing() -> Parsed<()> {
    let mut t = fixture()?.program.sources.remove(0).ty.1;
    let ty = ScalarTy::optional(Base::Text);
    t.fields[0].ty = ty;
    t.fields[0].label = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    t.order.tags = vec!["health".into()];
    let mut private = t.fields[0].clone();
    private.name = "private".into();
    private.label.tags = vec!["pii".into()];
    t.fields.push(private);
    let null = Value(ty, Payload::None);
    let text = Value(ty, Payload::Text("abc".into()));
    let rows = vec![
        vec![null.clone(), text.clone()],
        vec![text.clone(), null.clone()],
        vec![text, null],
    ];
    assert_eq!(t.membership.trust, Trust::Untrusted);
    assert_eq!(render(&t, &rows, &vec![], true), None);
    assert!(render(&t, &rows, &vec![], false).is_some());

    t.membership.trust = Trust::Trusted;
    let visible = render(&t, &rows, &vec![], true).ok_or(Code::Invalid)?;
    let handle = r#"("[UNTRUSTED_TEXT:sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad:len=3]" "[REDACTED:pii]")"#;
    assert_eq!(
        visible,
        vec![handle, handle, r#"(((text true) none) "[REDACTED:pii]")"#]
    );

    t.order = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    let sorted_untrusted_order = render(&t, &rows, &vec![], true).ok_or(Code::Invalid)?;
    assert_eq!(
        sorted_untrusted_order,
        vec![handle, handle, r#"(((text true) none) "[REDACTED:pii]")"#]
    );
    let ordered_human = render(&t, &rows, &vec![], false).ok_or(Code::Invalid)?;
    assert_eq!(ordered_human[0], r#"(((text true) none) "[REDACTED:pii]")"#);

    t.membership.tags = vec!["health".into()];
    assert_eq!(render(&t, &vec![], &vec![], true), None);
    assert_eq!(render(&t, &rows, &vec![], true), None);
    Ok(())
}

#[test]
fn observe_released_unlocks_cleared_sinks_and_keeps_errors_and_secret_withheld() -> Parsed<()> {
    let mut req = fixture()?;
    let int_ty = ScalarTy::required(Base::Int);
    let bottom = Label {
        tags: vec![],
        trust: Trust::Trusted,
    };
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let origin = vec![Origin {
        plan: 0,
        stream: 0,
        determinant: vec!["id".into()],
    }];
    let id_pii = Field {
        name: "id".into(),
        ty: int_ty,
        label: pii.clone(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: origin.clone(),
        },
        generation: Gen::Raw,
    };
    let note_pii = Field {
        name: "note".into(),
        ty: int_ty,
        label: pii.clone(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: origin,
        },
        generation: Gen::Raw,
    };
    let src_ty = TableTy {
        fields: vec![id_pii.clone(), note_pii.clone()],
        membership: bottom.clone(),
        order: bottom.clone(),
        grain: Grain {
            keys: vec![vec!["id".into()]],
            singleton: false,
        },
        outcome: pii.clone(),
    };
    let mut released_ty = src_ty.clone();
    released_ty.fields[0].label = bottom.clone();
    let mut fully_clear_ty = released_ty.clone();
    fully_clear_ty.fields[1].label = bottom.clone();

    req.program.sources[0].ty = SourceTy(
        Adapter::Db("store".into(), "t".into()),
        src_ty.clone(),
        None,
    );
    req.program.sources[0].columns = vec![
        Column {
            name: "id".into(),
            raw: "id".into(),
            ty: int_ty,
            label: pii.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        Column {
            name: "note".into(),
            raw: "note".into(),
            ty: int_ty,
            label: pii.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
    ];
    req.program.sources[0].keys = vec![vec!["id".into()]];
    req.program.plans = vec![
        Plan(src_ty.clone(), Op::Read(0, Arm::Ok)),
        Plan(
            released_ty.clone(),
            Op::Declassify(0, "id".into(), "ticket".into()),
        ),
        Plan(
            fully_clear_ty.clone(),
            Op::Declassify(1, "note".into(), "ticket2".into()),
        ),
    ];
    req.program.sinks = vec![
        Sink {
            name: "partial".into(),
            ty: SinkTy(Destination::Stdout, released_ty.clone(), vec![]),
            plan: 1,
        },
        Sink {
            name: "full".into(),
            ty: SinkTy(Destination::Stdout, fully_clear_ty.clone(), vec![]),
            plan: 2,
        },
    ];
    let rows = vec![vec![
        Value(int_ty, Payload::Int(7)),
        Value(int_ty, Payload::Int(99)),
    ]];
    let ok_res = Result::Ok(
        vec![(0, rows.clone()), (1, rows.clone()), (2, rows.clone())],
        vec![Intent(0, rows.clone()), Intent(1, rows.clone())],
        vec![],
    );

    let unapproved_ctx = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: true,
        grants: vec![Grant::AllowRead(
            Target::Db("store".into(), "t".into()),
            vec!["pii".into()],
        )],
        approvals: vec![],
        coarser: vec![],
    };
    assert_eq!(
        observe(&req.program, &ok_res, &vec![], true),
        Transcript::Withheld
    );
    assert_eq!(
        observe_released(&req.program, &unapproved_ctx, &ok_res, &vec![], true),
        Transcript::Withheld
    );

    let approved_ctx = Context {
        approvals: vec![
            (1, "ticket".into(), vec!["pii".into()]),
            (2, "ticket2".into(), vec!["pii".into()]),
        ],
        ..unapproved_ctx.clone()
    };
    assert_eq!(
        observe(&req.program, &ok_res, &vec![], true),
        Transcript::Withheld
    );
    assert_eq!(
        observe_released(&req.program, &approved_ctx, &ok_res, &vec![], true),
        Transcript::Success(
            vec![
                (0, vec![r#"(((int false) 7) "[REDACTED:pii]")"#.to_owned()]),
                (1, vec![r#"(((int false) 7) ((int false) 99))"#.to_owned()]),
            ],
            vec![],
        )
    );

    let err_res = Result::Error(Code::Arithmetic, bottom.clone());
    assert_eq!(
        observe_released(&req.program, &approved_ctx, &err_res, &vec![], true),
        Transcript::Withheld
    );

    req.program.sinks[0].ty.1.membership = pii.clone();
    assert_eq!(
        observe_released(&req.program, &approved_ctx, &ok_res, &vec![], true),
        Transcript::Success(
            vec![(1, vec![r#"(((int false) 7) ((int false) 99))"#.to_owned()])],
            vec![],
        )
    );

    let secret = Label {
        tags: vec!["secret".into()],
        trust: Trust::Trusted,
    };
    req.program.plans[0].0.outcome = secret;
    let secret_ctx = Context {
        approvals: vec![(1, "ticket".into(), vec!["secret".into()])],
        ..unapproved_ctx
    };
    assert_eq!(
        observe_released(&req.program, &secret_ctx, &ok_res, &vec![], true),
        Transcript::Withheld
    );
    Ok(())
}

#[test]
fn observe_released_scopes_clearance_per_sink_and_enforces_export_enabled() -> Parsed<()> {
    let mut req = fixture()?;
    let int_ty = ScalarTy::required(Base::Int);
    let bottom = Label {
        tags: vec![],
        trust: Trust::Trusted,
    };
    let pii = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let origin = |plan| {
        vec![Origin {
            plan,
            stream: 0,
            determinant: vec!["id".into()],
        }]
    };
    let mk_table = |plan, lab: &Label| TableTy {
        fields: vec![Field {
            name: "id".into(),
            ty: int_ty,
            label: lab.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: origin(plan),
            },
            generation: Gen::Raw,
        }],
        membership: bottom.clone(),
        order: bottom.clone(),
        grain: Grain {
            keys: vec![vec!["id".into()]],
            singleton: false,
        },
        outcome: lab.clone(),
    };
    let src_pii_ty = mk_table(0, &pii);
    let mut released_ty = src_pii_ty.clone();
    released_ty.fields[0].label = bottom.clone();
    let src_pub_ty = mk_table(2, &bottom);

    let col = |lab: &Label| Column {
        name: "id".into(),
        raw: "id".into(),
        ty: int_ty,
        label: lab.clone(),
        risk: Risk::Current,
        person: false,
        predicate: None,
    };
    req.program.sources = vec![
        Source {
            name: "a".into(),
            ty: SourceTy(
                Adapter::Db("store".into(), "a".into()),
                src_pii_ty.clone(),
                None,
            ),
            columns: vec![col(&pii)],
            keys: vec![vec!["id".into()]],
        },
        Source {
            name: "b".into(),
            ty: SourceTy(
                Adapter::Db("store".into(), "b".into()),
                src_pub_ty.clone(),
                None,
            ),
            columns: vec![col(&bottom)],
            keys: vec![vec!["id".into()]],
        },
    ];
    req.program.plans = vec![
        Plan(src_pii_ty.clone(), Op::Read(0, Arm::Ok)),
        Plan(
            released_ty.clone(),
            Op::Declassify(0, "id".into(), "ticket_a".into()),
        ),
        Plan(src_pub_ty.clone(), Op::Read(1, Arm::Ok)),
        Plan(
            released_ty.clone(),
            Op::Declassify(0, "id".into(), "dead_ticket".into()),
        ),
    ];
    req.program.sinks = vec![
        Sink {
            name: "sink_a".into(),
            ty: SinkTy(Destination::Stdout, released_ty, vec![]),
            plan: 1,
        },
        Sink {
            name: "sink_b".into(),
            ty: SinkTy(Destination::Stdout, src_pub_ty.clone(), vec![]),
            plan: 2,
        },
    ];

    let row_a = vec![vec![Value(int_ty, Payload::Int(11))]];
    let row_b = vec![vec![Value(int_ty, Payload::Int(22))]];
    let ok_res = Result::Ok(
        vec![
            (0, row_a.clone()),
            (1, row_a.clone()),
            (2, row_b.clone()),
            (3, row_a.clone()),
        ],
        vec![Intent(0, row_a), Intent(1, row_b.clone())],
        vec![],
    );

    let grants = vec![
        Grant::AllowRead(Target::Db("store".into(), "a".into()), vec!["pii".into()]),
        Grant::AllowRead(Target::Db("store".into(), "b".into()), vec![]),
    ];

    let no_export_ctx = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: false,
        grants: grants.clone(),
        approvals: vec![(1, "ticket_a".into(), vec!["pii".into()])],
        coarser: vec![],
    };
    assert_eq!(
        observe_released(&req.program, &no_export_ctx, &ok_res, &vec![], true),
        Transcript::Withheld
    );

    let pipe_a_only_ctx = Context {
        export_enabled: true,
        ..no_export_ctx.clone()
    };
    assert_eq!(
        observe_released(&req.program, &pipe_a_only_ctx, &ok_res, &vec![], true),
        Transcript::Success(vec![(0, vec!["(((int false) 11))".to_owned()])], vec![])
    );

    let dead_only_ctx = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: true,
        grants,
        approvals: vec![(3, "dead_ticket".into(), vec!["pii".into()])],
        coarser: vec![],
    };
    assert_eq!(
        observe_released(&req.program, &dead_only_ctx, &ok_res, &vec![], true),
        Transcript::Withheld
    );

    req.program.sources.remove(0);
    req.program.plans = vec![Plan(src_pub_ty.clone(), Op::Read(0, Arm::Ok))];
    req.program.sinks = vec![Sink {
        name: "pub_out".into(),
        ty: SinkTy(Destination::Stdout, src_pub_ty, vec![]),
        plan: 0,
    }];
    let pub_ok = Result::Ok(vec![(0, row_b.clone())], vec![Intent(0, row_b)], vec![]);
    let pub_no_export = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: false,
        grants: vec![Grant::AllowRead(
            Target::Db("store".into(), "b".into()),
            vec![],
        )],
        approvals: vec![],
        coarser: vec![],
    };
    assert_eq!(
        observe_released(&req.program, &pub_no_export, &pub_ok, &vec![], true),
        Transcript::Success(vec![(0, vec!["(((int false) 22))".to_owned()])], vec![])
    );
    Ok(())
}
