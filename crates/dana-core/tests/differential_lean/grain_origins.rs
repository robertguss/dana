#![forbid(unsafe_code)]
use super::release_and_authz::{ann, append_plan, db_source, fld};
use super::*;
use dana_core::ir::{check::bottom, *};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn p0_table_origins_block_double_counting_and_preserve_valid_pipelines_parity() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let bt = ScalarTy::required(Base::Bool);
    let (s0, t0) = db_source(
        "a",
        "a",
        0,
        vec![("id", it, bottom()), ("k", it, bottom())],
        vec![vec!["id".into()]],
    );
    let (s1, t1) = db_source(
        "b",
        "b",
        1,
        vec![("id", it, bottom()), ("k", it, bottom())],
        vec![vec!["id".into()]],
    );
    let (s2, t2) = db_source(
        "c",
        "c",
        2,
        vec![("id", it, bottom()), ("v", it, bottom())],
        vec![],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0, s1, s2];
    r.program.plans = vec![
        Plan(t0, Op::Read(0, Arm::Ok)),
        Plan(t1, Op::Read(1, Arm::Ok)),
        Plan(t2, Op::Read(2, Arm::Ok)),
    ];
    r.context.grants = vec![
        Grant::AllowRead(Target::Db("db".into(), "a".into()), vec![]),
        Grant::AllowRead(Target::Db("db".into(), "b".into()), vec![]),
        Grant::AllowRead(Target::Db("db".into(), "c".into()), vec![]),
    ];
    let lit = |ty, pay| Expr {
        ty,
        label: bottom(),
        failure: bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        term: Term::Lit(Value(ty, pay)),
    };
    let one = || lit(it, Payload::Int(1));
    let tru = || lit(bt, Payload::Bool(true));

    let s0_a = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(
            0,
            vec!["id".into()],
            vec![
                ("n".into(), Agg::Count),
                ("s1".into(), Agg::Sum(one())),
                ("ci".into(), Agg::CountIf(tru())),
            ],
        ),
    )?;
    let s0_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(
            0,
            vec!["id".into()],
            vec![
                ("n".into(), Agg::Count),
                ("s1".into(), Agg::Sum(one())),
                ("ci".into(), Agg::CountIf(tru())),
            ],
        ),
    )?;
    let u_cnt = append_plan(&mut r.program, Some(&r.context), Op::Union(s0_a, s0_b))?;
    for col in 1..=3 {
        assert_eq!(
            r.program.plans[u_cnt].0.fields[col].grain.risk,
            Risk::FannedOut
        );
        let f_bad = fld(&r.program.plans[u_cnt].0.fields[col]);
        assert_eq!(
            plan::infer_with(
                &r.program,
                r.program.plans.len(),
                &Op::Summarize(u_cnt, vec![], vec![("tot".into(), Agg::Sum(f_bad))]),
                Some(&r.context)
            ),
            Err(Code::Invalid)
        );
    }
    let mut forged_u = r.clone();
    forged_u.program.plans[u_cnt].0.fields[1].grain.risk = Risk::Current;
    parity(&forged_u, Result::Error(Code::Invalid, bottom()))?;

    let d_a = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Derive(0, vec![("one".into(), one())]),
    )?;
    let d_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Derive(0, vec![("one".into(), one())]),
    )?;
    let u_der = append_plan(&mut r.program, Some(&r.context), Op::Union(d_a, d_b))?;
    assert_eq!(
        r.program.plans[u_der].0.fields[2].grain.risk,
        Risk::FannedOut
    );

    let r_a = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Redact(0, vec!["k".into()]),
    )?;
    let r_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Redact(0, vec!["k".into()]),
    )?;
    let u_red = append_plan(&mut r.program, Some(&r.context), Op::Union(r_a, r_b))?;
    assert_eq!(
        r.program.plans[u_red].0.fields[1].grain.risk,
        Risk::FannedOut
    );

    let l_a = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Longer(0, vec!["k".into()], "m".into(), "val".into()),
    )?;
    let l_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Longer(0, vec!["k".into()], "m".into(), "val".into()),
    )?;
    let u_lng = append_plan(&mut r.program, Some(&r.context), Op::Union(l_a, l_b))?;
    assert_eq!(
        r.program.plans[u_lng].0.fields[1].grain.risk,
        Risk::FannedOut
    );

    let ren_b = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Rename(
            s0_b,
            vec![
                ("n2".into(), "n".into()),
                ("s2".into(), "s1".into()),
                ("c2".into(), "ci".into()),
            ],
        ),
    )?;
    let j_cnt = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Join(Kind::One, s0_a, ren_b, vec!["id".into()]),
    )?;
    let add_n = ann(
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
                Box::new(fld(&r.program.plans[j_cnt].0.fields[1])),
                Box::new(fld(&r.program.plans[j_cnt].0.fields[4])),
            ),
        },
        &r.program.plans[j_cnt].0.fields,
    );
    assert_eq!(add_n.grain.risk, Risk::NonAdditive);

    let ren_s1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Rename(1, vec![("k1".into(), "k".into())]),
    )?;
    let lj = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Join(Kind::LeftOne, 0, ren_s1, vec!["id".into()]),
    )?;
    let proj_s1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Select(lj, vec!["k1".into()]),
    )?;
    let c_proj = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(proj_s1, vec![], vec![("n".into(), Agg::Count)]),
    )?;
    let c_s0 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(0, vec![], vec![("n".into(), Agg::Count)]),
    )?;
    let u_proj = append_plan(&mut r.program, Some(&r.context), Op::Union(c_proj, c_s0))?;
    assert_eq!(
        r.program.plans[u_proj].0.fields[0].grain.risk,
        Risk::FannedOut
    );

    let c_s1 = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(1, vec![], vec![("n".into(), Agg::Count)]),
    )?;
    let u_disj = append_plan(&mut r.program, Some(&r.context), Op::Union(c_s0, c_s1))?;
    assert_eq!(
        r.program.plans[u_disj].0.fields[0].grain.risk,
        Risk::Current
    );
    let f_disj = fld(&r.program.plans[u_disj].0.fields[0]);
    let s_disj = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(u_disj, vec![], vec![("tot".into(), Agg::Sum(f_disj))]),
    )?;
    let f_single = fld(&r.program.plans[s0_a].0.fields[1]);
    let s_single = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(s0_a, vec![], vec![("tot".into(), Agg::Sum(f_single))]),
    )?;
    let jm = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Join(Kind::Many, 0, 2, vec!["id".into()]),
    )?;
    let jm_one = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Derive(jm, vec![("one".into(), one())]),
    )?;
    let f_jm = fld(&r.program.plans[jm_one].0.fields[3]);
    let s_jm = append_plan(
        &mut r.program,
        Some(&r.context),
        Op::Summarize(jm_one, vec![], vec![("tot".into(), Agg::Sum(f_jm))]),
    )?;

    let row2 = |a, b| Record::Row(vec![Value(it, Payload::Int(a)), Value(it, Payload::Int(b))]);
    r.live.inputs = vec![
        Input::RowsInput(0, vec![row2(1, 10), row2(2, 20)]),
        Input::RowsInput(1, vec![row2(1, 30)]),
        Input::RowsInput(2, vec![row2(1, 100), row2(1, 200)]),
    ];
    let res = dana_core::oracle::eval(r.clone());
    let Result::Ok(ref bags, _, _) = res else {
        return Err(format!("expected ok, got {res:?}").into());
    };
    assert_eq!(bags[s_disj].1[0][0].1, Payload::Int(3));
    assert_eq!(bags[s_single].1[0][0].1, Payload::Int(2));
    assert_eq!(bags[s_jm].1[0][0].1, Payload::Int(2));
    parity(&r, res)
}

#[test]
fn p0_duplicate_source_targets_rejected_in_lean_rust_and_frontend() -> TestResult {
    let it = ScalarTy::required(Base::Int);
    let (s0, t0) = db_source(
        "a",
        "shared",
        0,
        vec![("id", it, bottom())],
        vec![vec!["id".into()]],
    );
    let (s1, t1) = db_source(
        "b",
        "shared",
        1,
        vec![("id", it, bottom())],
        vec![vec!["id".into()]],
    );
    let mut r = base_request()?;
    r.program.sources = vec![s0, s1];
    r.program.plans = vec![
        Plan(t0, Op::Read(0, Arm::Ok)),
        Plan(t1, Op::Read(1, Arm::Ok)),
    ];
    r.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "shared".into()),
        vec![],
    )];
    r.live.inputs = vec![Input::RowsInput(0, vec![]), Input::RowsInput(1, vec![])];
    parity(&r, Result::Error(Code::Invalid, bottom()))?;

    let pol = dana_core::host::policy::parse_policy(b"allow read file \"same.csv\" []\n")
        .map_err(|e| e.to_string())?;
    let lock = dana_core::host::lock::parse_lock(
        b"file \"same.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let dup_src = br#"
schema R { id: Int }
source a = file("same.csv") as R
source b = file("same.csv") as R
pipeline ca = a.ok |> summarize(n: count())
pipeline cb = b.ok |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink o = stdout from u
"#;
    let Err(err) = dana_core::frontend::check_source(dup_src, &pol, Some(&lock)) else {
        return Err("duplicate logical source targets must be rejected".into());
    };
    assert_eq!(err.code, "E0203");
    Ok(())
}
