#![forbid(unsafe_code)]

use crate::assert_three_way;
use dana::frontend::check_source;
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::ir::*;
use dana::oracle::scalar::SCALE;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::result::Result;

pub(crate) fn base_request() -> Request {
    let l = check::bottom();
    let ty = ScalarTy(Base::Int, false);
    let col = Column(
        "x".into(),
        "x".into(),
        ty,
        l.clone(),
        Risk::Current,
        false,
        None,
    );
    let f = Field(
        "x".into(),
        ty,
        l.clone(),
        ColGrain(Risk::Current, vec![Origin(0, vec![])]),
        Gen::Raw,
    );
    let ok_t = TableTy(
        vec![f],
        l.clone(),
        l.clone(),
        Grain(vec![], false),
        l.clone(),
    );
    let bad_cols = ["line", "column", "error_kind"];
    let bad_bases = [Base::Int, Base::Text, Base::Text];
    let bad_fields: Vec<Field> = bad_cols
        .iter()
        .zip(bad_bases)
        .map(|(n, b)| {
            Field(
                (*n).into(),
                ScalarTy(b, false),
                l.clone(),
                ColGrain(Risk::Current, vec![Origin(1, vec!["line".into()])]),
                Gen::Raw,
            )
        })
        .collect();
    let bad_t = TableTy(
        bad_fields,
        l.clone(),
        l.clone(),
        Grain(vec![vec!["line".into()]], false),
        l.clone(),
    );
    let src = Source(
        "s".into(),
        SourceTy(Adapter::File("in.csv".into()), ok_t.clone(), Some(bad_t)),
        vec![col],
        vec![],
    );
    let p = Program(
        vec!["pii".into(), "secret".into()],
        vec![src],
        vec![Plan(ok_t, Op::Read(0, Arm::Ok))],
        vec![],
        vec![],
    );
    let ctx = Context(
        2,
        false,
        true,
        vec![Grant::AllowRead(Target::File("in.csv".into()), vec![])],
        vec![],
        vec![],
    );
    let env = Environment(
        vec![Input::RowsInput(
            0,
            vec![
                Record::Row(vec![Value(ty, Payload::Int(10))]),
                Record::Row(vec![Value(ty, Payload::Int(20))]),
            ],
        )],
        vec![],
        vec![],
    );
    Request(p, ctx, env, vec![])
}

pub(crate) fn field_ty(t: &TableTy, idx: usize) -> ScalarTy {
    t.0[idx].1
}

pub(crate) fn test_examples_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(&fs::read("examples/dana.policy")?).map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read("examples/schema.lock")?).map_err(|e| e.to_string())?;

    let exp_unit = check_source(&fs::read("examples/expenses.dana")?, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;
    let exp_src_t = &exp_unit.program.1[0].1.1;
    let exp_env = Environment(
        vec![Input::RowsInput(
            0,
            vec![
                Record::Row(vec![
                    Value(field_ty(exp_src_t, 0), Payload::Text("Food".into())),
                    Value(field_ty(exp_src_t, 1), Payload::Decimal(SCALE / 10)),
                ]),
                Record::Row(vec![
                    Value(field_ty(exp_src_t, 0), Payload::Text("Food".into())),
                    Value(field_ty(exp_src_t, 1), Payload::Decimal(SCALE / 5)),
                ]),
                Record::Row(vec![
                    Value(field_ty(exp_src_t, 0), Payload::Text("Food".into())),
                    Value(field_ty(exp_src_t, 1), Payload::Decimal(-SCALE)),
                ]),
                Record::Row(vec![
                    Value(field_ty(exp_src_t, 0), Payload::Text("=EVIL".into())),
                    Value(field_ty(exp_src_t, 1), Payload::Decimal(2 * SCALE)),
                ]),
                Record::Invalid("amount".into(), "decode".into()),
            ],
        )],
        vec![],
        vec![],
    );
    assert_three_way(
        lean_bin,
        &Request(
            exp_unit.program,
            exp_unit.context,
            exp_env,
            exp_unit.test_envs,
        ),
    )?;

    let enr_unit = check_source(
        &fs::read("examples/enrollment_report.dana")?,
        &pol,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let st_t = &enr_unit.program.1[0].1.1;
    let en_t = &enr_unit.program.1[1].1.1;
    let mut s_rows = Vec::new();
    let mut e_rows = Vec::new();
    for id in 1..=6i64 {
        let prog = if id <= 5 { "Math" } else { "Art" };
        s_rows.push(Record::Row(vec![
            Value(field_ty(st_t, 0), Payload::Int(id)),
            Value(field_ty(st_t, 1), Payload::Text(format!("u{id}@x.org"))),
            Value(field_ty(st_t, 2), Payload::Text(prog.into())),
        ]));
        e_rows.push(Record::Row(vec![
            Value(field_ty(en_t, 0), Payload::Int(100 + id)),
            Value(field_ty(en_t, 1), Payload::Int(id)),
            Value(field_ty(en_t, 2), Payload::Int(3)),
        ]));
    }
    let enr_env = Environment(
        vec![Input::RowsInput(0, s_rows), Input::RowsInput(1, e_rows)],
        vec![],
        vec![],
    );
    assert_three_way(
        lean_bin,
        &Request(
            enr_unit.program,
            enr_unit.context,
            enr_env,
            enr_unit.test_envs,
        ),
    )?;

    let reg_unit = check_source(
        &fs::read("examples/registrar_sync.dana")?,
        &pol,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let rs_t = &reg_unit.program.1[0].1.1;
    let reg_env = Environment(
        vec![
            Input::PagesInput(
                0,
                vec![
                    Page(
                        vec![Record::Row(vec![
                            Value(field_ty(rs_t, 0), Payload::Int(1)),
                            Value(field_ty(rs_t, 1), Payload::Text("a@x.org".into())),
                            Value(field_ty(rs_t, 2), Payload::Text("CS".into())),
                        ])],
                        PageMeta::HasMore(true),
                    ),
                    Page(
                        vec![Record::Row(vec![
                            Value(field_ty(rs_t, 0), Payload::Int(2)),
                            Value(field_ty(rs_t, 1), Payload::Text("B@X.ORG".into())),
                            Value(field_ty(rs_t, 2), Payload::Text(" Math ".into())),
                        ])],
                        PageMeta::HasMore(false),
                    ),
                ],
            ),
            Input::RowsInput(
                1,
                vec![Record::Row(vec![
                    Value(field_ty(rs_t, 0), Payload::Int(1)),
                    Value(field_ty(rs_t, 1), Payload::Text("a@x.org".into())),
                    Value(field_ty(rs_t, 2), Payload::Text("CS".into())),
                ])],
            ),
        ],
        vec![],
        vec![],
    );
    assert_three_way(
        lean_bin,
        &Request(
            reg_unit.program,
            reg_unit.context,
            reg_env,
            reg_unit.test_envs,
        ),
    )?;
    Ok(())
}

pub(crate) fn test_all_error_codes_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let mut r_invalid = base_request();
    r_invalid.2.0.clear();
    assert_three_way(lean_bin, &r_invalid)?;

    let mut r_denied = base_request();
    r_denied.1.3.clear();
    assert_three_way(lean_bin, &r_denied)?;

    let mut r_shape = base_request();
    r_shape.0.1[0].1.2 = None;
    r_shape.0.1[0].1.0 = Adapter::Db("db".into(), "t".into());
    r_shape.1.3 = vec![Grant::AllowRead(
        Target::Db("db".into(), "t".into()),
        vec![],
    )];
    r_shape.2.0 = vec![Input::RowsInput(
        0,
        vec![Record::Invalid(String::new(), "shape".into())],
    )];
    assert_three_way(lean_bin, &r_shape)?;

    let mut r_decode = r_shape.clone();
    r_decode.2.0 = vec![Input::RowsInput(
        0,
        vec![Record::Invalid("x".into(), "decode".into())],
    )];
    assert_three_way(lean_bin, &r_decode)?;

    let mut r_constraint = r_shape.clone();
    r_constraint.2.0 = vec![Input::RowsInput(
        0,
        vec![Record::Invalid("x".into(), "constraint".into())],
    )];
    assert_three_way(lean_bin, &r_constraint)?;

    let mut r_dup = base_request();
    r_dup.0.1[0].3 = vec![vec!["x".into()]];
    r_dup.0.1[0].1.1.3 = Grain(vec![vec!["x".into()]], false);
    r_dup.0.1[0].1.1.0[0].3.1 = vec![Origin(0, vec!["x".into()])];
    r_dup.0.2[0].0 = r_dup.0.1[0].1.1.clone();
    let ty = ScalarTy(Base::Int, false);
    r_dup.2.0 = vec![Input::RowsInput(
        0,
        vec![
            Record::Row(vec![Value(ty, Payload::Int(7))]),
            Record::Row(vec![Value(ty, Payload::Int(7))]),
        ],
    )];
    assert_three_way(lean_bin, &r_dup)?;

    let mut r_arith = base_request();
    let l = check::bottom();
    let cg = ColGrain(Risk::Current, vec![Origin(0, vec![])]);
    let div_zero = Expr(
        ty,
        l.clone(),
        l.clone(),
        cg.clone(),
        Term::Bin(
            Binary::Div,
            Box::new(Expr(
                ty,
                l.clone(),
                l.clone(),
                cg.clone(),
                Term::Field("x".into()),
            )),
            Box::new(Expr(
                ty,
                l.clone(),
                l.clone(),
                cg.clone(),
                Term::Lit(Value(ty, Payload::Int(0))),
            )),
        ),
    );
    let mut deriv_t = r_arith.0.2[0].0.clone();
    deriv_t
        .0
        .push(Field("q".into(), ty, l.clone(), cg, Gen::Raw));
    r_arith.0.2.push(Plan(
        deriv_t.clone(),
        Op::Derive(0, vec![("q".into(), div_zero)]),
    ));
    r_arith.0.2.push(Plan(deriv_t, Op::Limit(1, 1)));
    assert_three_way(lean_bin, &r_arith)?;

    test_remaining_error_codes_and_dec_min_three_way(lean_bin)
}

fn test_remaining_error_codes_and_dec_min_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(
        b"
allow read file \"in.csv\" []
",
    )
    .map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"
file \"in.csv\" {
  row []
  order []
  tok: text []
  amt: numeric []
}
",
    )
    .map_err(|e| e.to_string())?;

    let val_code = br#"
schema R { tok: Text amt: Decimal }
source s = file("in.csv") as R
pipeline p = s.ok |> derive(clean: validate_token(.tok))
sink o = stdout from p
"#;
    let mut u_val = check_source(val_code, &pol, Some(&lock)).map_err(|d| d.render(None))?;
    u_val.context.2 = true;
    let val_env = {
        let t_val = &u_val.program.1[0].1.1;
        Environment(
            vec![Input::RowsInput(
                0,
                vec![Record::Row(vec![
                    Value(field_ty(t_val, 0), Payload::Text("bad-token!".into())),
                    Value(field_ty(t_val, 1), Payload::Decimal(SCALE)),
                ])],
            )],
            vec![],
            vec![],
        )
    };
    assert_three_way(
        lean_bin,
        &Request(u_val.program, u_val.context, val_env, u_val.test_envs),
    )?;

    let dec_min_code = br#"
schema R { tok: Text amt: Decimal }
source s = file("in.csv") as R
pipeline p = s.ok |> summarize(tot: sum(.amt))
sink o = stdout from p
"#;
    let mut u_dec = check_source(dec_min_code, &pol, Some(&lock)).map_err(|d| d.render(None))?;
    u_dec.context.2 = true;
    let half_min = -(1i128 << 126);
    let dec_env = {
        let t_dec = &u_dec.program.1[0].1.1;
        Environment(
            vec![Input::RowsInput(
                0,
                vec![
                    Record::Row(vec![
                        Value(field_ty(t_dec, 0), Payload::Text("a".into())),
                        Value(field_ty(t_dec, 1), Payload::Decimal(half_min)),
                    ]),
                    Record::Row(vec![
                        Value(field_ty(t_dec, 0), Payload::Text("b".into())),
                        Value(field_ty(t_dec, 1), Payload::Decimal(half_min)),
                    ]),
                ],
            )],
            vec![],
            vec![],
        )
    };
    assert_three_way(
        lean_bin,
        &Request(u_dec.program, u_dec.context, dec_env, u_dec.test_envs),
    )?;

    let ex_pol = parse_policy(&fs::read("examples/dana.policy")?).map_err(|e| e.to_string())?;
    let ex_lock = parse_lock(&fs::read("examples/schema.lock")?).map_err(|e| e.to_string())?;
    let reg_unit = check_source(
        &fs::read("examples/registrar_sync.dana")?,
        &ex_pol,
        Some(&ex_lock),
    )
    .map_err(|d| d.render(None))?;
    assert_three_way(
        lean_bin,
        &Request(
            reg_unit.program,
            reg_unit.context,
            Environment(
                vec![
                    Input::PagesInput(0, vec![Page(vec![], PageMeta::MalformedMeta)]),
                    Input::RowsInput(1, vec![]),
                ],
                vec![],
                vec![],
            ),
            reg_unit.test_envs,
        ),
    )?;

    let assert_code = br#"
schema R { tok: Text amt: Decimal }
source s = file("in.csv") as R
pipeline p = s.ok
sink o = stdout from p
test "failing_assertion" {
  fake_file(s, table {
    | tok | amt |
    | --- | --- |
    | "x" | 1.0 |
  })
  assert table(p) == table {
    | tok | amt |
    | --- | --- |
    | "y" | 2.0 |
  }
}
"#;
    let mut u_ass = check_source(assert_code, &pol, Some(&lock)).map_err(|d| d.render(None))?;
    u_ass.context.1 = true;
    u_ass.context.2 = true;
    assert_three_way(
        lean_bin,
        &Request(
            u_ass.program,
            u_ass.context,
            Environment(vec![Input::RowsInput(0, vec![])], vec![], vec![]),
            u_ass.test_envs,
        ),
    )?;
    Ok(())
}

pub(crate) fn test_all_ops_coverage_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(
        b"
allow read file \"a.csv\" []
allow read file \"b.csv\" []
allow write file \"out.csv\" []
allow write file \"joined.csv\" []
allow secret \"k\"
allow export file \"out.csv\" []
allow export file \"joined.csv\" []
",
    )
    .map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"
file \"a.csv\" {
  row []
  order []
  id: bigint? []
  grp: text [trusted]
  val: numeric []
  cat: text [trusted]
  day: date []
  key(.cat, .grp)
}
file \"b.csv\" {
  row []
  order []
  id: bigint? []
  note: text? [trusted]
}
",
    )
    .map_err(|e| e.to_string())?;
    let src = br#"
schema ItemA {
  id: Int?
  grp: Text
  val: Decimal
  cat: Text
  day: Date
  key(.cat, .grp)
}
schema ItemB {
  id: Int?
  note: Text?
}
source sa = file("a.csv") as ItemA
source sb = file("b.csv") as ItemB

pipeline p_ops = sa.ok
  |> derive(flag: .val > 1.0, neg_v: -.val.round_to(2), mday: coarsen(.day), tok: validate_token("ok_1"))
  |> where(.flag and ((.id ?? 0) >= 0))
  |> drop(.flag)
  |> rename(bucket_tag: .cat)
  |> select(.id, .grp, .val, .bucket_tag, .neg_v, .mday, .tok)
  |> dedupe_by(.grp, .bucket_tag)
  |> dedupe_by(.id)
  |> distinct
  |> sort(desc(.id), asc(.grp))

pipeline joined = p_ops |> left_join_many(sb.ok, on: .id)
pipeline summed = p_ops
  |> group_by(.grp)
  |> summarize(
      cnt: count(),
      cd: count_distinct(.id),
      cif: count_if(.val > 1.5),
      s: sum(.val),
      mn: min(.val),
      mx: max(.val),
      avg: mean(.val),
      med: median(.val),
      p90: percentile(.val, 0.90),
      vr: variance(.val),
      sd: stddev(.val)
  )
  |> window(order_by: [desc(.cnt)], rn: row_number(), rnk: rank(), prev: lag(.s), nxt: lead(.s), rsum: running_sum(.s), rmean: rolling_mean(.s, 2))
  |> redact(.grp)
  |> pseudonymize(.rn, key: secret("k"), version: 1)

sink out_s = file("out.csv") from summed
sink out_j = file("joined.csv") from joined
"#;
    let mut unit = check_source(src, &pol, Some(&lock))
        .map_err(|d| d.render(std::str::from_utf8(src).ok()))?;
    unit.context.2 = true;
    let ta = &unit.program.1[0].1.1;
    let tb = &unit.program.1[1].1.1;
    let rows_a = vec![
        Record::Row(vec![
            Value(field_ty(ta, 0), Payload::None),
            Value(field_ty(ta, 1), Payload::Text("g1".into())),
            Value(field_ty(ta, 2), Payload::Decimal(2 * SCALE)),
            Value(field_ty(ta, 3), Payload::Text("t1".into())),
            Value(field_ty(ta, 4), Payload::Date(20_000)),
        ]),
        Record::Row(vec![
            Value(field_ty(ta, 0), Payload::Int(2)),
            Value(field_ty(ta, 1), Payload::Text("g1".into())),
            Value(field_ty(ta, 2), Payload::Decimal(3 * SCALE)),
            Value(field_ty(ta, 3), Payload::Text("t2".into())),
            Value(field_ty(ta, 4), Payload::Date(20_010)),
        ]),
        Record::Row(vec![
            Value(field_ty(ta, 0), Payload::Int(1)),
            Value(field_ty(ta, 1), Payload::Text("g2".into())),
            Value(field_ty(ta, 2), Payload::Decimal(4 * SCALE)),
            Value(field_ty(ta, 3), Payload::Text("t3".into())),
            Value(field_ty(ta, 4), Payload::Date(20_020)),
        ]),
        Record::Row(vec![
            Value(field_ty(ta, 0), Payload::Int(3)),
            Value(field_ty(ta, 1), Payload::Text("g2".into())),
            Value(field_ty(ta, 2), Payload::Decimal(5 * SCALE)),
            Value(field_ty(ta, 3), Payload::Text("t4".into())),
            Value(field_ty(ta, 4), Payload::Date(20_030)),
        ]),
    ];
    let rows_b = vec![
        Record::Row(vec![
            Value(field_ty(tb, 0), Payload::None),
            Value(field_ty(tb, 1), Payload::Text("must_not_match_null".into())),
        ]),
        Record::Row(vec![
            Value(field_ty(tb, 0), Payload::Int(2)),
            Value(field_ty(tb, 1), Payload::Text("two_a".into())),
        ]),
        Record::Row(vec![
            Value(field_ty(tb, 0), Payload::Int(2)),
            Value(field_ty(tb, 1), Payload::Text("two_b".into())),
        ]),
    ];

    let rn_ty = ScalarTy(Base::Int, false);
    let macs = (1..=10i64)
        .map(|k| {
            let v = Value(rn_ty, Payload::Int(k));
            let msg = format!("(pseudonym 1 \"rn\" {})\n", v.render());
            let d = sha256::hmac_sha256(b"secret", msg.as_bytes());
            MacEntry("k".into(), 1, "rn".into(), v, d)
        })
        .collect();

    let env = Environment(
        vec![Input::RowsInput(0, rows_a), Input::RowsInput(1, rows_b)],
        vec![],
        macs,
    );
    assert_three_way(
        lean_bin,
        &Request(unit.program, unit.context, env, unit.test_envs),
    )?;
    test_reshape_suppress_shuffle_union_three_way(lean_bin)
}

fn test_reshape_suppress_shuffle_union_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(
        b"
allow read file \"x.csv\" [pii]
allow read file \"y.csv\" [pii]
allow release \"e7f1764f06096cc641ee258f5e3600d630e2ed3bbb533b454a2872641362b3e2\" \"approved_audit\" [pii]
",
    )
    .map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"
file \"x.csv\" {
  row []
  order []
  pid: bigint [person_id]
  grp: text [trusted]
  k: text [trusted]
  v: bigint [pii]
  v2: bigint []
}
file \"y.csv\" {
  row []
  order []
  pid: bigint [person_id]
  grp: text [trusted]
  k: text [trusted]
  v: bigint [pii]
  v2: bigint []
}
",
    )
    .map_err(|e| e.to_string())?;
    let code = br#"
schema Rec {
  pid: Int
  grp: Text
  k: Text
  v: Int [pii]
  v2: Int
}
source sx = file("x.csv") as Rec
source sy = file("y.csv") as Rec

pipeline clean_sx = sx.ok |> declassify(.v, reason: "approved_audit")

pipeline melted = clean_sx
  |> pivot_longer([.v, .v2], names: metric, values: val)
  |> pivot_wider(names: .metric, values: .val, columns: [v, v2])

pipeline masked = clean_sx
  |> group_by(.grp)
  |> summarize(n: count(), tot: sum(.v))
  |> suppress_small_cells(min: 5, distinct_by: .pid, columns: [.tot])

pipeline grp_masked = clean_sx
  |> group_by(.grp)
  |> summarize(n: count(), tot: sum(.v))
  |> suppress_small_groups(min: 5, distinct_by: .pid, mode: mask)

pipeline united = masked |> union(masked) |> shuffle

sink m_out = stdout from melted
sink s_out = stdout from united
sink g_out = stdout from grp_masked
"#;
    let mut unit = check_source(code, &pol, Some(&lock))
        .map_err(|d| d.render(std::str::from_utf8(code).ok()))?;
    unit.context.2 = true;
    let tx = &unit.program.1[0].1.1;
    let row = |pid, grp: &str, k: &str, v, v2| {
        Record::Row(vec![
            Value(field_ty(tx, 0), Payload::Int(pid)),
            Value(field_ty(tx, 1), Payload::Text(grp.into())),
            Value(field_ty(tx, 2), Payload::Text(k.into())),
            Value(field_ty(tx, 3), Payload::Int(v)),
            Value(field_ty(tx, 4), Payload::Int(v2)),
        ])
    };
    let rows_x = vec![
        row(1, "A", "k1", 10, 20),
        row(2, "B", "k2", 30, 40),
        row(3, "B", "k3", 50, 60),
        row(4, "B", "k4", 55, 65),
        row(5, "B", "k5", 58, 68),
        row(6, "B", "k6", 59, 69),
        row(7, "C", "k7", 70, 80),
        row(8, "C", "k8", 90, 100),
        row(9, "C", "k9", 91, 101),
        row(10, "C", "k10", 92, 102),
        row(11, "C", "k11", 93, 103),
    ];
    let shuffle_idx = unit
        .program
        .2
        .iter()
        .position(|p| matches!(p.1, Op::Shuffle(_)))
        .ok_or("missing shuffle step")?;
    let perm = (shuffle_idx, 6, vec![5, 4, 3, 2, 1, 0]);
    let env = Environment(
        vec![Input::RowsInput(0, rows_x), Input::RowsInput(1, vec![])],
        vec![perm],
        vec![],
    );
    assert_three_way(
        lean_bin,
        &Request(
            unit.program.clone(),
            unit.context.clone(),
            env,
            unit.test_envs.clone(),
        ),
    )?;

    let dup_melt = vec![row(1, "A", "k1", 10, 20), row(1, "A", "k1", 30, 40)];
    let pivot_err_env = Environment(
        vec![Input::RowsInput(0, dup_melt), Input::RowsInput(1, vec![])],
        vec![(shuffle_idx, 0, vec![])],
        vec![],
    );
    assert_three_way(
        lean_bin,
        &Request(unit.program, unit.context, pivot_err_env, unit.test_envs),
    )?;
    Ok(())
}
