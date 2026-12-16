#![forbid(unsafe_code)]

use crate::{FailureStage, assert_three_way_err, assert_three_way_ok};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::*;
use dana_core::oracle::scalar::SCALE;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::result::Result;

pub(crate) fn base_request() -> Request {
    let l = check::bottom();
    let ty = ScalarTy::required(Base::Int);
    let col = Column {
        name: "x".into(),
        raw: "x".into(),
        ty,
        label: l.clone(),
        risk: Risk::Current,
        person: false,
        predicate: None,
    };
    let f = Field {
        name: "x".into(),
        ty,
        label: l.clone(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![Origin {
                plan: 0,
                stream: 0,
                determinant: vec![],
            }],
        },
        generation: Gen::Raw,
    };
    let ok_t = TableTy {
        fields: vec![f],
        membership: l.clone(),
        order: l.clone(),
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        outcome: l.clone(),
    };
    let bad_cols = ["line", "column", "error_kind"];
    let bad_bases = [Base::Int, Base::Text, Base::Text];
    let bad_fields: Vec<Field> = bad_cols
        .iter()
        .zip(bad_bases)
        .map(|(n, b)| Field {
            name: (*n).into(),
            ty: ScalarTy {
                base: b,
                nullable: false,
            },
            label: l.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        })
        .collect();
    let bad_t = TableTy {
        fields: bad_fields,
        membership: l.clone(),
        order: l.clone(),
        grain: Grain {
            keys: vec![vec!["line".into()]],
            singleton: false,
        },
        outcome: l.clone(),
    };
    let src = Source {
        name: "s".into(),
        ty: SourceTy(
            Adapter::File("in.csv".into(), ExtraColumns::Reject),
            ok_t.clone(),
            Some(bad_t),
        ),
        columns: vec![col],
        keys: vec![],
    };
    let p = Program {
        tags: vec![
            "ferpa".into(),
            "financial".into(),
            "health".into(),
            "pii".into(),
            "secret".into(),
        ],
        sources: vec![src],
        plans: vec![Plan(ok_t, Op::Read(0, Arm::Ok))],
        sinks: vec![],
        tests: vec![],
    };
    let ctx = Context {
        minimum: 5,
        forbid_manual: false,
        export_enabled: true,
        grants: vec![Grant::AllowRead(Target::File("in.csv".into()), vec![])],
        approvals: vec![],
        coarser: vec![],
    };
    let env = Environment {
        inputs: vec![Input::RowsInput(
            0,
            vec![
                Record::Row(vec![Value(ty, Payload::Int(10))]),
                Record::Row(vec![Value(ty, Payload::Int(20))]),
            ],
        )],
        permutations: vec![],
        macs: vec![],
    };
    Request {
        program: p,
        context: ctx,
        live: env,
        tests: vec![],
    }
}

pub(crate) fn field_ty(t: &TableTy, idx: usize) -> ScalarTy {
    t.fields[idx].ty
}

pub(crate) fn test_examples_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let root = super::repo::repo_root();
    let pol =
        parse_policy(&fs::read(root.join("examples/dana.policy"))?).map_err(|e| e.to_string())?;
    let lock =
        parse_lock(&fs::read(root.join("examples/schema.lock"))?).map_err(|e| e.to_string())?;

    let exp_unit = check_source(
        &fs::read(root.join("examples/expenses.dana"))?,
        &pol,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let exp_src_t = &exp_unit.program.sources[0].ty.1;
    let exp_env = Environment {
        inputs: vec![Input::RowsInput(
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
        permutations: vec![],
        macs: vec![],
    };
    assert_three_way_ok(
        lean_bin,
        &exp_unit.to_request(exp_env, exp_unit.context.export_enabled),
    )?;

    let enr_unit = check_source(
        &fs::read(root.join("examples/enrollment_report.dana"))?,
        &pol,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let st_t = &enr_unit.program.sources[0].ty.1;
    let en_t = &enr_unit.program.sources[1].ty.1;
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
    let enr_env = Environment {
        inputs: vec![Input::RowsInput(0, s_rows), Input::RowsInput(1, e_rows)],
        permutations: vec![],
        macs: vec![],
    };
    assert!(!enr_unit.context.export_enabled);
    assert_three_way_ok(lean_bin, &enr_unit.to_request(enr_env, true))?;

    let reg_unit = check_source(
        &fs::read(root.join("examples/registrar_sync.dana"))?,
        &pol,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let rs_t = &reg_unit.program.sources[0].ty.1;
    let reg_env = Environment {
        inputs: vec![
            Input::RowsInput(
                0,
                vec![
                    Record::Row(vec![
                        Value(field_ty(rs_t, 0), Payload::Int(1)),
                        Value(field_ty(rs_t, 1), Payload::Text("a@x.org".into())),
                        Value(field_ty(rs_t, 2), Payload::Text("CS".into())),
                    ]),
                    Record::Row(vec![
                        Value(field_ty(rs_t, 0), Payload::Int(2)),
                        Value(field_ty(rs_t, 1), Payload::Text("B@X.ORG".into())),
                        Value(field_ty(rs_t, 2), Payload::Text(" Math ".into())),
                    ]),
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
        permutations: vec![],
        macs: vec![],
    };
    assert!(!reg_unit.context.export_enabled);
    assert_three_way_ok(lean_bin, &reg_unit.to_request(reg_env, true))?;
    Ok(())
}

pub(crate) fn test_all_error_codes_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let mut r_invalid = base_request();
    r_invalid.live.inputs.clear();
    assert_three_way_err(lean_bin, &r_invalid, FailureStage::Check, Code::Invalid)?;

    let mut r_denied = base_request();
    r_denied.context.grants.clear();
    assert_three_way_err(lean_bin, &r_denied, FailureStage::Check, Code::Denied)?;

    let mut r_shape = base_request();
    r_shape.program.sources[0].ty.2 = None;
    r_shape.program.sources[0].ty.0 = Adapter::Db("db".into(), "t".into());
    r_shape.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "t".into()),
        vec![],
    )];
    r_shape.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Invalid(String::new(), "shape".into())],
    )];
    assert_three_way_err(lean_bin, &r_shape, FailureStage::Admission, Code::Shape)?;

    let mut r_decode = r_shape.clone();
    r_decode.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Invalid("x".into(), "decode".into())],
    )];
    assert_three_way_err(lean_bin, &r_decode, FailureStage::Admission, Code::Decode)?;

    let mut r_constraint = r_shape.clone();
    let ty = ScalarTy::required(Base::Int);
    let mut pred = dana_core::frontend::types::make_expr(
        ScalarTy::required(Base::Bool),
        Term::Bin(
            Binary::Gt,
            Box::new(dana_core::frontend::types::make_expr(
                ty,
                Term::Field("x".into()),
            )),
            Box::new(dana_core::frontend::types::make_expr(
                ty,
                Term::Lit(Value(ty, Payload::Int(0))),
            )),
        ),
    );
    expr::annotate(&mut pred, &r_constraint.program.sources[0].ty.1.fields)
        .map_err(|c| format!("{c:?}"))?;
    r_constraint.program.sources[0].columns[0].predicate = Some(pred);
    r_constraint.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![Value(ty, Payload::Int(-1))])],
    )];
    assert_three_way_err(
        lean_bin,
        &r_constraint,
        FailureStage::Admission,
        Code::Constraint,
    )?;

    let mut r_dup = base_request();
    r_dup.program.sources[0].keys = vec![vec!["x".into()]];
    r_dup.program.sources[0].ty.1.grain = Grain {
        keys: vec![vec!["x".into()]],
        singleton: false,
    };
    r_dup.program.sources[0].ty.1.fields[0].grain.origins = vec![Origin {
        plan: 0,
        stream: 0,
        determinant: vec!["x".into()],
    }];
    r_dup.program.plans[0].0 = r_dup.program.sources[0].ty.1.clone();
    r_dup.live.inputs = vec![Input::RowsInput(
        0,
        vec![
            Record::Row(vec![Value(ty, Payload::Int(7))]),
            Record::Row(vec![Value(ty, Payload::Int(7))]),
        ],
    )];
    assert_three_way_err(lean_bin, &r_dup, FailureStage::Admission, Code::Duplicate)?;

    let mut r_arith = base_request();
    let mut div_zero = dana_core::frontend::types::make_expr(
        ty,
        Term::Bin(
            Binary::Div,
            Box::new(dana_core::frontend::types::make_expr(
                ty,
                Term::Field("x".into()),
            )),
            Box::new(dana_core::frontend::types::make_expr(
                ty,
                Term::Lit(Value(ty, Payload::Int(0))),
            )),
        ),
    );
    expr::annotate(&mut div_zero, &r_arith.program.plans[0].0.fields)
        .map_err(|c| format!("{c:?}"))?;
    let derive_op = Op::Derive(0, vec![("q".into(), div_zero)]);
    let deriv_t = plan::infer(&r_arith.program, 1, &derive_op).map_err(|c| format!("{c:?}"))?;
    r_arith.program.plans.push(Plan(deriv_t, derive_op));
    let limit_op = Op::Limit(1, 1);
    let limit_t = plan::infer(&r_arith.program, 2, &limit_op).map_err(|c| format!("{c:?}"))?;
    r_arith.program.plans.push(Plan(limit_t, limit_op));
    assert_three_way_err(lean_bin, &r_arith, FailureStage::Vm, Code::Arithmetic)?;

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
    u_val.context.export_enabled = true;
    let val_env = {
        let t_val = &u_val.program.sources[0].ty.1;
        Environment {
            inputs: vec![Input::RowsInput(
                0,
                vec![Record::Row(vec![
                    Value(field_ty(t_val, 0), Payload::Text("bad-token!".into())),
                    Value(field_ty(t_val, 1), Payload::Decimal(SCALE)),
                ])],
            )],
            permutations: vec![],
            macs: vec![],
        }
    };
    assert_three_way_err(
        lean_bin,
        &u_val.to_request(val_env, u_val.context.export_enabled),
        FailureStage::Vm,
        Code::Validation,
    )?;

    let dec_min_code = br#"
schema R { tok: Text amt: Decimal }
source s = file("in.csv") as R
pipeline p = s.ok |> summarize(tot: sum(.amt))
sink o = stdout from p
"#;
    let mut u_dec = check_source(dec_min_code, &pol, Some(&lock)).map_err(|d| d.render(None))?;
    u_dec.context.export_enabled = true;
    let half_min = -(1i128 << 126);
    let dec_env = {
        let t_dec = &u_dec.program.sources[0].ty.1;
        Environment {
            inputs: vec![Input::RowsInput(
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
            permutations: vec![],
            macs: vec![],
        }
    };
    assert_three_way_err(
        lean_bin,
        &u_dec.to_request(dec_env, u_dec.context.export_enabled),
        FailureStage::Vm,
        Code::Arithmetic,
    )?;

    let root = super::repo::repo_root();
    let ex_pol =
        parse_policy(&fs::read(root.join("examples/dana.policy"))?).map_err(|e| e.to_string())?;
    let ex_lock =
        parse_lock(&fs::read(root.join("examples/schema.lock"))?).map_err(|e| e.to_string())?;
    let reg_unit = check_source(
        &fs::read(root.join("examples/registrar_sync.dana"))?,
        &ex_pol,
        Some(&ex_lock),
    )
    .map_err(|d| d.render(None))?;
    assert_three_way_ok(
        lean_bin,
        &reg_unit.to_request(
            Environment {
                inputs: vec![
                    Input::RowsInput(0, vec![Record::Invalid("email".into(), "decode".into())]),
                    Input::RowsInput(1, vec![]),
                ],
                permutations: vec![],
                macs: vec![],
            },
            true,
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
    u_ass.context.forbid_manual = true;
    u_ass.context.export_enabled = true;
    assert_three_way_err(
        lean_bin,
        &u_ass.to_request(
            Environment {
                inputs: vec![Input::RowsInput(0, vec![])],
                permutations: vec![],
                macs: vec![],
            },
            u_ass.context.export_enabled,
        ),
        FailureStage::Vm,
        Code::Assertion,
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
    unit.context.export_enabled = true;
    let ta = &unit.program.sources[0].ty.1;
    let tb = &unit.program.sources[1].ty.1;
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

    let rn_ty = ScalarTy::required(Base::Int);
    let macs = (1..=10i64)
        .map(|k| {
            let v = Value(rn_ty, Payload::Int(k));
            let msg = format!("(pseudonym 1 \"rn\" {})\n", v.render());
            let d = sha256::hmac_sha256(b"secret", msg.as_bytes());
            MacEntry("k".into(), 1, "rn".into(), v, d)
        })
        .collect();

    let env = Environment {
        inputs: vec![Input::RowsInput(0, rows_a), Input::RowsInput(1, rows_b)],
        permutations: vec![],
        macs,
    };
    assert_three_way_ok(lean_bin, &unit.to_request(env, unit.context.export_enabled))?;
    test_reshape_suppress_shuffle_union_three_way(lean_bin)
}

fn test_reshape_suppress_shuffle_union_three_way(lean_bin: &Path) -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(
        b"
allow read file \"x.csv\" [pii]
allow read file \"y.csv\" [pii]
allow release \"a0a594d6dfdfb67fe5e7a0dc56c9c44f0cbf5dace3d81a3e056d9e8b4a042fcb\" sink m_out plan 1 \"approved_audit\" [pii]
allow release \"a0a594d6dfdfb67fe5e7a0dc56c9c44f0cbf5dace3d81a3e056d9e8b4a042fcb\" sink s_out plan 1 \"approved_audit\" [pii]
allow release \"a0a594d6dfdfb67fe5e7a0dc56c9c44f0cbf5dace3d81a3e056d9e8b4a042fcb\" sink g_out plan 1 \"approved_audit\" [pii]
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
    unit.context.export_enabled = true;
    let tx = &unit.program.sources[0].ty.1;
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
        .plans
        .iter()
        .position(|p| matches!(p.1, Op::Shuffle(_)))
        .ok_or("missing shuffle step")?;
    let perm = (shuffle_idx, 6, vec![5, 4, 3, 2, 1, 0]);
    let env = Environment {
        inputs: vec![Input::RowsInput(0, rows_x), Input::RowsInput(1, vec![])],
        permutations: vec![perm],
        macs: vec![],
    };
    assert_three_way_ok(lean_bin, &unit.to_request(env, unit.context.export_enabled))?;

    let dup_melt = vec![row(1, "A", "k1", 10, 20), row(1, "A", "k1", 30, 40)];
    let pivot_err_env = Environment {
        inputs: vec![Input::RowsInput(0, dup_melt), Input::RowsInput(1, vec![])],
        permutations: vec![(shuffle_idx, 0, vec![])],
        macs: vec![],
    };
    assert_three_way_err(
        lean_bin,
        &unit.to_request(pivot_err_env, unit.context.export_enabled),
        FailureStage::Vm,
        Code::Pivot,
    )?;
    Ok(())
}
