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

fn ann(mut e: Expr, fs: &[Field]) -> Expr {
    assert_eq!(expr::annotate(&mut e, fs), Ok(()));
    e
}

fn eq_expr(a: Expr, b: Expr) -> Expr {
    ann(
        closed(Base::Bool, Term::Bin(Binary::Eq, Box::new(a), Box::new(b))),
        &[],
    )
}

fn un_expr(op: Unary, x: Expr) -> Expr {
    ann(closed(Base::Int, Term::Un(op, Box::new(x))), &[])
}

fn bin_expr(op: Binary, a: Expr, b: Expr) -> Expr {
    ann(
        closed(Base::Int, Term::Bin(op, Box::new(a), Box::new(b))),
        &[],
    )
}

fn ter_expr(op: Ternary, a: Expr, b: Expr, c: Expr) -> Expr {
    ann(
        closed(
            Base::Text,
            Term::Ter(op, Box::new(a), Box::new(b), Box::new(c)),
        ),
        &[],
    )
}

fn int_e(n: i64) -> Expr {
    lit(ScalarTy::required(Base::Int), Payload::Int(n))
}

fn dec_e(n: i128) -> Expr {
    lit(ScalarTy::required(Base::Decimal), Payload::Decimal(n))
}

fn flt_e(f: f64) -> Expr {
    let bits = if f == 0.0 { 0u64 } else { f.to_bits() };
    lit(ScalarTy::required(Base::Float), Payload::Float(bits))
}

fn bool_e(b: bool) -> Expr {
    lit(ScalarTy::required(Base::Bool), Payload::Bool(b))
}

fn text_e(s: &str) -> Expr {
    lit(ScalarTy::required(Base::Text), Payload::Text(s.into()))
}

fn date_e(d: i32) -> Expr {
    lit(ScalarTy::required(Base::Date), Payload::Date(d))
}

fn ts_e(t: i64) -> Expr {
    lit(ScalarTy::required(Base::Timestamp), Payload::Timestamp(t))
}

fn dur_e(d: i64) -> Expr {
    lit(ScalarTy::required(Base::Duration), Payload::Duration(d))
}

fn none_e(b: Base) -> Expr {
    lit(ScalarTy::optional(b), Payload::None)
}

fn some_e(b: Base, p: Payload) -> Expr {
    lit(ScalarTy::optional(b), p)
}

fn run_assertions(name: &str, asserts: Vec<Expr>) -> TestResult {
    let mut r = base_request()?;
    r.program.tests.push(Test(
        name.into(),
        vec![],
        asserts.into_iter().map(Assertion::Assert).collect(),
    ));
    r.tests.push(Environment {
        inputs: vec![],
        permutations: vec![],
        macs: vec![],
    });
    let expected = dana_core::oracle::eval(r.clone());
    assert!(
        matches!(expected, Result::Ok(_, _, ref ts) if ts == &[true]),
        "{name} failed in oracle: {expected:?}"
    );
    parity(&r, expected)
}

fn run_arith_error(name: &str, expr_to_fail: Expr, expected_base: Base) -> TestResult {
    let mut r = base_request()?;
    let cmp = eq_expr(
        expr_to_fail,
        match expected_base {
            Base::Int => int_e(0),
            Base::Decimal => dec_e(0),
            Base::Date => date_e(0),
            Base::Timestamp => ts_e(0),
            Base::Duration => dur_e(0),
            _ => unreachable!(),
        },
    );
    r.program
        .tests
        .push(Test(name.into(), vec![], vec![Assertion::Assert(cmp)]));
    r.tests.push(Environment {
        inputs: vec![],
        permutations: vec![],
        macs: vec![],
    });
    let expected = dana_core::oracle::eval(r.clone());
    assert!(
        matches!(expected, Result::Error(Code::Arithmetic, _)),
        "{name} expected Arithmetic error, got {expected:?}"
    );
    parity(&r, expected)
}

#[test]
fn d14_temporal_arithmetic_and_parts_parity() -> TestResult {
    let asserts = vec![
        eq_expr(bin_expr(Binary::Add, date_e(0), int_e(31)), date_e(31)),
        eq_expr(bin_expr(Binary::Sub, date_e(0), int_e(1)), date_e(-1)),
        eq_expr(bin_expr(Binary::Sub, date_e(100), date_e(30)), int_e(70)),
        eq_expr(bin_expr(Binary::Sub, date_e(-1), date_e(0)), int_e(-1)),
        eq_expr(
            bin_expr(Binary::Add, ts_e(0), dur_e(86_400_000_000)),
            ts_e(86_400_000_000),
        ),
        eq_expr(bin_expr(Binary::Sub, ts_e(0), dur_e(1)), ts_e(-1)),
        eq_expr(bin_expr(Binary::Sub, ts_e(500), ts_e(125)), dur_e(375)),
        eq_expr(bin_expr(Binary::Add, dur_e(10), dur_e(-3)), dur_e(7)),
        eq_expr(bin_expr(Binary::Sub, dur_e(10), dur_e(15)), dur_e(-5)),
        eq_expr(un_expr(Unary::Neg, dur_e(42)), dur_e(-42)),
        eq_expr(
            un_expr(Unary::Neg, none_e(Base::Duration)),
            none_e(Base::Duration),
        ),
        eq_expr(un_expr(Unary::Year, date_e(0)), int_e(1970)),
        eq_expr(un_expr(Unary::Month, date_e(0)), int_e(1)),
        eq_expr(un_expr(Unary::Day, date_e(0)), int_e(1)),
        eq_expr(un_expr(Unary::Dow, date_e(0)), int_e(4)),
        eq_expr(un_expr(Unary::Dow, date_e(-1)), int_e(3)),
        eq_expr(un_expr(Unary::Year, date_e(-719_162)), int_e(1)),
        eq_expr(un_expr(Unary::Month, date_e(-719_162)), int_e(1)),
        eq_expr(un_expr(Unary::Day, date_e(-719_162)), int_e(1)),
        eq_expr(un_expr(Unary::Dow, date_e(-719_162)), int_e(1)),
        eq_expr(un_expr(Unary::Year, date_e(2_932_896)), int_e(9999)),
        eq_expr(un_expr(Unary::Month, date_e(2_932_896)), int_e(12)),
        eq_expr(un_expr(Unary::Day, date_e(2_932_896)), int_e(31)),
        eq_expr(un_expr(Unary::Dow, date_e(2_932_896)), int_e(5)),
        eq_expr(un_expr(Unary::Year, date_e(19_782)), int_e(2024)),
        eq_expr(un_expr(Unary::Month, date_e(19_782)), int_e(2)),
        eq_expr(un_expr(Unary::Day, date_e(19_782)), int_e(29)),
        eq_expr(un_expr(Unary::Year, ts_e(-1)), int_e(1969)),
        eq_expr(un_expr(Unary::Month, ts_e(-1)), int_e(12)),
        eq_expr(un_expr(Unary::Day, ts_e(-1)), int_e(31)),
        eq_expr(un_expr(Unary::Hour, ts_e(-1)), int_e(23)),
        eq_expr(un_expr(Unary::Dow, ts_e(-1)), int_e(3)),
        eq_expr(un_expr(Unary::ToDate, ts_e(-1)), date_e(-1)),
        eq_expr(un_expr(Unary::Hour, ts_e(0)), int_e(0)),
        eq_expr(un_expr(Unary::Hour, ts_e(13 * 3_600_000_000)), int_e(13)),
        eq_expr(
            un_expr(Unary::ToDate, none_e(Base::Timestamp)),
            none_e(Base::Date),
        ),
    ];
    run_assertions("temporal", asserts)?;

    run_arith_error(
        "date_add_hi",
        bin_expr(Binary::Add, date_e(2_932_896), int_e(1)),
        Base::Date,
    )?;
    run_arith_error(
        "date_sub_lo",
        bin_expr(Binary::Sub, date_e(-719_162), int_e(1)),
        Base::Date,
    )?;
    run_arith_error(
        "ts_add_hi",
        bin_expr(Binary::Add, ts_e(253_402_300_799_999_999), dur_e(1)),
        Base::Timestamp,
    )?;
    run_arith_error(
        "ts_sub_lo",
        bin_expr(Binary::Sub, ts_e(-62_135_596_800_000_000), dur_e(1)),
        Base::Timestamp,
    )?;
    run_arith_error(
        "dur_add_ovf",
        bin_expr(Binary::Add, dur_e(i64::MAX), dur_e(1)),
        Base::Duration,
    )?;
    run_arith_error(
        "dur_neg_min",
        un_expr(Unary::Neg, dur_e(i64::MIN)),
        Base::Duration,
    )
}

#[test]
fn core_text_operations_parity() -> TestResult {
    let asserts = vec![
        eq_expr(un_expr(Unary::Upper, text_e("abCé1")), text_e("ABCé1")),
        eq_expr(un_expr(Unary::Len, text_e("")), int_e(0)),
        eq_expr(un_expr(Unary::Len, text_e("é🚀a")), int_e(3)),
        eq_expr(un_expr(Unary::Len, none_e(Base::Text)), none_e(Base::Int)),
        eq_expr(
            bin_expr(Binary::StartsWith, text_e("hello"), text_e("he")),
            bool_e(true),
        ),
        eq_expr(
            bin_expr(Binary::StartsWith, text_e("hello"), text_e("")),
            bool_e(true),
        ),
        eq_expr(
            bin_expr(Binary::StartsWith, text_e("hello"), text_e("lo")),
            bool_e(false),
        ),
        eq_expr(
            bin_expr(Binary::EndsWith, text_e("hello"), text_e("lo")),
            bool_e(true),
        ),
        eq_expr(
            bin_expr(Binary::EndsWith, text_e("hello"), text_e("")),
            bool_e(true),
        ),
        eq_expr(
            bin_expr(Binary::EndsWith, text_e("hello"), text_e("he")),
            bool_e(false),
        ),
        eq_expr(
            ter_expr(Ternary::Replace, text_e("a-b-c"), text_e("-"), text_e("_")),
            text_e("a_b_c"),
        ),
        eq_expr(
            ter_expr(Ternary::Replace, text_e("abc"), text_e(""), text_e("X")),
            text_e("abc"),
        ),
        eq_expr(
            ter_expr(Ternary::Replace, text_e("aaa"), text_e("aa"), text_e("b")),
            text_e("ba"),
        ),
        eq_expr(
            ter_expr(
                Ternary::Replace,
                none_e(Base::Text),
                text_e("a"),
                text_e("b"),
            ),
            none_e(Base::Text),
        ),
        eq_expr(
            ter_expr(Ternary::Slice, text_e("aé🚀z"), int_e(1), int_e(2)),
            text_e("é🚀"),
        ),
        eq_expr(
            ter_expr(Ternary::Slice, text_e("abcdef"), int_e(-5), int_e(3)),
            text_e("abc"),
        ),
        eq_expr(
            ter_expr(Ternary::Slice, text_e("abcdef"), int_e(2), int_e(0)),
            text_e(""),
        ),
        eq_expr(
            ter_expr(Ternary::Slice, text_e("abcdef"), int_e(2), int_e(-1)),
            text_e(""),
        ),
        eq_expr(
            ter_expr(Ternary::Slice, text_e("abcdef"), int_e(99), int_e(5)),
            text_e(""),
        ),
        eq_expr(
            ter_expr(Ternary::Split, text_e("a,b,"), text_e(","), int_e(0)),
            some_e(Base::Text, Payload::Text("a".into())),
        ),
        eq_expr(
            ter_expr(Ternary::Split, text_e("a,b,"), text_e(","), int_e(2)),
            some_e(Base::Text, Payload::Text("".into())),
        ),
        eq_expr(
            ter_expr(Ternary::Split, text_e("a,b"), text_e(","), int_e(5)),
            none_e(Base::Text),
        ),
        eq_expr(
            ter_expr(Ternary::Split, text_e("a,b"), text_e(","), int_e(-1)),
            none_e(Base::Text),
        ),
        eq_expr(
            ter_expr(Ternary::Split, text_e("a,b"), text_e(""), int_e(0)),
            none_e(Base::Text),
        ),
        eq_expr(
            ter_expr(Ternary::Split, none_e(Base::Text), text_e(","), int_e(0)),
            none_e(Base::Text),
        ),
    ];
    run_assertions("text", asserts)
}

#[test]
fn try_parse_all_types_and_integrity_discharge_parity() -> TestResult {
    let long_mid = format!("1.{}5", "0".repeat(780));
    let asserts = vec![
        eq_expr(
            un_expr(Unary::TryParseInt, text_e("0")),
            some_e(Base::Int, Payload::Int(0)),
        ),
        eq_expr(
            un_expr(Unary::TryParseInt, text_e("-0")),
            some_e(Base::Int, Payload::Int(0)),
        ),
        eq_expr(
            un_expr(Unary::TryParseInt, text_e("-9223372036854775808")),
            some_e(Base::Int, Payload::Int(i64::MIN)),
        ),
        eq_expr(
            un_expr(Unary::TryParseInt, text_e("9223372036854775807")),
            some_e(Base::Int, Payload::Int(i64::MAX)),
        ),
        eq_expr(
            un_expr(Unary::TryParseInt, text_e("9223372036854775808")),
            none_e(Base::Int),
        ),
        eq_expr(un_expr(Unary::TryParseInt, text_e("01")), none_e(Base::Int)),
        eq_expr(un_expr(Unary::TryParseInt, text_e("+1")), none_e(Base::Int)),
        eq_expr(un_expr(Unary::TryParseInt, text_e(" 1")), none_e(Base::Int)),
        eq_expr(
            un_expr(Unary::TryParseInt, none_e(Base::Text)),
            none_e(Base::Int),
        ),
        eq_expr(
            un_expr(Unary::TryParseDecimal, text_e("-12.34")),
            some_e(Base::Decimal, Payload::Decimal(-12_340_000_000_000_000_000)),
        ),
        eq_expr(
            un_expr(Unary::TryParseDecimal, text_e("0.000000000000000001")),
            some_e(Base::Decimal, Payload::Decimal(1)),
        ),
        eq_expr(
            un_expr(Unary::TryParseDecimal, text_e("0.0000000000000000001")),
            none_e(Base::Decimal),
        ),
        eq_expr(
            un_expr(Unary::TryParseDecimal, text_e("1.")),
            none_e(Base::Decimal),
        ),
        eq_expr(
            un_expr(Unary::TryParseDecimal, text_e(".5")),
            none_e(Base::Decimal),
        ),
        eq_expr(
            un_expr(
                Unary::TryParseDecimal,
                text_e("170141183460469231731687303715884105728"),
            ),
            none_e(Base::Decimal),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("-0.0")),
            some_e(Base::Float, Payload::Float(0)),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("0.1")),
            some_e(Base::Float, Payload::Float(0.1f64.to_bits())),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("1.7976931348623157e308")),
            some_e(Base::Float, Payload::Float(f64::MAX.to_bits())),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("1e309")),
            none_e(Base::Float),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("5e-324")),
            some_e(Base::Float, Payload::Float(1)),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("2e-324")),
            some_e(Base::Float, Payload::Float(0)),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e(&long_mid)),
            some_e(Base::Float, Payload::Float(1.0f64.to_bits())),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("NaN")),
            none_e(Base::Float),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("1.5f")),
            none_e(Base::Float),
        ),
        eq_expr(
            un_expr(Unary::TryParseFloat, text_e("01.5")),
            none_e(Base::Float),
        ),
        eq_expr(
            un_expr(Unary::TryParseBool, text_e("true")),
            some_e(Base::Bool, Payload::Bool(true)),
        ),
        eq_expr(
            un_expr(Unary::TryParseBool, text_e("false")),
            some_e(Base::Bool, Payload::Bool(false)),
        ),
        eq_expr(
            un_expr(Unary::TryParseBool, text_e("True")),
            none_e(Base::Bool),
        ),
        eq_expr(
            un_expr(Unary::TryParseDate, text_e("2024-02-29")),
            some_e(Base::Date, Payload::Date(19_782)),
        ),
        eq_expr(
            un_expr(Unary::TryParseDate, text_e("2023-02-29")),
            none_e(Base::Date),
        ),
        eq_expr(
            un_expr(Unary::TryParseDate, text_e("2000-02-29")),
            some_e(Base::Date, Payload::Date(11_016)),
        ),
        eq_expr(
            un_expr(Unary::TryParseDate, text_e("1900-02-29")),
            none_e(Base::Date),
        ),
        eq_expr(
            un_expr(Unary::TryParseDate, text_e("0000-01-01")),
            none_e(Base::Date),
        ),
        eq_expr(
            un_expr(
                Unary::TryParseTimestamp,
                text_e("1969-12-31T23:59:59.999999Z"),
            ),
            some_e(Base::Timestamp, Payload::Timestamp(-1)),
        ),
        eq_expr(
            un_expr(Unary::TryParseTimestamp, text_e("1970-01-01T00:00:00.5Z")),
            some_e(Base::Timestamp, Payload::Timestamp(500_000)),
        ),
        eq_expr(
            un_expr(
                Unary::TryParseTimestamp,
                text_e("1970-01-01T00:00:00.1234567Z"),
            ),
            none_e(Base::Timestamp),
        ),
        eq_expr(
            un_expr(Unary::TryParseTimestamp, text_e("1970-01-01T24:00:00Z")),
            none_e(Base::Timestamp),
        ),
    ];
    run_assertions("try_parse", asserts)?;

    let mut r = base_request()?;
    let pii_trusted = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let pii_untrusted = Label {
        tags: vec!["pii".into()],
        trust: Trust::Untrusted,
    };
    let id_ty = ScalarTy::required(Base::Int);
    let txt_ty = ScalarTy::required(Base::Text);
    let orig = Origin {
        plan: 0,
        stream: 0,
        determinant: vec!["id".into()],
    };
    let src_ty = TableTy {
        fields: vec![
            Field {
                name: "id".into(),
                ty: id_ty,
                label: bottom(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: vec![orig.clone()],
                },
                generation: Gen::Raw,
            },
            Field {
                name: "raw".into(),
                ty: txt_ty,
                label: pii_untrusted.clone(),
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: vec![orig],
                },
                generation: Gen::Raw,
            },
        ],
        membership: bottom(),
        order: bottom(),
        grain: Grain {
            keys: vec![vec!["id".into()]],
            singleton: false,
        },
        outcome: pii_untrusted.clone(),
    };
    r.program.sources = vec![Source {
        name: "s".into(),
        ty: SourceTy(
            Adapter::Db("store".into(), "raw".into()),
            src_ty.clone(),
            None,
        ),
        columns: vec![
            Column {
                name: "id".into(),
                raw: "id".into(),
                ty: id_ty,
                label: bottom(),
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
            Column {
                name: "raw".into(),
                raw: "raw".into(),
                ty: txt_ty,
                label: pii_untrusted,
                risk: Risk::Current,
                person: false,
                predicate: None,
            },
        ],
        keys: vec![vec!["id".into()]],
    }];
    r.program.plans = vec![Plan(src_ty.clone(), Op::Read(0, Arm::Ok))];

    let raw_f = field(&src_ty.fields[1]);
    let parsed = ann(
        closed(Base::Int, Term::Un(Unary::TryParseInt, Box::new(raw_f))),
        &src_ty.fields,
    );
    assert_eq!(parsed.label, pii_trusted);
    let safe_txt = ann(
        closed(
            Base::Text,
            Term::Interpolate("v=".into(), vec![(parsed, "".into())]),
        ),
        &src_ty.fields,
    );
    let d = append(
        &mut r.program,
        Op::Derive(0, vec![("safe".into(), safe_txt)]),
    )
    .map_err(|_| "derive")?;
    let proj = append(&mut r.program, Op::Select(d, vec!["safe".into()])).map_err(|_| "select")?;
    r.program.sinks.push(Sink {
        name: "csv_unsan".into(),
        ty: SinkTy(
            Destination::File("out.csv".into(), true, false),
            r.program.plans[proj].0.clone(),
            vec!["pii".into()],
        ),
        plan: proj,
    });
    r.context.export_enabled = true;
    r.context.grants = vec![
        Grant::AllowExport(Target::File("out.csv".into()), vec!["pii".into()]),
        Grant::AllowRead(Target::Db("store".into(), "raw".into()), vec!["pii".into()]),
        Grant::AllowWrite(Target::File("out.csv".into()), vec!["pii".into()]),
    ];
    r.context.grants.sort_by_key(encode);
    r.live.inputs[0] = Input::RowsInput(
        0,
        vec![
            Record::Row(vec![
                Value(id_ty, Payload::Int(1)),
                Value(txt_ty, Payload::Text("42".into())),
            ]),
            Record::Row(vec![
                Value(id_ty, Payload::Int(2)),
                Value(txt_ty, Payload::Text("=CMD()".into())),
            ]),
        ],
    );
    let ok_res = dana_core::oracle::eval(r.clone());
    assert!(
        matches!(ok_res, Result::Ok(..)),
        "expected ok, got {ok_res:?}"
    );
    parity(&r, ok_res)?;

    let mut no_pii_allow = r.clone();
    no_pii_allow.program.sinks[0].ty.2.clear();
    parity(&no_pii_allow, Result::Error(Code::Denied, bottom()))?;

    let mut raw_sink = r.clone();
    raw_sink.program.sinks[0].plan = 0;
    raw_sink.program.sinks[0].ty.1 = raw_sink.program.plans[0].0.clone();
    parity(&raw_sink, Result::Error(Code::Denied, bottom()))
}

#[test]
fn arithmetic_mod_abs_floor_ceil_parity() -> TestResult {
    let asserts = vec![
        eq_expr(bin_expr(Binary::Mod, int_e(7), int_e(3)), int_e(1)),
        eq_expr(bin_expr(Binary::Mod, int_e(-7), int_e(3)), int_e(-1)),
        eq_expr(bin_expr(Binary::Mod, int_e(7), int_e(-3)), int_e(1)),
        eq_expr(bin_expr(Binary::Mod, int_e(-7), int_e(-3)), int_e(-1)),
        eq_expr(bin_expr(Binary::Mod, int_e(i64::MIN), int_e(-1)), int_e(0)),
        eq_expr(
            bin_expr(
                Binary::Mod,
                dec_e(7_500_000_000_000_000_000),
                dec_e(2_000_000_000_000_000_000),
            ),
            dec_e(1_500_000_000_000_000_000),
        ),
        eq_expr(
            bin_expr(
                Binary::Mod,
                dec_e(-7_500_000_000_000_000_000),
                dec_e(2_000_000_000_000_000_000),
            ),
            dec_e(-1_500_000_000_000_000_000),
        ),
        eq_expr(un_expr(Unary::Abs, int_e(-5)), int_e(5)),
        eq_expr(un_expr(Unary::Abs, int_e(0)), int_e(0)),
        eq_expr(un_expr(Unary::Abs, dec_e(-(i128::MAX))), dec_e(i128::MAX)),
        eq_expr(un_expr(Unary::Abs, flt_e(-2.5)), flt_e(2.5)),
        eq_expr(
            un_expr(Unary::Floor, dec_e(1_200_000_000_000_000_000)),
            dec_e(1_000_000_000_000_000_000),
        ),
        eq_expr(
            un_expr(Unary::Floor, dec_e(-1_200_000_000_000_000_000)),
            dec_e(-2_000_000_000_000_000_000),
        ),
        eq_expr(
            un_expr(Unary::Floor, dec_e(-2_000_000_000_000_000_000)),
            dec_e(-2_000_000_000_000_000_000),
        ),
        eq_expr(
            un_expr(Unary::Ceil, dec_e(1_200_000_000_000_000_000)),
            dec_e(2_000_000_000_000_000_000),
        ),
        eq_expr(
            un_expr(Unary::Ceil, dec_e(-1_200_000_000_000_000_000)),
            dec_e(-1_000_000_000_000_000_000),
        ),
        eq_expr(un_expr(Unary::Floor, flt_e(1.2)), flt_e(1.0)),
        eq_expr(un_expr(Unary::Floor, flt_e(-1.2)), flt_e(-2.0)),
        eq_expr(un_expr(Unary::Floor, flt_e(0.5)), flt_e(0.0)),
        eq_expr(un_expr(Unary::Ceil, flt_e(-0.5)), flt_e(0.0)),
        eq_expr(un_expr(Unary::Ceil, flt_e(-1.2)), flt_e(-1.0)),
        eq_expr(un_expr(Unary::Ceil, flt_e(1.2)), flt_e(2.0)),
        eq_expr(un_expr(Unary::Floor, flt_e(f64::MAX)), flt_e(f64::MAX)),
        eq_expr(un_expr(Unary::Ceil, flt_e(f64::MIN)), flt_e(f64::MIN)),
    ];
    run_assertions("arith_1c", asserts)?;

    run_arith_error(
        "mod_int_zero",
        bin_expr(Binary::Mod, int_e(1), int_e(0)),
        Base::Int,
    )?;
    run_arith_error(
        "mod_dec_zero",
        bin_expr(Binary::Mod, dec_e(1_000_000_000_000_000_000), dec_e(0)),
        Base::Decimal,
    )?;
    run_arith_error(
        "abs_int_min",
        un_expr(Unary::Abs, int_e(i64::MIN)),
        Base::Int,
    )?;
    run_arith_error(
        "floor_dec_ovf",
        un_expr(Unary::Floor, dec_e(-i128::MAX)),
        Base::Decimal,
    )?;
    run_arith_error(
        "ceil_dec_ovf",
        un_expr(Unary::Ceil, dec_e(i128::MAX)),
        Base::Decimal,
    )
}

#[test]
fn extra_columns_modes_parity() -> TestResult {
    for mode in [
        ExtraColumns::Reject,
        ExtraColumns::Ignore,
        ExtraColumns::Quarantine,
    ] {
        let mut r = base_request()?;
        r.program.sources[0].ty.0 = Adapter::File("source.jsonl".into(), mode);
        let expected = dana_core::oracle::eval(r.clone());
        assert!(matches!(expected, Result::Ok(..)));
        parity(&r, expected)?;
    }
    Ok(())
}
