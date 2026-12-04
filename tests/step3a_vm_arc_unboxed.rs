use std::sync::Arc;
use std::time::{Duration, Instant};

use dana::core::{
    AggKind, BigInt, ColSpec, JoinKind, JoinOn, Literal, PrimOp, Program, RowExpr, ScalarTy,
    SortDir, SuppressMode, TagSet, WindowFn, WindowItem,
};
use dana::formats::crypto::hmac_sha256_pseudonym_versioned;
use dana::formats::regex::Regex;
use dana::oracle::eval::{PrimResult, eval_prim_op, pseudonymize_token};
use dana::oracle::value::{GroupMeta, TableRow, TableVal, Val, val_eq, val_list_eq};
use dana::runtime::ir::{ExecPrimOp, ExecProgram, ExecRowExpr, PseudonymizeMode};
use dana::vm::batch::{Column, ColumnData, NullBitmap};
use dana::vm::expr::{
    RegVal, RowEvalErr, RowEvalHost, RowInstr, compile_core_row_expr, compile_exec_row_expr,
    eval_row_program, eval_scalar_exec_prim,
};
use dana::vm::ops::agg::{op_suppress_small_cells, op_suppress_small_groups};
use dana::vm::ops::join::op_hash_join;
use dana::vm::ops::sort_win::{
    fisher_yates_shuffle, op_shuffle, op_sort, op_sort_limit, op_window,
};
use dana::vm::ops::{OpExecConfig, VmMode, VmTable, op_pseudonymize, op_select};

fn assert_value(actual: Val, expected: Val) {
    assert!(val_eq(&actual, &expected), "{actual:?} != {expected:?}");
}

fn assert_rows(actual: Vec<Vec<Val>>, expected: Vec<Vec<Val>>) {
    assert_eq!(actual.len(), expected.len());
    for (a, b) in actual.iter().zip(&expected) {
        assert!(val_list_eq(a, b), "{a:?} != {b:?}");
    }
}

fn config(mode: VmMode, batch_size: usize) -> OpExecConfig {
    OpExecConfig {
        batch_size,
        parallel_threshold_rows: usize::MAX,
        max_threads: None,
        mode,
        pseudonymize_mode: PseudonymizeMode::HmacSha256,
    }
}

fn col(name: &str, ty: ScalarTy) -> ColSpec {
    ColSpec {
        name: name.to_owned(),
        ty,
        ..ColSpec::default()
    }
}

fn opt(ty: ScalarTy) -> ScalarTy {
    ScalarTy::Option(Box::new(ty))
}
fn some(value: Val) -> Val {
    Val::OptSome(Box::new(value))
}
fn int(n: i64) -> Val {
    Val::Int(BigInt::from(n))
}
fn date(n: i64) -> Val {
    Val::Date(BigInt::from(n))
}
fn timestamp(n: i64) -> Val {
    Val::Timestamp(BigInt::from(n))
}
fn text(s: &str) -> Val {
    Val::Text(s.to_string())
}

fn table(cols: Vec<ColSpec>, rows: Vec<Vec<Val>>, batch_size: usize) -> VmTable {
    VmTable::from_table_val(
        &TableVal {
            cols,
            rows: rows
                .into_iter()
                .map(|cells| TableRow {
                    cells,
                    group_meta: None,
                })
                .collect(),
        },
        batch_size,
    )
}

struct Host;

impl RowEvalHost for Host {
    fn lookup_outer(&self, _: &str) -> Option<Val> {
        None
    }
    fn lookup_const(&self, _: &str) -> Option<Val> {
        None
    }
    fn call_pure_fallback(&self, _: &str, _: Vec<Val>) -> Result<Val, RowEvalErr> {
        Err(RowEvalErr::Failed("unexpected fallback".to_owned()))
    }
}

#[test]
fn bitmap_boundaries_and_shared_views() -> Result<(), String> {
    for n in [0, 1, 63, 64, 65, 129] {
        let valid = NullBitmap::all_valid(n);
        assert!(valid.backing().is_none());
        assert_eq!(valid.count_valid(), n);
        assert!(!valid.is_valid(n));
        assert_eq!(NullBitmap::all_null(n).count_valid(), 0);
        let flags: Vec<_> = (0..n).map(|i| i % 3 == 1).collect();
        let bm: NullBitmap = flags.iter().copied().collect();
        assert_eq!(bm.count_valid(), flags.iter().filter(|&&v| v).count());
        let sliced = bm.slice(1, n);
        assert_eq!(sliced.len(), n.saturating_sub(1));
        assert_eq!(
            sliced.count_valid(),
            flags.iter().skip(1).filter(|&&v| v).count()
        );
        if let (Some(a), Some(b)) = (bm.backing(), sliced.backing()) {
            assert!(Arc::ptr_eq(a, b));
        }
    }

    let t = table(
        vec![
            col("label", ScalarTy::Text),
            col("amount", opt(ScalarTy::Int)),
        ],
        vec![
            vec![text("abc"), some(int(7))],
            vec![text("é"), Val::OptNone],
            vec![text("z"), some(int(9))],
        ],
        16,
    );
    let sliced = t.batches[0].cols[0].slice(1, 1);
    let p = op_select(
        t.clone(),
        &["label".into(), "amount".into()],
        VmMode::CoreV01,
    )
    .expect("project");
    let ColumnData::Text { offsets, data } = &t.batches[0].cols[0].data else {
        return Err("text layout".to_owned());
    };
    for view in [
        &p.batches[0].cols[0],
        &sliced,
        &t.batches[0].cols[0].clone(),
    ] {
        let ColumnData::Text {
            offsets: o,
            data: d,
        } = &view.data
        else {
            return Err("text layout".to_owned());
        };
        assert!(Arc::ptr_eq(offsets.backing(), o.backing()));
        assert!(Arc::ptr_eq(data.backing(), d.backing()));
    }
    assert_eq!(sliced.data.text_at(0), Some("é"));
    let a = &t.batches[0].cols[1];
    let b = a.slice(1, 2);
    let (ColumnData::Int(a), ColumnData::Int(bv)) = (&a.data, &b.data) else {
        return Err("integer layout".to_owned());
    };
    assert!(Arc::ptr_eq(a.backing(), bv.backing()));
    assert!(b.is_null(0));
    assert_value(b.get_val(1), some(int(9)));
    assert_eq!(t.batches[0].cols[0].slice(usize::MAX, 5).len(), 0);
    Ok(())
}

#[test]
fn regex_classes_anchor_and_instruction_bound() -> Result<(), String> {
    assert_eq!(Regex::compile("^")?.replace_all("éa", "|"), "|éa");
    assert_eq!(Regex::compile("^a|b$")?.replace_all("aaab", "X"), "XaaX");
    assert_eq!(Regex::compile("a|$")?.replace_all("ba", "X"), "bXX");
    assert_eq!(Regex::compile("b*")?.replace_all("é", "X"), "XéX");
    assert!(Regex::compile(r"^[\d\w\s-]+$")?.is_match("J_9 -\t"));
    assert!(Regex::compile(r"^[a-z[:digit:]\]]+$")?.is_match("abc91]"));
    assert!(Regex::compile(r"^[^\D]+$")?.is_match("123"));
    assert!(!Regex::compile(r"^[^\D]+$")?.is_match("é"));
    assert!(Regex::compile(r"^[[:^digit:]]+$")?.is_match("aé"));
    assert!(Regex::compile(r"[a-\d]").is_err());
    assert!(Regex::compile("a{16380}").is_ok());
    assert!(Regex::compile("a{16381}").is_err());
    assert!(Regex::compile("((a{128}){128}){128}").is_err());
    let many = "a".repeat(10_000);
    let start = Instant::now();
    assert_eq!(
        Regex::compile("a.*z|a")?.replace_all(&many, "x"),
        "x".repeat(many.len())
    );
    assert!(start.elapsed() < Duration::from_secs(3));
    Ok(())
}

#[test]
fn nullable_temporal_and_cached_regex_bytecode() -> Result<(), String> {
    let t = table(
        vec![
            col("d", opt(ScalarTy::Date)),
            col("other", opt(ScalarTy::Date)),
            col("ts", ScalarTy::Timestamp),
            col("name", ScalarTy::Text),
        ],
        vec![
            vec![some(date(1)), Val::OptNone, timestamp(1), text("Ab9")],
            vec![
                Val::OptNone,
                some(date(3)),
                timestamp(86_400_000_005),
                text("xyz"),
            ],
            vec![some(date(7)), some(date(7)), timestamp(0), text("Z_2")],
        ],
        16,
    );
    let batch = &t.batches[0];
    let program = Program::default();
    for op in [
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
    ] {
        let row = RowExpr::Prim {
            op: op.clone(),
            args: vec![RowExpr::Col("d".into()), RowExpr::Col("other".into())],
        };
        let compiled = compile_core_row_expr(&row, &program);
        let out = eval_row_program(&compiled, batch, &Host).expect("comparison");
        assert!(matches!(out, RegVal::Bool(_)));
        for r in 0..3 {
            let values = [batch.cols[0].get_val(r), batch.cols[1].get_val(r)];
            let PrimResult::Ok(expected) = eval_prim_op(&op, &values) else {
                return Err("oracle value".to_owned());
            };
            assert_value(out.get_val(r), expected);
        }
    }
    let coalesce = RowExpr::Coalesce {
        opt_expr: Box::new(RowExpr::Col("d".into())),
        default_expr: Box::new(RowExpr::Lit(Literal::Date(BigInt::from(42i64)))),
    };
    let out = eval_row_program(&compile_core_row_expr(&coalesce, &program), batch, &Host)
        .expect("coalesce");
    assert!(matches!(out, RegVal::Date(_)));
    assert_value(out.get_val(1), date(42));

    let program = ExecProgram::default();
    let trunc = ExecPrimOp::DateTruncUnit("day".into());
    let expr = ExecRowExpr::Prim {
        op: trunc.clone(),
        args: vec![ExecRowExpr::Col("ts".into())],
    };
    let out =
        eval_row_program(&compile_exec_row_expr(&expr, &program), batch, &Host).expect("truncate");
    assert!(matches!(out, RegVal::Timestamp(_)));
    for row in 0..3 {
        assert_value(
            out.get_val(row),
            eval_scalar_exec_prim(&trunc, &[batch.cols[2].get_val(row)], row).expect("scalar"),
        );
    }
    let op = ExecPrimOp::RegexMatch;
    let pat = r"^[A-Z][\w]+\d$";
    let expr = ExecRowExpr::Prim {
        op: op.clone(),
        args: vec![
            ExecRowExpr::Col("name".into()),
            ExecRowExpr::Lit(Literal::Text(pat.into())),
        ],
    };
    let compiled = compile_exec_row_expr(&expr, &program);
    let cloned = compiled.clone();
    let cached = |instr: &RowInstr| match instr {
        RowInstr::Regex { regex: Ok(re), .. } => Ok(Arc::clone(re)),
        other => Err(format!("missing compiled regex: {other:?}")),
    };
    assert!(Arc::ptr_eq(
        &cached(compiled.instrs.last().expect("instruction"))?,
        &cached(cloned.instrs.last().expect("instruction"))?
    ));
    for rp in [&compiled, &cloned] {
        let out = eval_row_program(rp, batch, &Host).expect("matches");
        for row in 0..3 {
            let args = [batch.cols[3].get_val(row), text(pat)];
            assert_value(
                out.get_val(row),
                eval_scalar_exec_prim(&op, &args, row).expect("scalar"),
            );
        }
    }
    Ok(())
}

#[test]
fn top_n_keeps_stable_global_order_and_null_placement() {
    let cfg = config(VmMode::CoreV01, 37);
    let rows = (0..2049)
        .map(|i| {
            vec![
                int(i),
                if i % 7 == 0 {
                    Val::OptNone
                } else {
                    some(int(i % 17))
                },
                some(int(i % 3)),
            ]
        })
        .collect();
    let t = table(
        vec![
            col("id", ScalarTy::Int),
            col("key", opt(ScalarTy::Int)),
            col("key2", opt(ScalarTy::Int)),
        ],
        rows,
        23,
    );
    for dir in [SortDir::Asc, SortDir::Desc] {
        let keys = [("key".into(), dir), ("key2".into(), SortDir::Desc)];
        let sorted = op_sort(t.clone(), &keys, &cfg);
        for n in [0, 1, 37, 89, 2048, 2049, usize::MAX] {
            let top = op_sort_limit(t.clone(), &keys, n, &cfg);
            assert_eq!(top.cols, sorted.cols);
            assert_rows(
                top.collect_rows_limited(2050),
                sorted.collect_rows_limited(n),
            );
        }
        assert_value(
            sorted.first_row_cells().expect("first")[1].clone(),
            if dir == SortDir::Asc {
                Val::OptNone
            } else {
                some(int(16))
            },
        );
    }
}

#[test]
fn window_prefix_and_rolling_mean_on_ten_thousand_rows() {
    let cfg = config(VmMode::CoreV01, 128);
    let t = table(
        vec![col("x", opt(ScalarTy::Int))],
        (0..10_000)
            .map(|i| {
                vec![if i % 2 == 0 {
                    some(int(2))
                } else {
                    Val::OptNone
                }]
            })
            .collect(),
        97,
    );
    let items = [
        WindowItem {
            name: "s".into(),
            win_fn: WindowFn::RunningSum { col: "x".into() },
            over: vec![],
            order: vec![],
        },
        WindowItem {
            name: "m".into(),
            win_fn: WindowFn::RollingMean {
                col: "x".into(),
                window_size: BigInt::from(5_000i64),
            },
            over: vec![],
            order: vec![],
        },
        WindowItem {
            name: "prev".into(),
            win_fn: WindowFn::Lag {
                col: "x".into(),
                offset: BigInt::from(1i64),
            },
            over: vec![],
            order: vec![],
        },
    ];
    let start = Instant::now();
    let out = op_window(t, &items, None, &cfg)
        .expect("window")
        .into_table_val();
    assert!(start.elapsed() < Duration::from_secs(3));
    assert_eq!(out.rows.len(), 10_000);
    for (i, row) in out.rows.iter().enumerate() {
        assert_value(row.cells[1].clone(), int((i as i64 / 2 + 1) * 2));
        assert_value(
            row.cells[2].clone(),
            some(Val::Float(dana::core::Float64::from_f64(2.0))),
        );
        assert_value(
            row.cells[3].clone(),
            if i % 2 != 0 {
                some(int(2))
            } else {
                Val::OptNone
            },
        );
    }
}

#[test]
fn smaller_left_join_keeps_left_and_right_match_order() {
    for mode in [VmMode::CoreV01, VmMode::ExecSurface] {
        let cfg = config(mode, 2);
        let l = table(
            vec![col("k", ScalarTy::Int)],
            vec![vec![int(2)], vec![int(8)], vec![int(1)]],
            2,
        );
        let r = table(
            vec![col("k", ScalarTy::Int), col("label", ScalarTy::Text)],
            vec![
                vec![int(1), text("a")],
                vec![int(2), text("b")],
                vec![int(3), text("c")],
                vec![int(4), text("d")],
                vec![int(5), text("e")],
            ],
            2,
        );
        let on = JoinOn::SameKeys(vec!["k".into()]);
        for (kind, expected) in [
            (
                JoinKind::InnerOne,
                vec![vec![int(2), text("b")], vec![int(1), text("a")]],
            ),
            (
                JoinKind::InnerMany,
                vec![vec![int(2), text("b")], vec![int(1), text("a")]],
            ),
            (
                JoinKind::LeftManyToOne,
                vec![
                    vec![int(2), some(text("b"))],
                    vec![int(8), Val::OptNone],
                    vec![int(1), some(text("a"))],
                ],
            ),
            (JoinKind::Semi, vec![vec![int(2)], vec![int(1)]]),
            (JoinKind::Anti, vec![vec![int(8)]]),
        ] {
            let out = op_hash_join(kind, &l, &r, &on, &None, &TagSet::empty(), &cfg).expect("join");
            assert_rows(out.collect_rows_limited(5), expected);
        }
    }
}

#[test]
fn columnar_shuffle_pseudonymize_and_suppression() -> Result<(), String> {
    let cfg = config(VmMode::CoreV01, 2);
    let mut key = col("k", ScalarTy::Int);
    key.agg_kind = AggKind::GroupKey;
    let mut count = col("n", ScalarTy::Int);
    count.agg_kind = AggKind::Blending;
    let t = table(
        vec![key, count],
        vec![
            vec![int(3), int(2)],
            vec![int(2), int(4)],
            vec![int(1), int(7)],
        ],
        2,
    );
    let mut expected = t.collect_rows_limited(10);
    fisher_yates_shuffle(&mut expected, 19);
    assert_rows(
        op_shuffle(t.clone(), 19, &cfg).collect_rows_limited(10),
        expected,
    );

    let mut summaries = t.clone();
    summaries.batches[0].group_meta = Some(vec![
        GroupMeta {
            row_count: 2,
            distinct_count: Some(2),
        },
        GroupMeta {
            row_count: 4,
            distinct_count: Some(4),
        },
    ]);
    summaries.batches[1].group_meta = Some(vec![GroupMeta {
        row_count: 7,
        distinct_count: Some(7),
    }]);
    let out = op_suppress_small_groups(
        summaries.clone(),
        &BigInt::from(3i64),
        &None,
        SuppressMode::MaskComplementary,
        &TagSet::empty(),
        &cfg,
    );
    assert_rows(
        out.collect_rows_limited(10),
        vec![
            vec![int(3), Val::OptNone],
            vec![int(2), Val::OptNone],
            vec![int(1), some(int(7))],
        ],
    );
    let ColumnData::Int(masked) = &out.batches[0].cols[1].data else {
        return Err("masked integer layout".to_owned());
    };
    assert_eq!(&masked[..], &[0, 0]);
    let mut nested = summaries.clone();
    nested.cols[0].ty = opt(opt(ScalarTy::Int));
    for batch in &mut nested.batches {
        let keys: Vec<_> = batch.cols[0]
            .to_vals()
            .into_iter()
            .map(|key| some(some(key)))
            .collect();
        batch.cols[0] = Column::from_vals(nested.cols[0].clone(), &keys);
    }
    let nested = op_suppress_small_groups(
        nested,
        &BigInt::from(3i64),
        &None,
        SuppressMode::MaskComplementary,
        &TagSet::empty(),
        &cfg,
    );
    assert_rows(
        nested.collect_rows_limited(3),
        vec![
            vec![some(some(int(3))), Val::OptNone],
            vec![some(some(int(2))), Val::OptNone],
            vec![some(some(int(1))), some(int(7))],
        ],
    );
    let dropped = op_suppress_small_groups(
        summaries,
        &BigInt::from(3i64),
        &None,
        SuppressMode::Drop,
        &TagSet::empty(),
        &cfg,
    );
    assert_eq!(dropped.total_rows(), 2);

    let mut sensitive = col("cohort", ScalarTy::Text);
    sensitive.tags = TagSet::of_list(vec!["pii".into(), "ferpa".into()]);
    let cells = table(
        vec![sensitive, col("id", opt(ScalarTy::Int))],
        vec![
            vec![text("large"), some(int(1))],
            vec![text("tiny"), some(int(2))],
            vec![text("large"), some(int(3))],
            vec![text("large"), Val::OptNone],
        ],
        2,
    );
    let retained = op_suppress_small_cells(
        cells.clone(),
        &["cohort".to_string()],
        &BigInt::from(2i64),
        Some("id"),
        &TagSet::empty(),
        &cfg,
    )
    .expect("suppress");
    assert_eq!(retained.total_rows(), 3);
    assert!(retained.cols[0].tags.elems().iter().any(|tag| tag == "pii"));
    for mode in [VmMode::CoreV01, VmMode::ExecSurface] {
        let key = "v7:shared-secret";
        let out = op_pseudonymize(
            cells.clone(),
            "id",
            key,
            None,
            &[],
            &TagSet::empty(),
            &config(mode, 2),
        )
        .expect("pseudonymize");
        for (before, after) in cells
            .collect_rows_limited(10)
            .iter()
            .zip(out.collect_rows_limited(10))
        {
            let reference = if mode == VmMode::CoreV01 {
                pseudonymize_token(key, &before[1])
            } else {
                hmac_sha256_pseudonym_versioned(key.as_bytes(), &before[1], None)
            };
            assert!(val_eq(&after[1], &Val::Text(reference)));
        }
    }
    Ok(())
}

#[test]
fn float_windows_preserve_oracle_addition_order() {
    use dana::core::Float64;
    use dana::oracle::value::float_order_key;
    let float = |x| Val::Float(Float64::from_f64(x));
    let values = [
        Some(-0.0),
        Some(0.25),
        None,
        Some(0.5),
        Some(1e16),
        Some(1.0),
        Some(-1e16),
        None,
        Some(f64::INFINITY),
        Some(f64::NEG_INFINITY),
        Some(0.125),
    ];
    let t = table(
        vec![col("x", opt(ScalarTy::Float))],
        values
            .iter()
            .map(|x| vec![x.map_or(Val::OptNone, |v| some(float(v)))])
            .collect(),
        3,
    );
    let items = [
        WindowItem {
            name: "s".into(),
            win_fn: WindowFn::RunningSum { col: "x".into() },
            over: vec![],
            order: vec![],
        },
        WindowItem {
            name: "m".into(),
            win_fn: WindowFn::RollingMean {
                col: "x".into(),
                window_size: BigInt::from(4i64),
            },
            over: vec![],
            order: vec![],
        },
    ];
    let out = op_window(t, &items, None, &config(VmMode::CoreV01, 3))
        .expect("float window")
        .into_table_val();
    for (pos, row) in out.rows.iter().enumerate() {
        let mut prefix: Vec<_> = values[..=pos].iter().flatten().copied().collect();
        prefix.sort_by_key(|&x| float_order_key(Float64::from_f64(x)));
        assert_value(
            row.cells[1].clone(),
            float(prefix.iter().fold(0.0, |a, x| a + x)),
        );
        let mut count = 0;
        let total = values[(pos + 1).saturating_sub(4)..=pos]
            .iter()
            .flatten()
            .fold(0.0, |a, x| {
                count += 1;
                a + x
            });
        assert_value(
            row.cells[2].clone(),
            if count == 0 {
                Val::OptNone
            } else {
                some(float(total / f64::from(count)))
            },
        );
    }
}

#[test]
fn swapped_many_join_preserves_matches_and_cardinality_checks() {
    for mode in [VmMode::CoreV01, VmMode::ExecSurface] {
        let cfg = config(mode, 2);
        let left = table(
            vec![col("k", ScalarTy::Int)],
            vec![vec![int(4)], vec![int(5)]],
            2,
        );
        let right = table(
            vec![col("k", ScalarTy::Int), col("payload", ScalarTy::Text)],
            vec![
                vec![int(4), text("first")],
                vec![int(5), text("middle")],
                vec![int(4), text("last")],
            ],
            2,
        );
        let on = JoinOn::SameKeys(vec!["k".into()]);
        let out = op_hash_join(
            JoinKind::InnerMany,
            &left,
            &right,
            &on,
            &None,
            &TagSet::empty(),
            &cfg,
        )
        .expect("many matches");
        assert_rows(
            out.collect_rows_limited(4),
            vec![
                vec![int(4), text("first")],
                vec![int(4), text("last")],
                vec![int(5), text("middle")],
            ],
        );
        let stopped = op_hash_join(
            JoinKind::InnerManyToOne,
            &left,
            &right,
            &on,
            &None,
            &TagSet::empty(),
            &cfg,
        );
        assert!(matches!(stopped, Err(dana::vm::ops::OpErr::Stopped(_))));
    }
}
