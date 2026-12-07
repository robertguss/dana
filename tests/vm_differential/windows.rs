#![forbid(unsafe_code)]

use dana::ir::*;
use dana::vm::{
    batch::{BatchBuilder, batches_to_rows},
    rel::eval_window,
};
use std::time::Instant;

#[test]
fn rank_and_running_sum_over_sixteen_thousand_rows() -> Parsed<()> {
    let ty = ScalarTy(Base::Int, false);
    let label = Label(Vec::new(), Trust::Trusted);
    let field = |name: &str| {
        Field(
            name.into(),
            ty,
            label.clone(),
            ColGrain(Risk::Current, Vec::new()),
            Gen::Raw,
        )
    };
    let window_fields = [field("rank"), field("total")];
    let input = TableTy(
        vec![field("id")],
        label.clone(),
        label.clone(),
        Grain(vec![], false),
        label,
    );
    let mut output = input.clone();
    output.0.extend(window_fields);
    let mut builder = BatchBuilder::new(vec![ty], 16_000);
    for i in 0..16_000_i64 {
        builder.push_payloads(&[Payload::Int(i / 2)]);
    }
    let batches = [builder.flush().ok_or(Code::Invalid)?];
    let id = dana::frontend::types::make_expr(ty, Term::Field("id".into()));
    let started = Instant::now();
    let result = eval_window(
        &batches,
        &input,
        &output,
        &[],
        &[Order::Asc("id".into())],
        &[
            ("rank".into(), Win::Rank),
            ("total".into(), Win::RunningSum(id)),
        ],
        1024,
    )?;
    eprintln!("16,000-row rank and running_sum: {:?}", started.elapsed());
    let rows = batches_to_rows(&result);
    assert_eq!(rows.len(), 16_000);
    let mut total = 0;
    for (i, row) in rows.iter().enumerate() {
        let i = i64::try_from(i).map_err(|_| Code::Arithmetic)?;
        total += i / 2;
        assert_eq!(row[1].1, Payload::Int(i / 2 * 2 + 1));
        assert_eq!(row[2].1, Payload::Int(total));
    }
    Ok(())
}
