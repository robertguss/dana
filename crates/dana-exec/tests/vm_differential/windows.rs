#![forbid(unsafe_code)]

use dana_core::ir::*;
use dana_exec::vm::{
    batch::{BatchBuilder, batches_to_rows},
    budget::{BatchLimits, VmMemoryBudget},
    rel::eval_window,
};
use std::time::Instant;

#[test]
fn rank_and_running_sum_over_sixteen_thousand_rows() -> Parsed<()> {
    let ty = ScalarTy::required(Base::Int);
    let label = Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    };
    let field = |name: &str| Field {
        name: name.into(),
        ty,
        label: label.clone(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: Vec::new(),
        },
        generation: Gen::Raw,
    };
    let window_fields = [field("rank"), field("total")];
    let input = TableTy {
        fields: vec![field("id")],
        membership: label.clone(),
        order: label.clone(),
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        outcome: label,
    };
    let mut output = input.clone();
    output.fields.extend(window_fields);
    let mut builder = BatchBuilder::new(vec![ty], 16_000);
    for i in 0..16_000_i64 {
        builder.push_payloads(&[Payload::Int(i / 2)]);
    }
    let batches = [builder.flush().ok_or(Code::Invalid)?];
    let id = dana_core::frontend::types::make_expr(ty, Term::Field("id".into()));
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
        BatchLimits::new(1024, &VmMemoryBudget::default()),
    )
    .map_err(|e| e.into_code())?;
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
