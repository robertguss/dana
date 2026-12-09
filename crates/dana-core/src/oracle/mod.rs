#![forbid(unsafe_code)]
pub mod plan;
use crate::ir::{check::*, *};

pub mod admission;
use admission::admit;
pub fn eval(
    Request {
        program: p,
        context: c,
        live: env,
        tests,
    }: Request,
) -> Result {
    if let Err(code) = check(&p, Some(&c)) {
        return Result::Error(code, bottom());
    }
    if env.inputs.len() != p.sources.len() || tests.len() != p.tests.len() {
        return Result::Error(Code::Invalid, bottom());
    }
    for (i, Input::RowsInput(index, _)) in env.inputs.iter().enumerate() {
        if *index != i {
            return Result::Error(Code::Invalid, bottom());
        }
    }
    let mut inputs = vec![];
    let mut failure = None;
    let mut outcome = bottom();
    for (s, Input::RowsInput(_, records)) in p.sources.iter().zip(env.inputs) {
        outcome = outcome.join(&s.ty.1.outcome);
        let rows = admit(s, records.into_iter());
        match rows {
            Ok(v) => inputs.push(v),
            Err(e) => {
                failure.get_or_insert_with(|| Result::Error(e, outcome.clone()));
            }
        }
    }
    let test_results = p
        .tests
        .iter()
        .zip(tests)
        .map(|(t, env)| {
            let mut label = bottom();
            let result = fixtures::run(&p, t, env, &mut label);
            (label, result)
        })
        .collect::<Vec<_>>();
    if let Some(e) = failure {
        return e;
    }
    let mut bags = vec![];
    for (i, Plan(t, _)) in p.plans.iter().enumerate() {
        outcome = outcome.join(&t.outcome);
        match plan::evaluate(&p, i, &inputs, &bags, &env.permutations, &env.macs) {
            Ok(rows) => bags.push((i, rows)),
            Err(code) => return Result::Error(code, outcome),
        }
    }
    let mut intents = vec![];
    for (i, s) in p.sinks.iter().enumerate() {
        if matches!(s.ty.0, Destination::DbUpsert(..)) {
            outcome = outcome.join(&s.ty.1.all())
        }
        match sink::intent(i, s, &bags[s.plan].1) {
            Ok(v) => intents.push(v),
            Err(code) => return Result::Error(code, outcome),
        }
    }
    for (label, result) in test_results {
        outcome = outcome.join(&label);
        if let Err(code) = result {
            return Result::Error(code, outcome);
        }
    }
    Result::Ok(bags, intents, vec![true; p.tests.len()])
}

pub mod aggregate;
pub mod fixtures;
pub mod observer;
pub mod parse;
pub mod reshape;
pub mod scalar;
pub mod sink;
pub mod suppress;
