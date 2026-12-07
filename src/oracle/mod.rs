#![forbid(unsafe_code)]
pub mod plan;
use crate::ir::{check::*, *};

pub mod admission;
use admission::admit;
pub fn eval(Request(p, c, env, tests): Request) -> Result {
    if let Err(code) = check(&p, Some(&c)) {
        return Result::Error(code, bottom());
    }
    if env.0.len() != p.1.len() || tests.len() != p.4.len() {
        return Result::Error(Code::Invalid, bottom());
    }
    for (i, Input::RowsInput(index, _)) in env.0.iter().enumerate() {
        if *index != i {
            return Result::Error(Code::Invalid, bottom());
        }
    }
    let mut inputs = vec![];
    let mut failure = None;
    let mut outcome = bottom();
    for (s, Input::RowsInput(_, records)) in p.1.iter().zip(env.0) {
        outcome = outcome.join(&s.1.1.4);
        let rows = admit(s, records.into_iter());
        match rows {
            Ok(v) => inputs.push(v),
            Err(e) => {
                failure.get_or_insert_with(|| Result::Error(e, outcome.clone()));
            }
        }
    }
    let test_results =
        p.4.iter()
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
    for (i, Plan(t, _)) in p.2.iter().enumerate() {
        outcome = outcome.join(&t.4);
        match plan::evaluate(&p, i, &inputs, &bags, &env.1, &env.2) {
            Ok(rows) => bags.push((i, rows)),
            Err(code) => return Result::Error(code, outcome),
        }
    }
    let mut intents = vec![];
    for (i, s) in p.3.iter().enumerate() {
        if matches!(s.1.0, Destination::DbUpsert(..)) {
            outcome = outcome.join(&s.1.1.all())
        }
        match sink::intent(i, s, &bags[s.2].1) {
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
    Result::Ok(bags, intents, vec![true; p.4.len()])
}

pub fn eval_tests(p: &Program, c: &Context, tests: Vec<Environment>) -> Result {
    if let Err(code) = check(p, Some(c)) {
        return Result::Error(code, bottom());
    }
    if tests.len() != p.4.len() {
        return Result::Error(Code::Invalid, bottom());
    }
    let mut outcome = bottom();
    for (t, env) in p.4.iter().zip(tests) {
        let mut label = bottom();
        let res = fixtures::run(p, t, env, &mut label);
        outcome = outcome.join(&label);
        if let Err(code) = res {
            return Result::Error(code, outcome);
        }
    }
    Result::Ok(vec![], vec![], vec![true; p.4.len()])
}

pub mod aggregate;
mod fixtures;
pub mod observer;
pub mod reshape;
pub mod scalar;
mod sink;
pub mod suppress;
