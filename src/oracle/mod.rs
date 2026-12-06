#![forbid(unsafe_code)]
pub mod pagination;
pub mod plan;
use crate::ir::{check::*, *};

pub mod admission;
use admission::admit;
pub fn eval(Request(p, c, env, tests): Request, events: &mut Vec<RequestEvent>) -> Result {
    events.clear();
    if let Err(code) = check(&p, Some(&c)) {
        return Result::Error(code, bottom());
    }
    if env.0.len() != p.1.len() || tests.len() != p.4.len() {
        return Result::Error(Code::Invalid, bottom());
    }
    for (i, (s, input)) in p.1.iter().zip(&env.0).enumerate() {
        let index = match (&s.1.0, input) {
            (Adapter::Https(..), Input::PagesInput(j, _))
            | (Adapter::Db(..) | Adapter::File(_), Input::RowsInput(j, _)) => *j,
            _ => return Result::Error(Code::Invalid, bottom()),
        };
        if index != i {
            return Result::Error(Code::Invalid, bottom());
        }
    }
    let mut inputs = vec![];
    let mut failure = None;
    let mut outcome = bottom();
    for (i, (s, input)) in p.1.iter().zip(env.0).enumerate() {
        outcome = outcome.join(&s.1.1.4);
        let rows = match (&s.1.0, input) {
            (Adapter::Https(h, path, _, mode, _), Input::PagesInput(_, pages)) => {
                let keys = match https_keys(&c, &s.1.0, &s.1.1.4) {
                    Ok(k) => k,
                    Err(e) => return Result::Error(e, bottom()),
                };
                pagination::paginate(i, h, path, mode, keys, pages.iter().map(|p| &p.1), events)
                    .and_then(|()| admit(s, pages.into_iter().flat_map(|p| p.0)))
            }
            (Adapter::Db(..) | Adapter::File(_), Input::RowsInput(_, records)) => {
                admit(s, records.into_iter())
            }
            _ => return Result::Error(Code::Invalid, bottom()),
        };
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
                let result = fixtures::run(&p, &c, t, env, events, &mut label);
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
    Result::Ok(bags, events.clone(), intents, vec![true; p.4.len()])
}

pub fn eval_tests(
    p: &Program,
    c: &Context,
    tests: Vec<Environment>,
    events: &mut Vec<RequestEvent>,
) -> Result {
    events.clear();
    if let Err(code) = check(p, Some(c)) {
        return Result::Error(code, bottom());
    }
    if tests.len() != p.4.len() {
        return Result::Error(Code::Invalid, bottom());
    }
    let mut outcome = bottom();
    for (t, env) in p.4.iter().zip(tests) {
        let mut label = bottom();
        let res = fixtures::run(p, c, t, env, events, &mut label);
        outcome = outcome.join(&label);
        if let Err(code) = res {
            return Result::Error(code, outcome);
        }
    }
    Result::Ok(vec![], events.clone(), vec![], vec![true; p.4.len()])
}

pub mod aggregate;
mod fixtures;
pub mod observer;
pub mod reshape;
pub mod scalar;
mod sink;
pub mod suppress;
