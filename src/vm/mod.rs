#![forbid(unsafe_code)]

pub mod agg;
pub mod batch;
pub mod expr;
mod live;
pub mod optimize;
mod plan_exec;
pub mod rel;
pub mod stream;
mod window_sum;

use crate::ir::check::*;
use crate::ir::fixtures::reachable;
use crate::ir::*;
use crate::oracle::{admission, pagination, scalar::eval_expr};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
pub use crate::vm::live::execute_live_program;
pub use crate::vm::plan_exec::{LiveHost, LiveSinkWriter, SourceCallbacks, sanitize_formula};
pub use crate::vm::stream::VmError;

fn run_vm_fixture(
    p: &Program,
    c: &Context,
    test: &Test,
    env: Environment,
    events: &mut Vec<RequestEvent>,
    outcome: &mut Label,
    batch_size: usize,
) -> Parsed<()> {
    let needed = reachable(p, test);
    let mut source_batches: Vec<[Vec<ColumnBatch>; 2]> = vec![[Vec::new(), Vec::new()]; p.1.len()];
    let mut supplied = env.0.into_iter();
    for (i, s) in p.1.iter().enumerate() {
        let Some(fake) = test
            .1
            .iter()
            .find(|f| matches!(f, Fake::Rows(j, _) | Fake::Pages(j, _) if *j == i))
        else {
            continue;
        };
        *outcome = outcome.join(&s.1.1.4);
        let [ok_rows, bad_rows] = match (fake, supplied.next()) {
            (Fake::Rows(_, rows), Some(Input::RowsInput(j, records))) if i == j => {
                let expected = fixture_table(rows, &s.1.1)?
                    .into_iter()
                    .map(Record::Row)
                    .collect::<Vec<_>>();
                require(expected == records)?;
                admission::admit(s, records.into_iter())?
            }
            (Fake::Pages(_, raw), Some(Input::PagesInput(j, pages))) if i == j => {
                require(raw.len() == pages.len())?;
                let Adapter::Https(h, path, _, mode, _) = &s.1.0 else {
                    return Err(Code::Invalid);
                };
                pagination::paginate(
                    i,
                    h,
                    path,
                    mode,
                    https_keys(c, &s.1.0, &s.1.1.4)?,
                    pages.iter().map(|p| &p.1),
                    events,
                )?;
                admission::admit(s, pages.into_iter().flat_map(|p| p.0))?
            }
            _ => return Err(Code::Invalid),
        };
        source_batches[i][0] = ColumnBatch::from_rows(&s.1.1.0, &ok_rows, batch_size);
        if let Some(bad_ty) = &s.1.2 {
            source_batches[i][1] = ColumnBatch::from_rows(&bad_ty.0, &bad_rows, batch_size);
        }
    }
    require(
        supplied.next().is_none() && env.1.iter().all(|(_, n, v)| v.iter().copied().eq(0..*n)),
    )?;

    let eval_res = plan_exec::eval_program_in_memory(
        p,
        &source_batches,
        plan_exec::EvalOpts {
            perms: &env.1,
            macs: &env.2,
            reachable_filter: Some(&needed),
            is_test_mode: true,
            batch_size,
        },
        outcome,
    )?;
    let step_batches = eval_res.steps;

    for a in &test.2 {
        let passed = match a {
            Assertion::Assert(e) => {
                *outcome = outcome.join(&e.2).join(&e.1);
                eval_expr(e, &[], &[])?.1 == Payload::Bool(true)
            }
            Assertion::Equal(j, rows) => {
                let t = &p.2[*j].0;
                *outcome = outcome.join(&t.all());
                batch::batches_to_rows(&step_batches[*j]) == fixture_table(rows, t)?
            }
        };
        if !passed {
            return Err(Code::Assertion);
        }
    }
    Ok(())
}

fn fixture_table(rows: &[Vec<Expr>], t: &TableTy) -> Parsed<Vec<Vec<Value>>> {
    rows.iter()
        .map(|r| {
            r.iter()
                .zip(&t.0)
                .map(|(e, f)| Ok(Value(f.1, eval_expr(e, &[], &[])?.1)))
                .collect()
        })
        .collect()
}

pub fn eval(req: Request, events: &mut Vec<RequestEvent>) -> Result {
    eval_with_batch_size(req, events, DEFAULT_BATCH_SIZE)
}

pub fn eval_with_batch_size(
    Request(p, c, env, tests): Request,
    events: &mut Vec<RequestEvent>,
    batch_size: usize,
) -> Result {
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

    let mut source_batches: Vec<[Vec<ColumnBatch>; 2]> = Vec::with_capacity(p.1.len());
    let mut failure = None;
    let mut outcome = bottom();

    for (i, (s, input)) in p.1.iter().zip(env.0).enumerate() {
        outcome = outcome.join(&s.1.1.4);
        let admitted = match (&s.1.0, input) {
            (Adapter::Https(h, path, _, mode, _), Input::PagesInput(_, pages)) => {
                let keys = match https_keys(&c, &s.1.0, &s.1.1.4) {
                    Ok(k) => k,
                    Err(e) => return Result::Error(e, bottom()),
                };
                pagination::paginate(i, h, path, mode, keys, pages.iter().map(|p| &p.1), events)
                    .and_then(|()| admission::admit(s, pages.into_iter().flat_map(|p| p.0)))
            }
            (Adapter::Db(..) | Adapter::File(_), Input::RowsInput(_, records)) => {
                admission::admit(s, records.into_iter())
            }
            _ => return Result::Error(Code::Invalid, bottom()),
        };
        match admitted {
            Ok([ok_rows, bad_rows]) => {
                let ok_b = ColumnBatch::from_rows(&s.1.1.0, &ok_rows, batch_size);
                let bad_b = match &s.1.2 {
                    Some(bt) => ColumnBatch::from_rows(&bt.0, &bad_rows, batch_size),
                    None => Vec::new(),
                };
                source_batches.push([ok_b, bad_b]);
            }
            Err(e) => {
                failure.get_or_insert_with(|| Result::Error(e, outcome.clone()));
                source_batches.push([Vec::new(), Vec::new()]);
            }
        }
    }

    let test_results: Vec<(Label, Parsed<()>)> =
        p.4.iter()
            .zip(tests)
            .map(|(t, env)| {
                let mut label = bottom();
                let result = run_vm_fixture(&p, &c, t, env, events, &mut label, batch_size);
                (label, result)
            })
            .collect();

    if let Some(e) = failure {
        return e;
    }

    let eval_res = plan_exec::eval_program_in_memory(
        &p,
        &source_batches,
        plan_exec::EvalOpts {
            perms: &env.1,
            macs: &env.2,
            reachable_filter: None,
            is_test_mode: false,
            batch_size,
        },
        &mut outcome,
    );

    let res = match eval_res {
        Ok(res) => res,
        Err(code) => return Result::Error(code, outcome),
    };

    let bags: Vec<Bag> = res
        .steps
        .into_iter()
        .enumerate()
        .map(|(i, bs)| (i, batch::batches_to_rows(&bs)))
        .collect();
    let intents: Vec<Intent> = res
        .intents
        .into_iter()
        .enumerate()
        .map(|(i, rows)| Intent(i, rows))
        .collect();

    for (label, result) in test_results {
        outcome = outcome.join(&label);
        if let Err(code) = result {
            return Result::Error(code, outcome);
        }
    }

    Result::Ok(bags, events.clone(), intents, vec![true; p.4.len()])
}
