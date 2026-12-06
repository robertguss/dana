#![forbid(unsafe_code)]
use super::{plan::Rows, *};
use crate::ir::fixtures::reachable;
fn table(rows: &[Vec<Expr>], t: &TableTy) -> Parsed<Rows> {
    rows.iter()
        .map(|r| {
            r.iter()
                .zip(&t.0)
                .map(|(e, f)| Ok(Value(f.1, scalar::eval_expr(e, &[], &[])?.1)))
                .collect()
        })
        .collect()
}
pub fn run(
    p: &Program,
    c: &Context,
    test: &Test,
    env: Environment,
    events: &mut Vec<RequestEvent>,
    outcome: &mut Label,
) -> Parsed<()> {
    let needed = reachable(p, test);
    let mut inputs = vec![[vec![], vec![]]; p.1.len()];
    let mut supplied = env.0.into_iter();
    for (i, s) in p.1.iter().enumerate() {
        let Some(fake) = test
            .1
            .iter()
            .find(|f| matches!(f,Fake::Rows(j,_)|Fake::Pages(j,_) if *j==i))
        else {
            continue;
        };
        *outcome = outcome.join(&s.1.1.4);
        inputs[i] = match (fake, supplied.next()) {
            (Fake::Rows(_, rows), Some(Input::RowsInput(j, records))) if i == j => {
                let expected = table(rows, &s.1.1)?
                    .into_iter()
                    .map(Record::Row)
                    .collect::<Vec<_>>();
                require(expected == records)?;
                admit(s, records.into_iter())?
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
                admit(s, pages.into_iter().flat_map(|p| p.0))?
            }
            _ => return Err(Code::Invalid),
        };
    }
    require(
        supplied.next().is_none() && env.1.iter().all(|(_, n, v)| v.iter().copied().eq(0..*n)),
    )?;
    let mut bags: Vec<Bag> = vec![];
    for (i, Plan(t, op)) in p.2.iter().enumerate() {
        let rows = if !needed.contains(&i) {
            vec![]
        } else {
            *outcome = outcome.join(&t.4);
            if let Op::Shuffle(j) = op {
                bags[*j].1.clone()
            } else {
                plan::evaluate(p, i, &inputs, &bags, &env.1, &env.2)?
            }
        };
        bags.push((i, rows))
    }
    for (i, s) in p.3.iter().enumerate() {
        if needed.contains(&s.2) {
            *outcome = outcome.join(&s.1.1.all());
            sink::intent(i, s, &bags[s.2].1)?;
        }
    }
    for a in &test.2 {
        let passed = match a {
            Assertion::Assert(e) => {
                *outcome = outcome.join(&e.2).join(&e.1);
                scalar::eval_expr(e, &[], &[])?.1 == Payload::Bool(true)
            }
            Assertion::Equal(j, rows) => {
                let t = &p.2[*j].0;
                *outcome = outcome.join(&t.all());
                bags[*j].1 == table(rows, t)?
            }
        };
        if !passed {
            return Err(Code::Assertion);
        }
    }
    Ok(())
}
