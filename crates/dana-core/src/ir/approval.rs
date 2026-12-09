#![forbid(unsafe_code)]
use super::{expr::annotate, sha256::sha256, *};

fn expressions(op: &mut Op) -> Vec<&mut Expr> {
    match op {
        Op::Where(_, e) => vec![e],
        Op::Derive(_, xs) => xs.iter_mut().map(|p| &mut p.1).collect(),
        Op::Summarize(_, _, xs) => xs
            .iter_mut()
            .filter_map(|(_, a)| match a {
                Agg::Count => None,
                Agg::CountDistinct(e)
                | Agg::CountIf(e)
                | Agg::Sum(e)
                | Agg::Min(e)
                | Agg::Max(e)
                | Agg::Mean(e)
                | Agg::Variance(e)
                | Agg::Stddev(e)
                | Agg::Median(e)
                | Agg::Percentile(e, _) => Some(e),
            })
            .collect(),
        Op::Window(_, _, _, xs) => xs
            .iter_mut()
            .filter_map(|(_, w)| match w {
                Win::Lag(e) | Win::Lead(e) | Win::RunningSum(e) | Win::RollingMean(e, _) => Some(e),
                _ => None,
            })
            .collect(),
        _ => vec![],
    }
}
pub fn pre_clearance(program: &Program) -> Parsed<Program> {
    check::check_header(program, None)?;
    for (i, s) in program.sources.iter().enumerate() {
        source::source(program, i, s, None).map_err(check::CheckErr::code)?
    }
    let mut p = program.clone();
    for i in 0..p.plans.len() {
        let (prev, current) = p.plans.split_at_mut(i);
        let op = &mut current[0].1;
        if let Some(&j) = op.parents().first() {
            let fields = &prev.get(j).ok_or(Code::Invalid)?.0.fields;
            for e in expressions(op) {
                annotate(e, fields)?
            }
        }
        p.plans[i].0 = plan::infer(&p, i, &p.plans[i].1)?;
    }
    for s in &mut p.sinks {
        s.ty.1 = p.plans.get(s.plan).ok_or(Code::Invalid)?.0.clone();
    }
    for s in &p.sinks {
        integrity::check_sink_shape(&p, s).map_err(check::CheckErr::code)?;
    }
    check::check_tests(&p).map_err(|(_, err)| err.code())?;
    Ok(p)
}
pub fn approval_digest(program: &Program) -> Parsed<Digest> {
    Ok(sha256(&encode(&pre_clearance(program)?)))
}
