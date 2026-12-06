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
    for (i, s) in program.1.iter().enumerate() {
        source::source(program, i, s, None)?
    }
    let mut p = program.clone();
    for i in 0..p.2.len() {
        let (prev, current) = p.2.split_at_mut(i);
        let op = &mut current[0].1;
        if let Some(&j) = op.parents().first() {
            let fields = &prev.get(j).ok_or(Code::Invalid)?.0.0;
            for e in expressions(op) {
                annotate(e, fields)?
            }
        }
        p.2[i].0 = plan::infer(&p, i, &p.2[i].1)?;
    }
    for s in &mut p.3 {
        s.1.1 = p.2.get(s.2).ok_or(Code::Invalid)?.0.clone();
    }
    for s in &p.3 {
        integrity::check_sink_shape(&p, s)?;
    }
    check::check_tests(&p)?;
    Ok(p)
}
pub fn approval_digest(program: &Program) -> Parsed<Digest> {
    Ok(sha256(&encode(&pre_clearance(program)?)))
}
