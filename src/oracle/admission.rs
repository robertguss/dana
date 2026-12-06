#![forbid(unsafe_code)]
use super::{plan::*, scalar::eval_expr};
use crate::ir::*;
use std::collections::BTreeSet;

fn classify(s: &Source, r: Record) -> Parsed<std::result::Result<Vec<Value>, (String, Code)>> {
    let v = match r {
        Record::Invalid(n, k) => {
            if !n.is_empty() && !s.2.iter().any(|c| c.0 == n) {
                return Err(Code::Invalid);
            }
            return Ok(Err((
                n,
                match k.as_str() {
                    "shape" => Code::Shape,
                    "decode" => Code::Decode,
                    _ => return Err(Code::Invalid),
                },
            )));
        }
        Record::Row(v) => v,
    };
    if v.len() != s.2.len() {
        return Ok(Err((String::new(), Code::Shape)));
    }
    for (c, x) in s.2.iter().zip(&v) {
        if c.2 != x.0 || !x.valid() {
            return Ok(Err((c.0.clone(), Code::Decode)));
        }
    }
    for c in &s.2 {
        if let Some(e) = &c.6
            && eval_expr(e, &s.1.1.0, &v)?.1 != Payload::Bool(true)
        {
            return Ok(Err((c.0.clone(), Code::Constraint)));
        }
    }
    Ok(Ok(v))
}

pub fn admit(s: &Source, records: impl Iterator<Item = Record>) -> Parsed<[Rows; 2]> {
    let db = matches!(s.1.0, Adapter::Db(..));
    let mut ok = vec![];
    let mut bad = vec![];
    let keys =
        s.3.iter()
            .map(|k| indices(&s.1.1, k))
            .collect::<Parsed<Vec<_>>>()?;
    let mut seen = vec![BTreeSet::new(); keys.len()];
    for (i, r) in records.enumerate() {
        match classify(s, r)? {
            Ok(v) => {
                for (idx, set) in keys.iter().zip(&mut seen) {
                    if !set.insert(project(&v, idx)) {
                        return Err(Code::Duplicate);
                    }
                }
                ok.push(v)
            }
            Err((name, code)) => {
                if db {
                    return Err(code);
                }
                let text = |s| Value(ScalarTy(Base::Text, false), Payload::Text(s));
                bad.push(vec![
                    Value(
                        ScalarTy(Base::Int, false),
                        Payload::Int((i + 1).try_into().map_err(|_| Code::Arithmetic)?),
                    ),
                    text(name),
                    text(code.render()),
                ]);
            }
        }
    }
    if db {
        let idx = keys
            .first()
            .cloned()
            .unwrap_or_else(|| (0..s.2.len()).collect())
            .into_iter()
            .map(|j| (j, false))
            .collect::<Vec<_>>();
        ok.sort_by(|a, b| row_order(a, b, &idx))
    }
    Ok([ok, bad])
}
