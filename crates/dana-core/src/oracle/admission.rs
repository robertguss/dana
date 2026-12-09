#![forbid(unsafe_code)]
use super::{plan::*, scalar::eval_expr};
use crate::ir::*;
use std::collections::BTreeSet;

fn classify(s: &Source, r: Record) -> Parsed<std::result::Result<Vec<Value>, (String, Code)>> {
    let v = match r {
        Record::Invalid(n, k) => {
            if !n.is_empty() && !s.columns.iter().any(|c| c.name == n) {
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
    if v.len() != s.columns.len() {
        return Ok(Err((String::new(), Code::Shape)));
    }
    for (c, x) in s.columns.iter().zip(&v) {
        if c.ty != x.0 || !x.valid() {
            return Ok(Err((c.name.clone(), Code::Decode)));
        }
    }
    for c in &s.columns {
        if let Some(e) = &c.predicate
            && eval_expr(e, &s.ty.1.fields, &v)?.1 != Payload::Bool(true)
        {
            return Ok(Err((c.name.clone(), Code::Constraint)));
        }
    }
    Ok(Ok(v))
}

pub fn admit(s: &Source, records: impl Iterator<Item = Record>) -> Parsed<[Rows; 2]> {
    let db = matches!(s.ty.0, Adapter::Db(..));
    let mut ok = vec![];
    let mut bad = vec![];
    let keys = s
        .keys
        .iter()
        .map(|k| indices(&s.ty.1, k))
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
                let text = |s| Value(ScalarTy::required(Base::Text), Payload::Text(s));
                bad.push(vec![
                    Value(
                        ScalarTy::required(Base::Int),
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
            .unwrap_or_else(|| (0..s.columns.len()).collect())
            .into_iter()
            .map(|j| (j, false))
            .collect::<Vec<_>>();
        ok.sort_by(|a, b| row_order(a, b, &idx))
    }
    Ok([ok, bad])
}
