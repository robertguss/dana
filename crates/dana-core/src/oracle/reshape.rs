#![forbid(unsafe_code)]
use super::{aggregate::reduce, plan::*, scalar::eval_expr};
use crate::ir::*;
use std::collections::BTreeSet;

pub fn longer(t: &TableTy, cols: &[String], rows: &Rows) -> Parsed<Rows> {
    let idx = indices(t, cols)?;
    let keep = (0..t.fields.len())
        .filter(|i| !idx.contains(i))
        .collect::<Vec<_>>();
    let mut out = vec![];
    for r in rows {
        for (n, &i) in cols.iter().zip(&idx) {
            let mut v = project(r, &keep);
            v.push(Value(
                ScalarTy::required(Base::Text),
                Payload::Text(n.clone()),
            ));
            v.push(r[i].clone());
            out.push(v)
        }
    }
    Ok(out)
}
pub fn wider(t: &TableTy, name: &str, value: &str, cols: &[String], rows: &Rows) -> Parsed<Rows> {
    let (a, b) = (pos(t, name)?, pos(t, value)?);
    let keep = (0..t.fields.len())
        .filter(|i| *i != a && *i != b)
        .collect::<Vec<_>>();
    let mut out: Rows = vec![];
    let mut seen = BTreeSet::new();
    for r in rows {
        let Payload::Text(n) = &r[a].1 else {
            return Err(Code::Pivot);
        };
        let j = cols.iter().position(|c| c == n).ok_or(Code::Pivot)?;
        let mut key = project(r, &keep);
        let i = if let Some(i) = out.iter().position(|v| v[..keep.len()] == key) {
            i
        } else {
            key.extend(cols.iter().map(|_| {
                Value(
                    ScalarTy {
                        base: t.fields[b].ty.base,
                        nullable: true,
                    },
                    Payload::None,
                )
            }));
            out.push(key);
            out.len() - 1
        };
        if !seen.insert((i, j)) {
            return Err(Code::Pivot);
        }
        out[i][keep.len() + j].1 = r[b].1.clone()
    }
    Ok(out)
}
pub fn window(
    t: &TableTy,
    out: &TableTy,
    ns: &[String],
    orders: &[Order],
    wins: &[NamedWin],
    rows: &Rows,
) -> Parsed<Rows> {
    let keys = indices(t, ns)?;
    let order = orders
        .iter()
        .map(|o| Ok((pos(t, o.name())?, matches!(o, Order::Desc(_)))))
        .collect::<Parsed<Vec<_>>>()?;
    let args = rows
        .iter()
        .map(|r| {
            wins.iter()
                .map(|(_, w)| match w.arg() {
                    Some(e) => eval_expr(e, &t.fields, r).map(|v| v.1),
                    None => Ok(Payload::None),
                })
                .collect::<Parsed<Vec<_>>>()
        })
        .collect::<Parsed<Vec<_>>>()?;
    let mut result = rows.clone();
    for (i, r) in rows.iter().enumerate() {
        let key = project(r, &keys);
        let mut group = (0..rows.len())
            .filter(|&j| project(&rows[j], &keys) == key)
            .collect::<Vec<_>>();
        group.sort_by(|&a, &b| row_order(&rows[a], &rows[b], &order));
        let k = group.iter().position(|&j| j == i).ok_or(Code::Invalid)?;
        for (j, (_, w)) in wins.iter().enumerate() {
            let ty = out.fields[t.fields.len() + j].ty;
            let frame = |start| {
                group[start..=k]
                    .iter()
                    .map(|&idx| args[idx][j].clone())
                    .collect()
            };
            let value = match w {
                Win::RowNumber => Payload::Int((k + 1).try_into().map_err(|_| Code::Arithmetic)?),
                Win::Rank => {
                    let first = group
                        .iter()
                        .position(|&a| row_order(&rows[a], r, &order).is_eq())
                        .ok_or(Code::Invalid)?;
                    Payload::Int((first + 1).try_into().map_err(|_| Code::Arithmetic)?)
                }
                Win::Lag(_) => {
                    if k == 0 {
                        Payload::None
                    } else {
                        args[group[k - 1]][j].clone()
                    }
                }
                Win::Lead(_) => group
                    .get(k + 1)
                    .map_or(Payload::None, |&a| args[a][j].clone()),
                Win::RunningSum(e) => reduce(&Agg::Sum(e.clone()), ty.base, frame(0))?,
                Win::RollingMean(e, n) => reduce(
                    &Agg::Mean(e.clone()),
                    ty.base,
                    frame((k + 1).saturating_sub(*n)),
                )?,
            };
            result[i].push(Value(ty, value))
        }
    }
    Ok(result)
}
