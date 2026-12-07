#![forbid(unsafe_code)]

use crate::ir::bigint::BigInt;
use crate::ir::{Base, Binary, Code, Expr, Field, Parsed, Payload, ScalarTy, Term, Unary};
use crate::oracle::scalar::{SCALE, compare, display, float};
use crate::vm::batch::{Column, ColumnBatch, ColumnBuilder, ColumnData};

#[derive(Clone, Debug)]
pub struct CompiledExpr {
    pub ty: ScalarTy,
    pub root: CompiledTerm,
}

#[derive(Clone, Debug)]
pub enum CompiledTerm {
    Lit(Payload),
    Field(usize),
    If(Box<CompiledExpr>, Box<CompiledExpr>, Box<CompiledExpr>),
    Un(Unary, Box<CompiledExpr>),
    Bin(Binary, Box<CompiledExpr>, Box<CompiledExpr>),
    Interpolate(String, Vec<(CompiledExpr, String)>),
    Bucket(Box<CompiledExpr>, usize),
    Round(Box<CompiledExpr>, usize, i128),
}

pub fn compile_expr(e: &Expr, fields: &[Field]) -> Parsed<CompiledExpr> {
    let root = match &e.4 {
        Term::Lit(v) => CompiledTerm::Lit(v.1.clone()),
        Term::Field(n) => {
            let idx = fields.iter().position(|f| f.0 == *n).ok_or(Code::Invalid)?;
            CompiledTerm::Field(idx)
        }
        Term::If(c, t, f) => CompiledTerm::If(
            Box::new(compile_expr(c, fields)?),
            Box::new(compile_expr(t, fields)?),
            Box::new(compile_expr(f, fields)?),
        ),
        Term::Un(op, a) => CompiledTerm::Un(*op, Box::new(compile_expr(a, fields)?)),
        Term::Bin(op, a, b) => CompiledTerm::Bin(
            *op,
            Box::new(compile_expr(a, fields)?),
            Box::new(compile_expr(b, fields)?),
        ),
        Term::Interpolate(prefix, parts) => {
            let mut compiled_parts = Vec::with_capacity(parts.len());
            for (expr, suffix) in parts {
                compiled_parts.push((compile_expr(expr, fields)?, suffix.clone()));
            }
            CompiledTerm::Interpolate(prefix.clone(), compiled_parts)
        }
        Term::Bucket(a, w) => CompiledTerm::Bucket(Box::new(compile_expr(a, fields)?), *w),
        Term::Round(a, n) => {
            let unit = if *n <= 18 {
                10i128.pow(18 - *n as u32)
            } else {
                0
            };
            CompiledTerm::Round(Box::new(compile_expr(a, fields)?), *n, unit)
        }
    };
    Ok(CompiledExpr { ty: e.0, root })
}

#[must_use]
pub fn expr_can_error(e: &Expr) -> bool {
    match &e.4 {
        Term::Lit(_) | Term::Field(_) => false,
        Term::If(c, t, f) => expr_can_error(c) || expr_can_error(t) || expr_can_error(f),
        Term::Un(op, a) => {
            matches!(
                op,
                Unary::Neg | Unary::ValidateToken | Unary::ToDecimal | Unary::Coarsen
            ) && (match op {
                Unary::Neg => a.0.0 == Base::Int,
                Unary::ValidateToken => true,
                Unary::ToDecimal | Unary::Coarsen => false,
                _ => false,
            }) || expr_can_error(a)
        }
        Term::Bin(op, a, b) => {
            let op_err = matches!(op, Binary::Add | Binary::Sub | Binary::Mul | Binary::Div);
            op_err || expr_can_error(a) || expr_can_error(b)
        }
        Term::Interpolate(_, parts) => parts.iter().any(|(x, _)| expr_can_error(x)),
        Term::Bucket(a, w) => *w != 1 || expr_can_error(a),
        Term::Round(a, n) => *n > 18 || a.0.0 == Base::Decimal || expr_can_error(a),
    }
}

pub fn eval_expr_row(e: &CompiledExpr, batch: &ColumnBatch, row: usize) -> Parsed<Payload> {
    eval_term_row(&e.root, batch, row)
}

pub fn eval_expr_column(e: &Expr, fields: &[Field], batch: &ColumnBatch) -> Parsed<Column> {
    let ce = compile_expr(e, fields)?;
    let mut b = ColumnBuilder::new(ce.ty, batch.len);
    for r in 0..batch.len {
        let p = eval_term_row(&ce.root, batch, r)?;
        b.push_payload(&p);
    }
    Ok(b.finish())
}

pub fn eval_filter_mask(e: &Expr, fields: &[Field], batch: &ColumnBatch) -> Parsed<Vec<bool>> {
    let ce = compile_expr(e, fields)?;
    let mut mask = Vec::with_capacity(batch.len);
    for r in 0..batch.len {
        let p = eval_term_row(&ce.root, batch, r)?;
        mask.push(p == Payload::Bool(true));
    }
    Ok(mask)
}

fn eval_term_row(term: &CompiledTerm, batch: &ColumnBatch, row: usize) -> Parsed<Payload> {
    match term {
        CompiledTerm::Lit(p) => Ok(p.clone()),
        CompiledTerm::Field(idx) => Ok(batch.cols[*idx].get_payload(row)),
        CompiledTerm::If(c, t, f) => {
            let Payload::Bool(test) = eval_term_row(&c.root, batch, row)? else {
                return Err(Code::Invalid);
            };
            if test {
                eval_term_row(&t.root, batch, row)
            } else {
                eval_term_row(&f.root, batch, row)
            }
        }
        CompiledTerm::Un(op, a) => {
            if let CompiledTerm::Field(idx) = &a.root {
                return eval_unary_col_fast(*op, &batch.cols[*idx], row);
            }
            let val = eval_term_row(&a.root, batch, row)?;
            unary(*op, val)
        }
        CompiledTerm::Bin(op, a, b) => {
            if matches!(
                op,
                Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge
            ) && let (CompiledTerm::Field(ia), CompiledTerm::Lit(lit)) = (&a.root, &b.root)
            {
                return eval_cmp_field_lit(*op, &batch.cols[*ia], row, lit);
            }
            let left = eval_term_row(&a.root, batch, row)?;
            match (op, &left) {
                (Binary::And, Payload::Bool(false)) | (Binary::Or, Payload::Bool(true)) => {
                    return Ok(left);
                }
                (Binary::Default, p) if *p != Payload::None => return Ok(left),
                _ => {}
            }
            let right = eval_term_row(&b.root, batch, row)?;
            binary(*op, left, right)
        }
        CompiledTerm::Interpolate(prefix, parts) => {
            let mut out = prefix.clone();
            for (expr, suffix) in parts {
                let p = eval_term_row(&expr.root, batch, row)?;
                out.push_str(&display(&p));
                out.push_str(suffix);
            }
            Ok(Payload::Text(out))
        }
        CompiledTerm::Bucket(a, w) => {
            let val = eval_term_row(&a.root, batch, row)?;
            bucket(val, *w)
        }
        CompiledTerm::Round(a, n, unit) => {
            let val = eval_term_row(&a.root, batch, row)?;
            round(val, *n, *unit)
        }
    }
}

fn eval_unary_col_fast(op: Unary, col: &Column, row: usize) -> Parsed<Payload> {
    if !col.is_valid(row) {
        return Ok(Payload::None);
    }
    match (op, &col.data) {
        (Unary::Neg, ColumnData::Int(v)) => {
            Ok(Payload::Int(v[row].checked_neg().ok_or(Code::Arithmetic)?))
        }
        (Unary::Neg, ColumnData::Decimal(v)) => Ok(Payload::Decimal(-v[row])),
        (Unary::Neg, ColumnData::Float(v)) => float(-f64::from_bits(v[row])),
        (Unary::Not, ColumnData::Bool(v)) => Ok(Payload::Bool(v[row] == 0)),
        (Unary::ToDecimal, ColumnData::Int(v)) => Ok(Payload::Decimal(i128::from(v[row]) * SCALE)),
        _ => unary(op, col.get_payload(row)),
    }
}

fn eval_cmp_field_lit(op: Binary, col: &Column, row: usize, lit: &Payload) -> Parsed<Payload> {
    if !col.is_valid(row) {
        return Ok(match op {
            Binary::Eq => Payload::Bool(*lit == Payload::None),
            Binary::Ne => Payload::Bool(*lit != Payload::None),
            _ => Payload::None,
        });
    }
    if *lit == Payload::None {
        return Ok(match op {
            Binary::Eq => Payload::Bool(false),
            Binary::Ne => Payload::Bool(true),
            _ => Payload::None,
        });
    }
    match (&col.data, lit) {
        (ColumnData::Int(v), Payload::Int(y)) => Ok(Payload::Bool(ord_match(op, v[row].cmp(y)))),
        (ColumnData::Decimal(v), Payload::Decimal(y)) => {
            Ok(Payload::Bool(ord_match(op, v[row].cmp(y))))
        }
        (ColumnData::Float(v), Payload::Float(y)) => {
            let ord = f64::from_bits(v[row]).total_cmp(&f64::from_bits(*y));
            Ok(Payload::Bool(ord_match(op, ord)))
        }
        (ColumnData::Date(v), Payload::Date(y)) => Ok(Payload::Bool(ord_match(op, v[row].cmp(y)))),
        (ColumnData::Timestamp(v), Payload::Timestamp(y)) => {
            Ok(Payload::Bool(ord_match(op, v[row].cmp(y))))
        }
        (ColumnData::Duration(v), Payload::Duration(y)) => {
            Ok(Payload::Bool(ord_match(op, v[row].cmp(y))))
        }
        (ColumnData::Bool(v), Payload::Bool(y)) => {
            Ok(Payload::Bool(ord_match(op, (v[row] != 0).cmp(y))))
        }
        (ColumnData::Text { .. }, Payload::Text(y)) => {
            let s = col.data.text_at(row).unwrap_or("");
            Ok(Payload::Bool(ord_match(op, s.cmp(y.as_str()))))
        }
        (ColumnData::Bytes { .. }, Payload::Bytes(y)) => {
            let b = col.data.bytes_at(row).unwrap_or(&[]);
            Ok(Payload::Bool(ord_match(op, b.cmp(y.as_slice()))))
        }
        _ => Err(Code::Invalid),
    }
}

#[inline]
fn ord_match(op: Binary, ord: std::cmp::Ordering) -> bool {
    match op {
        Binary::Eq => ord.is_eq(),
        Binary::Ne => ord.is_ne(),
        Binary::Lt => ord.is_lt(),
        Binary::Le => ord.is_le(),
        Binary::Gt => ord.is_gt(),
        Binary::Ge => ord.is_ge(),
        _ => false,
    }
}

fn unary(op: Unary, x: Payload) -> Parsed<Payload> {
    Ok(match (op, x) {
        (_, Payload::None) => Payload::None,
        (Unary::Neg, Payload::Int(i)) => Payload::Int(i.checked_neg().ok_or(Code::Arithmetic)?),
        (Unary::Neg, Payload::Decimal(i)) => Payload::Decimal(-i),
        (Unary::Neg, Payload::Float(f)) => return float(-f64::from_bits(f)),
        (Unary::Not, Payload::Bool(b)) => Payload::Bool(!b),
        (Unary::Trim, Payload::Text(s)) => {
            Payload::Text(s.trim_matches([' ', '\t', '\r', '\n']).into())
        }
        (Unary::Lower, Payload::Text(s)) => Payload::Text(s.to_ascii_lowercase()),
        (Unary::Empty, Payload::Text(s)) => Payload::Bool(s.is_empty()),
        (Unary::Coarsen, Payload::Date(d)) => Payload::Date(coarsen_date(d)),
        (Unary::ToDecimal, Payload::Int(i)) => Payload::Decimal(i128::from(i) * SCALE),
        (Unary::ValidateToken, Payload::Text(s)) => {
            if !(1..=64).contains(&s.len())
                || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(Code::Validation);
            }
            Payload::Text(s)
        }
        _ => return Err(Code::Invalid),
    })
}

fn binary(op: Binary, a: Payload, b: Payload) -> Parsed<Payload> {
    use Binary::*;
    Ok(match (op, a, b) {
        (Eq, x, y) => Payload::Bool(x == y),
        (Ne, x, y) => Payload::Bool(x != y),
        (Default, Payload::None, y) => y,
        (Default, x, _) => x,
        (_, Payload::None, _) | (_, _, Payload::None) => Payload::None,
        (Lt, x, y) => Payload::Bool(compare(&x, &y).is_lt()),
        (Le, x, y) => Payload::Bool(compare(&x, &y).is_le()),
        (Gt, x, y) => Payload::Bool(compare(&x, &y).is_gt()),
        (Ge, x, y) => Payload::Bool(compare(&x, &y).is_ge()),
        (Contains, Payload::Text(x), Payload::Text(y)) => Payload::Bool(x.contains(&y)),
        (And, Payload::Bool(x), Payload::Bool(y)) => Payload::Bool(x && y),
        (Or, Payload::Bool(x), Payload::Bool(y)) => Payload::Bool(x || y),
        (op, Payload::Int(x), Payload::Int(y)) => Payload::Int(
            match op {
                Add => x.checked_add(y),
                Sub => x.checked_sub(y),
                Mul => x.checked_mul(y),
                Div => x.checked_div(y),
                _ => return Err(Code::Invalid),
            }
            .ok_or(Code::Arithmetic)?,
        ),
        (op, Payload::Decimal(x), Payload::Decimal(y)) => {
            let (x, y, s) = (BigInt::from(x), BigInt::from(y), BigInt::from(SCALE));
            Payload::Decimal(
                match op {
                    Add => x.add(&y),
                    Sub => x.sub(&y),
                    Mul => x.mul(&y).round_div(&s)?,
                    Div => x.mul(&s).round_div(&y)?,
                    _ => return Err(Code::Invalid),
                }
                .coefficient()?,
            )
        }
        (op, Payload::Float(x), Payload::Float(y)) => {
            let (x, y) = (f64::from_bits(x), f64::from_bits(y));
            return float(match op {
                Add => x + y,
                Sub => x - y,
                Mul => x * y,
                Div => x / y,
                _ => return Err(Code::Invalid),
            });
        }
        _ => return Err(Code::Invalid),
    })
}

fn bucket(x: Payload, width: usize) -> Parsed<Payload> {
    match x {
        Payload::None => Ok(Payload::None),
        Payload::Int(i) if width > 0 => {
            let w = width as i128;
            Ok(Payload::Int(
                (i128::from(i).div_euclid(w) * w)
                    .try_into()
                    .map_err(|_| Code::Arithmetic)?,
            ))
        }
        _ => Err(Code::Invalid),
    }
}

fn round(x: Payload, n: usize, unit: i128) -> Parsed<Payload> {
    match x {
        Payload::None => Ok(Payload::None),
        Payload::Decimal(i) if n <= 18 => Ok(Payload::Decimal(
            BigInt::from(i)
                .round_div(&BigInt::from(unit))?
                .mul(&BigInt::from(unit))
                .coefficient()?,
        )),
        _ => Err(Code::Invalid),
    }
}

fn year_start(y: i32) -> i32 {
    let n = y - 1;
    365 * n + n / 4 - n / 100 + n / 400 - 719162
}

fn coarsen_date(day: i32) -> i32 {
    let mut lo = 1;
    let mut hi = 10000;
    while hi - lo > 1 {
        let mid = (hi + lo) / 2;
        if year_start(mid) <= day {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let mut d = day - year_start(lo) + 1;
    let feb = year_start(lo + 1) - year_start(lo) - 337;
    for length in [31, feb, 31, 30, 31, 30, 31, 31, 30, 31, 30] {
        if d <= length {
            break;
        }
        d -= length;
    }
    day - d + 1
}
