#![forbid(unsafe_code)]

use crate::vm::batch::{Column, ColumnBatch, ColumnData};
use dana_core::ir::{
    Base, Binary, Code, Expr, Field, Parsed, Payload, ScalarTy, Term, Ternary, Unary,
};
use dana_core::oracle::scalar::{
    SCALE, display, eval_binary, eval_bucket, eval_round, eval_ternary, eval_unary, float,
};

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
    Ter(
        Ternary,
        Box<CompiledExpr>,
        Box<CompiledExpr>,
        Box<CompiledExpr>,
    ),
    Interpolate(String, Vec<(CompiledExpr, String)>),
    Bucket(Box<CompiledExpr>, usize),
    Round(Box<CompiledExpr>, usize),
}

pub fn compile_expr(e: &Expr, fields: &[Field]) -> Parsed<CompiledExpr> {
    let root = match &e.term {
        Term::Lit(v) => CompiledTerm::Lit(v.1.clone()),
        Term::Field(n) => {
            let idx = fields
                .iter()
                .position(|f| f.name == *n)
                .ok_or(Code::Invalid)?;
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
        Term::Ter(op, a, b, c) => CompiledTerm::Ter(
            *op,
            Box::new(compile_expr(a, fields)?),
            Box::new(compile_expr(b, fields)?),
            Box::new(compile_expr(c, fields)?),
        ),
        Term::Interpolate(prefix, parts) => {
            let mut compiled_parts = Vec::with_capacity(parts.len());
            for (expr, suffix) in parts {
                compiled_parts.push((compile_expr(expr, fields)?, suffix.clone()));
            }
            CompiledTerm::Interpolate(prefix.clone(), compiled_parts)
        }
        Term::Bucket(a, w) => CompiledTerm::Bucket(Box::new(compile_expr(a, fields)?), *w),
        Term::Round(a, n) => CompiledTerm::Round(Box::new(compile_expr(a, fields)?), *n),
    };
    Ok(CompiledExpr { ty: e.ty, root })
}

#[must_use]
pub fn expr_can_error(e: &Expr) -> bool {
    match &e.term {
        Term::Lit(_) | Term::Field(_) => false,
        Term::If(c, t, f) | Term::Ter(_, c, t, f) => {
            expr_can_error(c) || expr_can_error(t) || expr_can_error(f)
        }
        Term::Un(op, a) => {
            *op == Unary::ValidateToken || op.is_arith_fallible(a.ty.base) || expr_can_error(a)
        }
        Term::Bin(op, a, b) => op.is_arith_fallible() || expr_can_error(a) || expr_can_error(b),
        Term::Interpolate(_, parts) => parts.iter().any(|(x, _)| expr_can_error(x)),
        Term::Bucket(a, w) => *w != 1 || expr_can_error(a),
        Term::Round(a, n) => *n > 18 || a.ty.base == Base::Decimal || expr_can_error(a),
    }
}

pub fn eval_expr_row(e: &CompiledExpr, batch: &ColumnBatch, row: usize) -> Parsed<Payload> {
    eval_term_row(&e.root, batch, row)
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
            eval_unary(*op, val)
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
            eval_binary(*op, left, right)
        }
        CompiledTerm::Ter(op, a, b, c) => {
            let va = eval_term_row(&a.root, batch, row)?;
            let vb = eval_term_row(&b.root, batch, row)?;
            let vc = eval_term_row(&c.root, batch, row)?;
            eval_ternary(*op, va, vb, vc)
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
            eval_bucket(val, *w)
        }
        CompiledTerm::Round(a, n) => {
            let val = eval_term_row(&a.root, batch, row)?;
            eval_round(val, *n)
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
        (Unary::Neg, ColumnData::Duration(v)) => Ok(Payload::Duration(
            v[row].checked_neg().ok_or(Code::Arithmetic)?,
        )),
        (Unary::Abs, ColumnData::Int(v)) => {
            Ok(Payload::Int(v[row].checked_abs().ok_or(Code::Arithmetic)?))
        }
        (Unary::Abs, ColumnData::Decimal(v)) => Ok(Payload::Decimal(v[row].abs())),
        (Unary::Abs, ColumnData::Float(v)) => float(f64::from_bits(v[row]).abs()),
        (Unary::Not, ColumnData::Bool(v)) => Ok(Payload::Bool(v[row] == 0)),
        (Unary::ToDecimal, ColumnData::Int(v)) => Ok(Payload::Decimal(i128::from(v[row]) * SCALE)),
        _ => eval_unary(op, col.get_payload(row)),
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
