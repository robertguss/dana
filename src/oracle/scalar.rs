#![forbid(unsafe_code)]
use crate::ir::{bigint::BigInt, *};
use std::cmp::Ordering;

pub const SCALE: i128 = 1_000_000_000_000_000_000;
const DAY: i64 = 86_400_000_000;

fn year_start(y: i32) -> i32 {
    let n = y - 1;
    365 * n + n / 4 - n / 100 + n / 400 - 719162
}
fn calendar(day: i32) -> (i32, usize, i32) {
    let mut lo = 1;
    let mut hi = 10000;
    while hi - lo > 1 {
        let mid = (hi + lo) / 2;
        if year_start(mid) <= day {
            lo = mid
        } else {
            hi = mid
        }
    }
    let mut d = day - year_start(lo) + 1;
    let feb = year_start(lo + 1) - year_start(lo) - 337;
    let mut month = 1;
    for length in [31, feb, 31, 30, 31, 30, 31, 31, 30, 31, 30] {
        if d <= length {
            break;
        }
        d -= length;
        month += 1;
    }
    (lo, month, d)
}
fn date(day: i32) -> String {
    let (y, m, d) = calendar(day);
    format!("{y:04}-{m:02}-{d:02}")
}
fn fraction(n: u128, width: usize) -> String {
    if n == 0 {
        return String::new();
    }
    format!(".{n:0width$}").trim_end_matches('0').into()
}
pub fn display(p: &Payload) -> String {
    match p {
        Payload::None => "none".into(),
        Payload::Text(s) => s.clone(),
        Payload::Int(n) => n.to_string(),
        Payload::Bool(b) => b.to_string(),
        Payload::Bytes(b) => format!("Bytes(\"{}\")", hex(b)),
        Payload::Float(bits) => format!("{}f", f64::from_bits(*bits)),
        Payload::Decimal(n) => {
            let a = n.unsigned_abs();
            let f = fraction(a % SCALE as u128, 18);
            format!(
                "{}{}{}",
                if *n < 0 { "-" } else { "" },
                a / SCALE as u128,
                if f.is_empty() { ".0" } else { &f }
            )
        }
        Payload::Date(d) => format!("Date(\"{}\")", date(*d)),
        Payload::Timestamp(t) => {
            let day = date(t.div_euclid(DAY) as i32);
            let rest = t.rem_euclid(DAY);
            let sec = rest / 1_000_000;
            format!(
                "Timestamp(\"{day}T{:02}:{:02}:{:02}{}Z\")",
                sec / 3600,
                sec / 60 % 60,
                sec % 60,
                fraction((rest % 1_000_000) as u128, 6)
            )
        }
        Payload::Duration(t) => {
            let a = t.unsigned_abs();
            format!(
                "Duration(\"{}PT{}{}S\")",
                if *t < 0 { "-" } else { "" },
                a / 1_000_000,
                fraction((a % 1_000_000) as u128, 6)
            )
        }
    }
}
pub fn compare(a: &Payload, b: &Payload) -> Ordering {
    match (a, b) {
        (Payload::Float(x), Payload::Float(y)) => f64::from_bits(*x).total_cmp(&f64::from_bits(*y)),
        (Payload::None, Payload::None) => Ordering::Equal,
        (Payload::None, _) => Ordering::Greater,
        (_, Payload::None) => Ordering::Less,
        _ => a.cmp(b),
    }
}
pub fn float(x: f64) -> Parsed<Payload> {
    if !x.is_finite() {
        return Err(Code::Arithmetic);
    }
    Ok(Payload::Float(if x == 0.0 { 0 } else { x.to_bits() }))
}
fn unary(op: Unary, x: Payload) -> Parsed<Payload> {
    use Payload::*;
    Ok(match (op, x) {
        (_, None) => None,
        (Unary::Neg, Int(i)) => Int(i.checked_neg().ok_or(Code::Arithmetic)?),
        (Unary::Neg, Decimal(i)) => Decimal(-i),
        (Unary::Neg, Float(f)) => return float(-f64::from_bits(f)),
        (Unary::Not, Bool(b)) => Bool(!b),
        (Unary::Trim, Text(s)) => Text(s.trim_matches([' ', '\t', '\r', '\n']).into()),
        (Unary::Lower, Text(s)) => Text(s.to_ascii_lowercase()),
        (Unary::Empty, Text(s)) => Bool(s.is_empty()),
        (Unary::Coarsen, Date(d)) => Date(d - calendar(d).2 + 1),
        (Unary::ToDecimal, Int(i)) => Decimal(i128::from(i) * SCALE),
        (Unary::ValidateToken, Text(s)) => {
            if !(1..=64).contains(&s.len())
                || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(Code::Validation);
            }
            Text(s)
        }
        _ => return Err(Code::Invalid),
    })
}
fn binary(op: Binary, a: Payload, b: Payload) -> Parsed<Payload> {
    use Binary::*;
    use Payload::*;
    Ok(match (op, a, b) {
        (Eq, x, y) => Bool(x == y),
        (Ne, x, y) => Bool(x != y),
        (Default, None, y) => y,
        (Default, x, _) => x,
        (_, None, _) | (_, _, None) => None,
        (Lt, x, y) => Bool(compare(&x, &y).is_lt()),
        (Le, x, y) => Bool(compare(&x, &y).is_le()),
        (Gt, x, y) => Bool(compare(&x, &y).is_gt()),
        (Ge, x, y) => Bool(compare(&x, &y).is_ge()),
        (Contains, Text(x), Text(y)) => Bool(x.contains(&y)),
        (And, Bool(x), Bool(y)) => Bool(x && y),
        (Or, Bool(x), Bool(y)) => Bool(x || y),
        (op, Int(x), Int(y)) => Int(match op {
            Add => x.checked_add(y),
            Sub => x.checked_sub(y),
            Mul => x.checked_mul(y),
            Div => x.checked_div(y),
            _ => return Err(Code::Invalid),
        }
        .ok_or(Code::Arithmetic)?),
        (op, Decimal(x), Decimal(y)) => {
            let (x, y, s) = (BigInt::from(x), BigInt::from(y), BigInt::from(SCALE));
            Decimal(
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
        (op, Float(x), Float(y)) => {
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

fn round(x: Payload, n: usize) -> Parsed<Payload> {
    match x {
        Payload::None => Ok(Payload::None),
        Payload::Decimal(i) if n <= 18 => {
            let unit = BigInt::from(10i128.pow(18 - n as u32));
            Ok(Payload::Decimal(
                BigInt::from(i).round_div(&unit)?.mul(&unit).coefficient()?,
            ))
        }
        _ => Err(Code::Invalid),
    }
}

pub fn eval_expr(e: &Expr, fields: &[Field], row: &[Value]) -> Parsed<Value> {
    enum Step<'a> {
        Visit(&'a Expr),
        Choose(&'a Expr, &'a Expr),
        Unary(Unary),
        Right(Binary, &'a Expr),
        Combine(Binary, Payload),
        Append(String, &'a [Suffix]),
        Bucket(usize),
        Round(usize),
    }
    let mut steps = vec![Step::Visit(e)];
    let mut value = Payload::None;
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(x) => match &x.term {
                Term::Lit(v) => value = v.1.clone(),
                Term::Field(n) => {
                    value = row
                        .get(
                            fields
                                .iter()
                                .position(|f| f.name == *n)
                                .ok_or(Code::Invalid)?,
                        )
                        .ok_or(Code::Invalid)?
                        .1
                        .clone()
                }
                Term::If(c, a, b) => steps.extend([Step::Choose(a, b), Step::Visit(c)]),
                Term::Un(op, a) => steps.extend([Step::Unary(*op), Step::Visit(a)]),
                Term::Bin(op, a, b) => steps.extend([Step::Right(*op, b), Step::Visit(a)]),
                Term::Interpolate(s, parts) => match parts.first() {
                    None => value = Payload::Text(s.clone()),
                    Some((x, _)) => steps.extend([Step::Append(s.clone(), parts), Step::Visit(x)]),
                },
                Term::Bucket(a, w) => steps.extend([Step::Bucket(*w), Step::Visit(a)]),
                Term::Round(a, n) => steps.extend([Step::Round(*n), Step::Visit(a)]),
            },
            Step::Choose(a, b) => {
                let Payload::Bool(test) = value else {
                    return Err(Code::Invalid);
                };
                steps.push(Step::Visit(if test { a } else { b }));
            }
            Step::Unary(op) => value = unary(op, value)?,
            Step::Right(op, b) => match (op, &value) {
                (Binary::And, Payload::Bool(false)) | (Binary::Or, Payload::Bool(true)) => (),
                (Binary::Default, p) if *p != Payload::None => (),
                _ => steps.extend([
                    Step::Combine(op, std::mem::replace(&mut value, Payload::None)),
                    Step::Visit(b),
                ]),
            },
            Step::Combine(op, a) => value = binary(op, a, value)?,
            Step::Append(mut s, parts) => {
                let ((_, suffix), tail) = parts.split_first().ok_or(Code::Invalid)?;
                s.push_str(&display(&value));
                s.push_str(suffix);
                if let Some((next, _)) = tail.first() {
                    steps.extend([Step::Append(s, tail), Step::Visit(next)]);
                } else {
                    value = Payload::Text(s);
                }
            }
            Step::Bucket(w) => value = bucket(value, w)?,
            Step::Round(n) => value = round(value, n)?,
        }
    }
    Ok(Value(e.ty, value))
}
#[test]
fn calendar_edges() {
    assert_eq!(date(-719162), "0001-01-01");
    assert_eq!(date(2932896), "9999-12-31");
    assert_eq!(date(11016), "2000-02-29");
    assert_eq!(
        display(&Payload::Timestamp(-1)),
        "Timestamp(\"1969-12-31T23:59:59.999999Z\")"
    );
    assert_eq!(
        display(&Payload::Duration(i64::MIN)),
        "Duration(\"-PT9223372036854.775808S\")"
    );
}
