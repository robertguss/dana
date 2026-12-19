#![forbid(unsafe_code)]
use super::parse;
use crate::ir::{bigint::BigInt, *};
use std::cmp::Ordering;

pub const SCALE: i128 = 1_000_000_000_000_000_000;
const DAY: i64 = 86_400_000_000;
const MIN_DATE: i128 = -719_162;
const MAX_DATE: i128 = 2_932_896;
const MIN_TIMESTAMP: i128 = -62_135_596_800_000_000;
const MAX_TIMESTAMP_EXCL: i128 = 253_402_300_800_000_000;

const _: () = {
    assert!(SCALE == 1_000_000_000_000_000_000);
    assert!(SCALE % 100 == 0);
    assert!(DAY == 86_400_000_000);
    assert!(MIN_DATE < MAX_DATE);
    assert!(MIN_TIMESTAMP < MAX_TIMESTAMP_EXCL);
};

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
pub(crate) fn date(day: i32) -> String {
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
fn date_result(n: i128) -> Parsed<Payload> {
    if (MIN_DATE..=MAX_DATE).contains(&n) {
        Ok(Payload::Date(n as i32))
    } else {
        Err(Code::Arithmetic)
    }
}

fn timestamp_result(n: i128) -> Parsed<Payload> {
    if (MIN_TIMESTAMP..MAX_TIMESTAMP_EXCL).contains(&n) {
        Ok(Payload::Timestamp(n as i64))
    } else {
        Err(Code::Arithmetic)
    }
}

fn decimal_floor(x: i128) -> Parsed<i128> {
    x.div_euclid(SCALE)
        .checked_mul(SCALE)
        .filter(|&v| v != i128::MIN)
        .ok_or(Code::Arithmetic)
}

fn decimal_ceil(x: i128) -> Parsed<i128> {
    let neg_floor = (-x).div_euclid(SCALE);
    neg_floor
        .checked_neg()
        .and_then(|q| q.checked_mul(SCALE))
        .filter(|&v| v != i128::MIN)
        .ok_or(Code::Arithmetic)
}

fn text_slice(s: &str, start: i64, len: i64) -> String {
    if len <= 0 {
        return String::new();
    }
    let skip = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
    let take = usize::try_from(len).unwrap_or(usize::MAX);
    s.chars().skip(skip).take(take).collect()
}

pub fn eval_unary(op: &Unary, x: Payload) -> Parsed<Payload> {
    use Payload::*;
    Ok(match (op, x) {
        (_, None) => None,
        (Unary::Neg, Int(i)) => Int(i.checked_neg().ok_or(Code::Arithmetic)?),
        (Unary::Neg, Decimal(i)) => Decimal(-i),
        (Unary::Neg, Float(f)) => return float(-f64::from_bits(f)),
        (Unary::Neg, Duration(i)) => Duration(i.checked_neg().ok_or(Code::Arithmetic)?),
        (Unary::Not, Bool(b)) => Bool(!b),
        (Unary::Trim, Text(s)) => Text(s.trim_matches([' ', '\t', '\r', '\n']).into()),
        (Unary::Lower, Text(s)) => Text(s.to_ascii_lowercase()),
        (Unary::Upper, Text(s)) => Text(s.to_ascii_uppercase()),
        (Unary::Len, Text(s)) => Int(s.chars().count().min(i64::MAX as usize) as i64),
        (Unary::Empty, Text(s)) => Bool(s.is_empty()),
        (Unary::Coarsen, Date(d)) => Date(d - calendar(d).2 + 1),
        (Unary::Year, Date(d)) => Int(i64::from(calendar(d).0)),
        (Unary::Year, Timestamp(t)) => Int(i64::from(calendar(t.div_euclid(DAY) as i32).0)),
        (Unary::Month, Date(d)) => Int(calendar(d).1 as i64),
        (Unary::Month, Timestamp(t)) => Int(calendar(t.div_euclid(DAY) as i32).1 as i64),
        (Unary::Day, Date(d)) => Int(i64::from(calendar(d).2)),
        (Unary::Day, Timestamp(t)) => Int(i64::from(calendar(t.div_euclid(DAY) as i32).2)),
        (Unary::Hour, Timestamp(t)) => Int(t.rem_euclid(DAY) / 3_600_000_000),
        (Unary::Dow, Date(d)) => Int(i64::from((d + 3).rem_euclid(7) + 1)),
        (Unary::Dow, Timestamp(t)) => Int((t.div_euclid(DAY) + 3).rem_euclid(7) + 1),
        (Unary::ToDate, Timestamp(t)) => Date(t.div_euclid(DAY) as i32),
        (Unary::Abs, Int(i)) => Int(i.checked_abs().ok_or(Code::Arithmetic)?),
        (Unary::Abs, Decimal(i)) => Decimal(i.abs()),
        (Unary::Abs, Float(f)) => return float(f64::from_bits(f).abs()),
        (Unary::Floor, Decimal(i)) => Decimal(decimal_floor(i)?),
        (Unary::Floor, Float(f)) => return float(f64::from_bits(f).floor()),
        (Unary::Ceil, Decimal(i)) => Decimal(decimal_ceil(i)?),
        (Unary::Ceil, Float(f)) => return float(f64::from_bits(f).ceil()),
        (Unary::ToDecimal, Int(i)) => Decimal(i128::from(i) * SCALE),
        (Unary::ToInt, Decimal(i)) => Int(i64::try_from(i / SCALE).map_err(|_| Code::Arithmetic)?),
        (Unary::ToInt, Float(bits)) => {
            let f = f64::from_bits(bits);
            if !f.is_finite()
                || !(-9_223_372_036_854_775_808.0..9_223_372_036_854_775_808.0).contains(&f)
            {
                return Err(Code::Arithmetic);
            }
            Int(f.trunc() as i64)
        }
        (Unary::ToFloat, Int(i)) => return float(i as f64),
        (Unary::ToFloat, Decimal(i)) => {
            let s = display(&Decimal(i));
            let f = s.parse::<f64>().map_err(|_| Code::Arithmetic)?;
            return float(f);
        }
        (Unary::ValidateToken, Text(s)) => {
            if !(1..=64).contains(&s.len())
                || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(Code::Validation);
            }
            Text(s)
        }
        (Unary::ValidatePattern(pat), Text(s)) => {
            if !pattern::match_pattern(pat, &s) {
                return Err(Code::Validation);
            }
            Text(s)
        }
        (Unary::TryParseInt, Text(s)) => parse::try_parse_int(&s),
        (Unary::TryParseDecimal, Text(s)) => parse::try_parse_decimal(&s),
        (Unary::TryParseFloat, Text(s)) => parse::try_parse_float(&s),
        (Unary::TryParseBool, Text(s)) => parse::try_parse_bool(&s),
        (Unary::TryParseDate, Text(s)) => parse::try_parse_date(&s),
        (Unary::TryParseTimestamp, Text(s)) => parse::try_parse_timestamp(&s),
        _ => return Err(Code::Invalid),
    })
}
pub fn eval_binary(op: Binary, a: Payload, b: Payload) -> Parsed<Payload> {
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
        (StartsWith, Text(x), Text(y)) => Bool(x.starts_with(&y)),
        (EndsWith, Text(x), Text(y)) => Bool(x.ends_with(&y)),
        (And, Bool(x), Bool(y)) => Bool(x && y),
        (Or, Bool(x), Bool(y)) => Bool(x || y),
        (Add, Date(d), Int(n)) => return date_result(i128::from(d) + i128::from(n)),
        (Sub, Date(d), Int(n)) => return date_result(i128::from(d) - i128::from(n)),
        (Sub, Date(x), Date(y)) => Int(i64::from(x) - i64::from(y)),
        (Add, Timestamp(t), Duration(d)) => return timestamp_result(i128::from(t) + i128::from(d)),
        (Sub, Timestamp(t), Duration(d)) => return timestamp_result(i128::from(t) - i128::from(d)),
        (Sub, Timestamp(x), Timestamp(y)) => Duration(x.checked_sub(y).ok_or(Code::Arithmetic)?),
        (Add, Duration(x), Duration(y)) => Duration(x.checked_add(y).ok_or(Code::Arithmetic)?),
        (Sub, Duration(x), Duration(y)) => Duration(x.checked_sub(y).ok_or(Code::Arithmetic)?),
        (Mod, Int(x), Int(y)) => {
            if y == 0 {
                return Err(Code::Arithmetic);
            }
            Int(x.checked_rem(y).unwrap_or(0))
        }
        (Mod, Decimal(x), Decimal(y)) => {
            if y == 0 {
                return Err(Code::Arithmetic);
            }
            Decimal(x % y)
        }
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
pub fn eval_ternary(op: Ternary, a: Payload, b: Payload, c: Payload) -> Parsed<Payload> {
    use Payload::*;
    Ok(match (op, a, b, c) {
        (_, None, _, _) | (_, _, None, _) | (_, _, _, None) => None,
        (Ternary::Replace, Text(s), Text(old), Text(new)) => Text(if old.is_empty() {
            s
        } else {
            s.replace(&old, &new)
        }),
        (Ternary::Slice, Text(s), Int(start), Int(len)) => Text(text_slice(&s, start, len)),
        (Ternary::Split, Text(s), Text(sep), Int(idx)) => {
            if sep.is_empty() || idx < 0 {
                None
            } else {
                usize::try_from(idx)
                    .ok()
                    .and_then(|i| s.split(&sep).nth(i))
                    .map_or(None, |seg| Text(seg.to_owned()))
            }
        }
        _ => return Err(Code::Invalid),
    })
}
pub fn eval_bucket(x: Payload, width: usize) -> Parsed<Payload> {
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

pub fn eval_round(x: Payload, n: usize) -> Parsed<Payload> {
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
        Unary(&'a Unary),
        Right(Binary, &'a Expr),
        Combine(Binary, Payload),
        TerMid(Ternary, &'a Expr, &'a Expr),
        TerRight(Ternary, Payload, &'a Expr),
        TerCombine(Ternary, Payload, Payload),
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
                Term::Un(op, a) => steps.extend([Step::Unary(op), Step::Visit(a)]),
                Term::Bin(op, a, b) => steps.extend([Step::Right(*op, b), Step::Visit(a)]),
                Term::Ter(op, a, b, c) => steps.extend([Step::TerMid(*op, b, c), Step::Visit(a)]),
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
            Step::Unary(op) => value = eval_unary(op, value)?,
            Step::Right(op, b) => match (op, &value) {
                (Binary::And, Payload::Bool(false)) | (Binary::Or, Payload::Bool(true)) => (),
                (Binary::Default, p) if *p != Payload::None => (),
                _ => steps.extend([
                    Step::Combine(op, std::mem::replace(&mut value, Payload::None)),
                    Step::Visit(b),
                ]),
            },
            Step::Combine(op, a) => value = eval_binary(op, a, value)?,
            Step::TerMid(op, b, c) => steps.extend([
                Step::TerRight(op, std::mem::replace(&mut value, Payload::None), c),
                Step::Visit(b),
            ]),
            Step::TerRight(op, a, c) => steps.extend([
                Step::TerCombine(op, a, std::mem::replace(&mut value, Payload::None)),
                Step::Visit(c),
            ]),
            Step::TerCombine(op, a, b) => value = eval_ternary(op, a, b, value)?,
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
            Step::Bucket(w) => value = eval_bucket(value, w)?,
            Step::Round(n) => value = eval_round(value, n)?,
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
