#![forbid(unsafe_code)]
use super::{Diagnostic, Span};
use crate::ir::{Base, Payload, ScalarTy, Value, unhex};

const DAY_MICROS: i64 = 86_400_000_000;
const SCALE_U128: u128 = 1_000_000_000_000_000_000;

pub fn parse_usize(raw: &str, span: Option<Span>) -> Result<usize, Diagnostic> {
    if raw.is_empty()
        || !raw.bytes().all(|b| b.is_ascii_digit())
        || (raw.len() > 1 && raw.starts_with('0'))
    {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "invalid non-negative integer constant",
        ));
    }
    raw.parse::<usize>()
        .map_err(|_| Diagnostic::new("E0102", span, "integer constant out of range"))
}

pub fn parse_pos_usize(raw: &str, span: Option<Span>) -> Result<usize, Diagnostic> {
    let n = parse_usize(raw, span)?;
    if n == 0 {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "expected positive integer constant",
        ));
    }
    Ok(n)
}

pub fn parse_int_lit(raw: &str, neg: bool, span: Option<Span>) -> Result<i64, Diagnostic> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Diagnostic::new("E0102", span, "invalid Int literal"));
    }
    if raw.len() > 1 && raw.starts_with('0') {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "leading zero in Int literal",
        ));
    }
    let val = raw
        .parse::<u128>()
        .map_err(|_| Diagnostic::new("E0102", span, "Int literal overflow"))?;
    if neg {
        if val > (i64::MAX as u128) + 1 {
            return Err(Diagnostic::new(
                "E0102",
                span,
                "Int literal out of signed 64-bit range",
            ));
        }
        if val == (i64::MAX as u128) + 1 {
            Ok(i64::MIN)
        } else {
            Ok(-(val as i64))
        }
    } else {
        if val > i64::MAX as u128 {
            return Err(Diagnostic::new(
                "E0102",
                span,
                "Int literal out of signed 64-bit range",
            ));
        }
        Ok(val as i64)
    }
}

pub fn parse_decimal_lit(raw: &str, neg: bool, span: Option<Span>) -> Result<i128, Diagnostic> {
    let Some((whole, frac)) = raw.split_once('.') else {
        return Err(Diagnostic::new("E0102", span, "invalid Decimal literal"));
    };
    if whole.is_empty()
        || frac.is_empty()
        || frac.len() > 18
        || !whole.bytes().all(|b| b.is_ascii_digit())
        || !frac.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(Diagnostic::new("E0102", span, "invalid Decimal literal"));
    }
    if whole.len() > 1 && whole.starts_with('0') {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "leading zero in Decimal literal",
        ));
    }
    let w = whole
        .parse::<u128>()
        .map_err(|_| Diagnostic::new("E0102", span, "Decimal literal overflow"))?;
    let f = frac
        .parse::<u128>()
        .map_err(|_| Diagnostic::new("E0102", span, "Decimal literal overflow"))?;
    let scale = 10u128.pow((18 - frac.len()) as u32);
    let coeff = w
        .checked_mul(SCALE_U128)
        .and_then(|v| v.checked_add(f * scale))
        .ok_or_else(|| Diagnostic::new("E0102", span, "Decimal literal overflow"))?;
    if coeff > i128::MAX as u128 {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "Decimal literal exceeds 2^127-1 coefficient bound",
        ));
    }
    let signed = coeff as i128;
    Ok(if neg { -signed } else { signed })
}

pub fn parse_float_lit(raw: &str, neg: bool, span: Option<Span>) -> Result<u64, Diagnostic> {
    if raw.is_empty() {
        return Err(Diagnostic::new("E0102", span, "invalid Float literal"));
    }
    let mut parts = raw.split('.');
    let whole = parts.next().unwrap_or("");
    let frac = parts.next();
    if parts.next().is_some()
        || whole.is_empty()
        || !whole.bytes().all(|b| b.is_ascii_digit())
        || (whole.len() > 1 && whole.starts_with('0'))
        || frac.is_some_and(|f| f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(Diagnostic::new("E0102", span, "invalid Float literal"));
    }
    let text = if neg {
        format!("-{raw}")
    } else {
        raw.to_owned()
    };
    let val = text
        .parse::<f64>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Float literal"))?;
    if !val.is_finite() {
        return Err(Diagnostic::new("E0102", span, "nonfinite Float literal"));
    }
    Ok(if val == 0.0 { 0 } else { val.to_bits() })
}

pub fn parse_typed_lit(base: Base, payload: &str, span: Option<Span>) -> Result<Value, Diagnostic> {
    let p =
        match base {
            Base::Bytes => Payload::Bytes(unhex(payload).map_err(|_| {
                Diagnostic::new("E0102", span, "invalid lowercase hex Bytes literal")
            })?),
            Base::Date => Payload::Date(parse_date(payload, span)?),
            Base::Timestamp => Payload::Timestamp(parse_timestamp(payload, span)?),
            Base::Duration => Payload::Duration(parse_duration(payload, span)?),
            _ => {
                return Err(Diagnostic::new(
                    "E0102",
                    span,
                    "unsupported typed literal base",
                ));
            }
        };
    Ok(Value(
        ScalarTy {
            base,
            nullable: false,
        },
        p,
    ))
}

fn is_leap(y: i32) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

fn days_in_month(y: i32, m: u32) -> u32 {
    match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if is_leap(y) => 29,
        2 => 28,
        _ => 0,
    }
}

fn year_start(y: i32) -> i32 {
    let n = y - 1;
    365 * n + n / 4 - n / 100 + n / 400 - 719162
}

pub fn parse_date(s: &str, span: Option<Span>) -> Result<i32, Diagnostic> {
    let b = s.as_bytes();
    if b.len() != 10
        || b[4] != b'-'
        || b[7] != b'-'
        || !b[..4].iter().all(u8::is_ascii_digit)
        || !b[5..7].iter().all(u8::is_ascii_digit)
        || !b[8..10].iter().all(u8::is_ascii_digit)
    {
        return Err(Diagnostic::new("E0102", span, "invalid Date literal"));
    }
    let y = s[..4]
        .parse::<i32>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Date year"))?;
    let m = s[5..7]
        .parse::<u32>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Date month"))?;
    let d = s[8..10]
        .parse::<u32>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Date day"))?;
    if !(1..=9999).contains(&y) || !(1..=12).contains(&m) || d == 0 || d > days_in_month(y, m) {
        return Err(Diagnostic::new("E0102", span, "invalid calendar Date"));
    }
    let mut days = year_start(y);
    for month in 1..m {
        days += days_in_month(y, month) as i32;
    }
    days += (d - 1) as i32;
    Ok(days)
}

pub fn parse_timestamp(s: &str, span: Option<Span>) -> Result<i64, Diagnostic> {
    let b = s.as_bytes();
    if b.len() < 20 || b[10] != b'T' || b[b.len() - 1] != b'Z' {
        return Err(Diagnostic::new("E0102", span, "invalid Timestamp literal"));
    }
    let day = parse_date(&s[..10], span)?;
    if b[13] != b':'
        || b[16] != b':'
        || !b[11..13].iter().all(u8::is_ascii_digit)
        || !b[14..16].iter().all(u8::is_ascii_digit)
        || !b[17..19].iter().all(u8::is_ascii_digit)
    {
        return Err(Diagnostic::new("E0102", span, "invalid Timestamp time"));
    }
    let hh = s[11..13]
        .parse::<i64>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Timestamp hour"))?;
    let mm = s[14..16]
        .parse::<i64>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Timestamp minute"))?;
    let ss = s[17..19]
        .parse::<i64>()
        .map_err(|_| Diagnostic::new("E0102", span, "invalid Timestamp second"))?;
    if !(0..=23).contains(&hh) || !(0..=59).contains(&mm) || !(0..=59).contains(&ss) {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "Timestamp field out of range",
        ));
    }
    let frac = &s[19..s.len() - 1];
    let micros = if frac.is_empty() {
        0i64
    } else {
        let Some(digits) = frac.strip_prefix('.') else {
            return Err(Diagnostic::new(
                "E0102",
                span,
                "invalid Timestamp fractional seconds",
            ));
        };
        if digits.is_empty() || digits.len() > 6 || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Diagnostic::new(
                "E0102",
                span,
                "Timestamp fractional seconds must be 1 to 6 digits",
            ));
        }
        let val = digits
            .parse::<i64>()
            .map_err(|_| Diagnostic::new("E0102", span, "invalid Timestamp fraction"))?;
        val * 10i64.pow((6 - digits.len()) as u32)
    };
    let total = i64::from(day) * DAY_MICROS + (hh * 3600 + mm * 60 + ss) * 1_000_000 + micros;
    if !(-62_135_596_800_000_000..253_402_300_800_000_000).contains(&total) {
        return Err(Diagnostic::new("E0102", span, "Timestamp out of range"));
    }
    Ok(total)
}

pub fn parse_duration(s: &str, span: Option<Span>) -> Result<i64, Diagnostic> {
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else {
        (false, s)
    };
    let Some(mid) = rest.strip_prefix("PT").and_then(|r| r.strip_suffix('S')) else {
        return Err(Diagnostic::new("E0102", span, "invalid Duration literal"));
    };
    let (secs_str, frac_str) = match mid.split_once('.') {
        Some((w, f)) => {
            if f.is_empty() || f.len() > 6 || !f.bytes().all(|b| b.is_ascii_digit()) {
                return Err(Diagnostic::new(
                    "E0102",
                    span,
                    "Duration fractional seconds must be 1 to 6 digits",
                ));
            }
            (w, f)
        }
        None => (mid, ""),
    };
    if secs_str.is_empty() || !secs_str.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Diagnostic::new("E0102", span, "invalid Duration seconds"));
    }
    if secs_str.len() > 1 && secs_str.starts_with('0') {
        return Err(Diagnostic::new(
            "E0102",
            span,
            "leading zero in Duration seconds",
        ));
    }
    let secs = secs_str
        .parse::<u128>()
        .map_err(|_| Diagnostic::new("E0102", span, "Duration overflow"))?;
    let frac = if frac_str.is_empty() {
        0u128
    } else {
        let f = frac_str
            .parse::<u128>()
            .map_err(|_| Diagnostic::new("E0102", span, "Duration overflow"))?;
        f * 10u128.pow((6 - frac_str.len()) as u32)
    };
    let mag = secs
        .checked_mul(1_000_000)
        .and_then(|v| v.checked_add(frac))
        .ok_or_else(|| Diagnostic::new("E0102", span, "Duration overflow"))?;
    if neg {
        if mag > (i64::MAX as u128) + 1 {
            return Err(Diagnostic::new("E0102", span, "Duration out of range"));
        }
        if mag == (i64::MAX as u128) + 1 {
            Ok(i64::MIN)
        } else {
            Ok(-(mag as i64))
        }
    } else {
        if mag > i64::MAX as u128 {
            return Err(Diagnostic::new("E0102", span, "Duration out of range"));
        }
        Ok(mag as i64)
    }
}
