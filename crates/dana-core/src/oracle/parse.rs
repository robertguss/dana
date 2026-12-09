#![forbid(unsafe_code)]
use crate::frontend::literal::{parse_date, parse_decimal_lit, parse_int_lit, parse_timestamp};
use crate::ir::Payload;
use crate::oracle::scalar::SCALE;

pub fn try_parse_int(s: &str) -> Payload {
    if s.is_empty() {
        return Payload::None;
    }
    let (neg, digits) = match s.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, s),
    };
    match parse_int_lit(digits, neg, None) {
        Ok(v) => Payload::Int(v),
        Err(_) => Payload::None,
    }
}

pub fn try_parse_decimal(s: &str) -> Payload {
    if s.is_empty() {
        return Payload::None;
    }
    let (neg, rest) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    if rest.contains('.') {
        return match parse_decimal_lit(rest, neg, None) {
            Ok(v) => Payload::Decimal(v),
            Err(_) => Payload::None,
        };
    }
    if rest.is_empty()
        || !rest.bytes().all(|b| b.is_ascii_digit())
        || (rest.len() > 1 && rest.starts_with('0'))
    {
        return Payload::None;
    }
    let Ok(w) = rest.parse::<u128>() else {
        return Payload::None;
    };
    let Some(coeff) = w.checked_mul(SCALE as u128) else {
        return Payload::None;
    };
    if coeff > i128::MAX as u128 {
        return Payload::None;
    }
    let signed = coeff as i128;
    Payload::Decimal(if neg { -signed } else { signed })
}

fn is_valid_canonical_float(s: &str) -> bool {
    let rest = s.strip_prefix('-').unwrap_or(s);
    if rest.is_empty() {
        return false;
    }
    let (mant, exp_opt) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e)),
        None => (rest, None),
    };
    let (whole, frac_opt) = match mant.split_once('.') {
        Some((w, f)) => (w, Some(f)),
        None => (mant, None),
    };
    if whole.is_empty()
        || !whole.bytes().all(|b| b.is_ascii_digit())
        || (whole.len() > 1 && whole.starts_with('0'))
    {
        return false;
    }
    if let Some(frac) = frac_opt
        && (frac.is_empty() || !frac.bytes().all(|b| b.is_ascii_digit()))
    {
        return false;
    }
    if let Some(exp) = exp_opt {
        let digits = exp
            .strip_prefix('+')
            .or_else(|| exp.strip_prefix('-'))
            .unwrap_or(exp);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
    }
    true
}

pub fn try_parse_float(s: &str) -> Payload {
    if !is_valid_canonical_float(s) {
        return Payload::None;
    }
    let Ok(f) = s.parse::<f64>() else {
        return Payload::None;
    };
    if !f.is_finite() {
        return Payload::None;
    }
    Payload::Float(if f == 0.0 { 0 } else { f.to_bits() })
}

pub fn try_parse_bool(s: &str) -> Payload {
    match s {
        "true" => Payload::Bool(true),
        "false" => Payload::Bool(false),
        _ => Payload::None,
    }
}

pub fn try_parse_date(s: &str) -> Payload {
    match parse_date(s, None) {
        Ok(d) => Payload::Date(d),
        Err(_) => Payload::None,
    }
}

pub fn try_parse_timestamp(s: &str) -> Payload {
    match parse_timestamp(s, None) {
        Ok(t) => Payload::Timestamp(t),
        Err(_) => Payload::None,
    }
}
