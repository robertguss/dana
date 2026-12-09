#![forbid(unsafe_code)]

use super::codec::{
    MICROS_PER_DAY, MICROS_PER_HOUR, MICROS_PER_MINUTE, MICROS_PER_SECOND, normalize_float, oid,
    oid_compatible_with_base,
};
use crate::formats::parse_decimal_strict;
use dana_core::firewall::hex_nibble;
use dana_core::frontend::literal::{parse_date, parse_timestamp};
use dana_core::ir::{Base, Payload};

pub fn decode_pg_text(
    type_oid: u32,
    bytes: &[u8],
    col_name: &str,
    base: Base,
) -> Result<Payload, String> {
    if !oid_compatible_with_base(type_oid, base) {
        return Err(format!(
            "PostgreSQL column '{col_name}' unsupported type OID {type_oid} for {base:?}"
        ));
    }
    let s = std::str::from_utf8(bytes)
        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid UTF-8"))?;
    match base {
        Base::Bool => match s.trim().to_ascii_lowercase().as_str() {
            "t" | "true" => Ok(Payload::Bool(true)),
            "f" | "false" => Ok(Payload::Bool(false)),
            _ => Err(format!("PostgreSQL column '{col_name}' invalid Bool")),
        },
        Base::Int => {
            let trimmed = s.trim();
            if let Ok(n) = trimmed.parse::<i64>() {
                return Ok(Payload::Int(n));
            }
            if type_oid == oid::NUMERIC
                && let Some((whole, frac)) = trimmed.split_once('.')
                && !frac.is_empty()
                && frac.bytes().all(|b| b == b'0')
                && let Ok(n) = whole.parse::<i64>()
            {
                return Ok(Payload::Int(n));
            }
            Err(format!("PostgreSQL column '{col_name}' invalid Int"))
        }
        Base::Decimal => parse_pg_decimal_text(s.trim(), col_name).map(Payload::Decimal),
        Base::Float => {
            let trimmed = s.trim();
            let f = if type_oid == oid::FLOAT4 {
                trimmed.parse::<f32>().map(f64::from)
            } else if matches!(type_oid, oid::INT2 | oid::INT4 | oid::INT8) {
                let i = trimmed
                    .parse::<i64>()
                    .map_err(|_| format!("PostgreSQL column '{col_name}' invalid Float"))?;
                let f = i as f64;
                if (f as i128) != i128::from(i) {
                    return Err(format!(
                        "PostgreSQL integer in Float column '{col_name}' is not exact in binary64"
                    ));
                }
                Ok(f)
            } else {
                trimmed.parse::<f64>()
            }
            .map_err(|_| format!("PostgreSQL column '{col_name}' invalid Float"))?;
            normalize_float(f, col_name)
        }
        Base::Text => Ok(Payload::Text(s.to_owned())),
        Base::Bytes => decode_pg_bytea_text(s, col_name).map(Payload::Bytes),
        Base::Date => parse_date(s.trim(), None)
            .map(Payload::Date)
            .map_err(|_| format!("PostgreSQL column '{col_name}' invalid Date")),
        Base::Timestamp => parse_pg_timestamp_text(s.trim(), type_oid == oid::TIMESTAMP, col_name)
            .map(Payload::Timestamp),
        Base::Duration => parse_pg_interval_text(s.trim(), col_name).map(Payload::Duration),
    }
}

fn parse_pg_decimal_text(raw: &str, col_name: &str) -> Result<i128, String> {
    if let Some((whole, frac)) = raw.split_once('.') {
        if frac.is_empty() || !frac.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("PostgreSQL column '{col_name}' invalid Decimal"));
        }
        let trimmed_frac = frac.trim_end_matches('0');
        let normalized = if trimmed_frac.is_empty() {
            whole.to_owned()
        } else {
            format!("{whole}.{trimmed_frac}")
        };
        parse_decimal_strict(&normalized)
            .map_err(|_| format!("PostgreSQL column '{col_name}' invalid Decimal"))
    } else {
        parse_decimal_strict(raw)
            .map_err(|_| format!("PostgreSQL column '{col_name}' invalid Decimal"))
    }
}

fn decode_pg_bytea_text(s: &str, col_name: &str) -> Result<Vec<u8>, String> {
    let Some(hex) = s.strip_prefix("\\x") else {
        return Err(format!(
            "PostgreSQL column '{col_name}' expected hex-format bytea"
        ));
    };
    if !hex.len().is_multiple_of(2) {
        return Err(format!(
            "PostgreSQL column '{col_name}' odd-length bytea hex"
        ));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let b = hex.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let hi = hex_nibble(b[i])
            .ok_or_else(|| format!("PostgreSQL column '{col_name}' invalid bytea hex"))?;
        let lo = hex_nibble(b[i + 1])
            .ok_or_else(|| format!("PostgreSQL column '{col_name}' invalid bytea hex"))?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn parse_pg_timestamp_text(s: &str, naive_utc: bool, col_name: &str) -> Result<i64, String> {
    if let Ok(us) = parse_timestamp(s, None) {
        return Ok(us);
    }
    let mut normalized = s.replace(' ', "T");
    for suffix in ["+00:00", "-00:00", "+00", "-00"] {
        if let Some(stem) = normalized.strip_suffix(suffix) {
            normalized = format!("{stem}Z");
            break;
        }
    }
    if naive_utc && !normalized.ends_with('Z') {
        normalized.push('Z');
    }
    parse_timestamp(&normalized, None)
        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid UTC Timestamp"))
}

fn parse_pg_interval_text(s: &str, col_name: &str) -> Result<i64, String> {
    if s.is_empty() {
        return Err(format!("PostgreSQL column '{col_name}' invalid interval"));
    }
    if let Ok(us) = s.parse::<i64>() {
        return Ok(us);
    }
    let mut total_us = 0i64;
    let mut parts = s.split_whitespace().peekable();
    let mut parsed_any = false;
    while let Some(tok) = parts.next() {
        parsed_any = true;
        if tok.contains(':') {
            let (neg, rest) = match tok.strip_prefix('-') {
                Some(r) => (true, r),
                None => (false, tok.strip_prefix('+').unwrap_or(tok)),
            };
            let comps: Vec<&str> = rest.split(':').collect();
            if comps.len() != 3 {
                return Err(format!("PostgreSQL column '{col_name}' invalid interval"));
            }
            if comps[0].starts_with(['+', '-'])
                || comps[1].starts_with(['+', '-'])
                || comps[2].starts_with(['+', '-'])
            {
                return Err(format!("PostgreSQL column '{col_name}' invalid interval"));
            }
            let h: i64 = comps[0]
                .parse()
                .map_err(|_| format!("PostgreSQL column '{col_name}' invalid interval"))?;
            let m: i64 = comps[1]
                .parse()
                .map_err(|_| format!("PostgreSQL column '{col_name}' invalid interval"))?;
            let sec_us = parse_seconds_to_micros(comps[2], col_name)?;
            let mag = h
                .checked_mul(MICROS_PER_HOUR)
                .and_then(|hu| {
                    m.checked_mul(MICROS_PER_MINUTE)
                        .and_then(|mu| hu.checked_add(mu))
                })
                .and_then(|acc| acc.checked_add(sec_us))
                .ok_or_else(|| format!("PostgreSQL column '{col_name}' interval overflow"))?;
            let signed = if neg {
                mag.checked_neg()
                    .ok_or_else(|| format!("PostgreSQL column '{col_name}' interval overflow"))?
            } else {
                mag
            };
            total_us = total_us
                .checked_add(signed)
                .ok_or_else(|| format!("PostgreSQL column '{col_name}' interval overflow"))?;
        } else if let Some(unit) = parts.next() {
            let unit_l = unit.to_ascii_lowercase();
            let delta = match unit_l.as_str() {
                "day" | "days" => {
                    let d: i64 = tok
                        .parse()
                        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid interval"))?;
                    d.checked_mul(MICROS_PER_DAY).ok_or_else(|| {
                        format!("PostgreSQL column '{col_name}' interval overflow")
                    })?
                }
                "hour" | "hours" => {
                    let h: i64 = tok
                        .parse()
                        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid interval"))?;
                    h.checked_mul(MICROS_PER_HOUR).ok_or_else(|| {
                        format!("PostgreSQL column '{col_name}' interval overflow")
                    })?
                }
                "min" | "mins" | "minute" | "minutes" => {
                    let m: i64 = tok
                        .parse()
                        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid interval"))?;
                    m.checked_mul(MICROS_PER_MINUTE).ok_or_else(|| {
                        format!("PostgreSQL column '{col_name}' interval overflow")
                    })?
                }
                "sec" | "secs" | "second" | "seconds" => parse_seconds_to_micros(tok, col_name)?,
                _ => {
                    return Err(format!(
                        "PostgreSQL column '{col_name}' unsupported interval unit"
                    ));
                }
            };
            total_us = total_us
                .checked_add(delta)
                .ok_or_else(|| format!("PostgreSQL column '{col_name}' interval overflow"))?;
        } else {
            return Err(format!("PostgreSQL column '{col_name}' invalid interval"));
        }
    }
    if !parsed_any {
        return Err(format!("PostgreSQL column '{col_name}' invalid interval"));
    }
    Ok(total_us)
}

fn parse_seconds_to_micros(s: &str, col_name: &str) -> Result<i64, String> {
    let (neg, rest) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (whole_s, frac_s) = match rest.split_once('.') {
        Some((w, f)) => {
            if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
                return Err(format!("PostgreSQL column '{col_name}' invalid seconds"));
            }
            (w, f)
        }
        None => (rest, ""),
    };
    if whole_s.is_empty() || !whole_s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("PostgreSQL column '{col_name}' invalid seconds"));
    }
    let trimmed_frac = frac_s.trim_end_matches('0');
    if trimmed_frac.len() > 6 {
        return Err(format!(
            "PostgreSQL column '{col_name}' sub-microsecond interval precision unsupported"
        ));
    }
    let whole: i64 = whole_s
        .parse()
        .map_err(|_| format!("PostgreSQL column '{col_name}' invalid seconds"))?;
    let mut frac_us = 0i64;
    for ch in trimmed_frac.bytes() {
        frac_us = frac_us * 10 + i64::from(ch - b'0');
    }
    for _ in trimmed_frac.len()..6 {
        frac_us *= 10;
    }
    let mag = whole
        .checked_mul(MICROS_PER_SECOND)
        .and_then(|w| w.checked_add(frac_us))
        .ok_or_else(|| format!("PostgreSQL column '{col_name}' seconds overflow"))?;
    if neg {
        mag.checked_neg()
            .ok_or_else(|| format!("PostgreSQL column '{col_name}' seconds overflow"))
    } else {
        Ok(mag)
    }
}
