#![forbid(unsafe_code)]

use crate::db::SqlParam;
use crate::formats::{
    format_date_iso, format_decimal_canonical, format_float_canonical, format_timestamp_iso,
    parse_decimal_strict,
};
use dana_core::firewall::hex_nibble;
use dana_core::frontend::literal::{parse_date, parse_timestamp};
use dana_core::host::lock::NativeType;
use dana_core::ir::bigint::BigInt;
use dana_core::ir::{Base, Payload, ScalarTy};

pub mod oid {
    pub const BOOL: u32 = 16;
    pub const BYTEA: u32 = 17;
    pub const CHAR: u32 = 18;
    pub const NAME: u32 = 19;
    pub const INT8: u32 = 20;
    pub const INT2: u32 = 21;
    pub const INT4: u32 = 23;
    pub const TEXT: u32 = 25;
    pub const FLOAT4: u32 = 700;
    pub const FLOAT8: u32 = 701;
    pub const VARCHAR: u32 = 1043;
    pub const DATE: u32 = 1082;
    pub const TIMESTAMP: u32 = 1114;
    pub const TIMESTAMPTZ: u32 = 1184;
    pub const INTERVAL: u32 = 1186;
    pub const NUMERIC: u32 = 1700;
}

const PG_EPOCH_DAYS: i64 = 10_957;
const MICROS_PER_SECOND: i64 = 1_000_000;
const MICROS_PER_MINUTE: i64 = 60 * MICROS_PER_SECOND;
const MICROS_PER_HOUR: i64 = 60 * MICROS_PER_MINUTE;
const MICROS_PER_DAY: i64 = 24 * MICROS_PER_HOUR;
const PG_EPOCH_MICROS: i64 = PG_EPOCH_DAYS * MICROS_PER_DAY;
const MIN_ISO_DAY: i64 = -719_162;
const MAX_ISO_DAY: i64 = 2_932_896;

#[must_use]
pub fn oid_matches_native_type(type_oid: u32, nt: NativeType) -> bool {
    match nt {
        NativeType::Bigint => type_oid == oid::INT8,
        NativeType::Integer => type_oid == oid::INT4,
        NativeType::Smallint => type_oid == oid::INT2,
        NativeType::Numeric | NativeType::NumericSized { .. } => type_oid == oid::NUMERIC,
        NativeType::Double => type_oid == oid::FLOAT8,
        NativeType::Real => type_oid == oid::FLOAT4,
        NativeType::Boolean => type_oid == oid::BOOL,
        NativeType::Text => matches!(type_oid, oid::TEXT | oid::VARCHAR),
        NativeType::TextSized(_) => type_oid == oid::VARCHAR,
        NativeType::Bytea => type_oid == oid::BYTEA,
        NativeType::Blob => false,
        NativeType::Date => type_oid == oid::DATE,
        NativeType::Timestamptz | NativeType::TimestamptzSized(_) => type_oid == oid::TIMESTAMPTZ,
        NativeType::DurationUs => matches!(type_oid, oid::INT8 | oid::INTERVAL),
    }
}

#[must_use]
pub fn native_type_from_pg_oid(type_oid: u32) -> Option<NativeType> {
    match type_oid {
        oid::INT8 => Some(NativeType::Bigint),
        oid::INT4 => Some(NativeType::Integer),
        oid::INT2 => Some(NativeType::Smallint),
        oid::NUMERIC => Some(NativeType::Numeric),
        oid::FLOAT8 => Some(NativeType::Double),
        oid::FLOAT4 => Some(NativeType::Real),
        oid::BOOL => Some(NativeType::Boolean),
        oid::TEXT | oid::VARCHAR => Some(NativeType::Text),
        oid::BYTEA => Some(NativeType::Bytea),
        oid::DATE => Some(NativeType::Date),
        oid::TIMESTAMPTZ => Some(NativeType::Timestamptz),
        oid::INTERVAL => Some(NativeType::DurationUs),
        _ => None,
    }
}

#[must_use]
pub fn oid_compatible_with_base(type_oid: u32, base: Base) -> bool {
    if type_oid == 0 {
        return true;
    }
    match base {
        Base::Bool => type_oid == oid::BOOL,
        Base::Int => matches!(type_oid, oid::INT2 | oid::INT4 | oid::INT8 | oid::NUMERIC),
        Base::Decimal => matches!(type_oid, oid::NUMERIC | oid::INT2 | oid::INT4 | oid::INT8),
        Base::Float => matches!(
            type_oid,
            oid::FLOAT4 | oid::FLOAT8 | oid::INT2 | oid::INT4 | oid::INT8
        ),
        Base::Text => matches!(type_oid, oid::TEXT | oid::VARCHAR | oid::CHAR | oid::NAME),
        Base::Bytes => type_oid == oid::BYTEA,
        Base::Date => type_oid == oid::DATE,
        Base::Timestamp => type_oid == oid::TIMESTAMPTZ,
        Base::Duration => matches!(type_oid, oid::INT8 | oid::INTERVAL),
    }
}

#[must_use]
pub fn pg_binary_supported(type_oid: u32, base: Base) -> bool {
    matches!(
        (type_oid, base),
        (oid::BOOL, Base::Bool)
            | (oid::INT2 | oid::INT4 | oid::INT8 | oid::NUMERIC, Base::Int)
            | (oid::FLOAT4 | oid::FLOAT8, Base::Float)
            | (
                oid::NUMERIC | oid::INT2 | oid::INT4 | oid::INT8,
                Base::Decimal
            )
            | (oid::TEXT | oid::VARCHAR, Base::Text)
            | (oid::BYTEA, Base::Bytes)
            | (oid::DATE, Base::Date)
            | (oid::TIMESTAMPTZ, Base::Timestamp)
            | (oid::INT8 | oid::INTERVAL, Base::Duration)
    )
}

pub fn encode_pg_param(param: &SqlParam, param_oid: u32) -> (i16, Option<Vec<u8>>) {
    match param {
        SqlParam::Null => (0, None),
        SqlParam::Bool(b) => (
            0,
            Some(if *b {
                b"true".to_vec()
            } else {
                b"false".to_vec()
            }),
        ),
        SqlParam::Int(i) => (0, Some(i.to_string().into_bytes())),
        SqlParam::Decimal(d) => (0, Some(format_decimal_canonical(*d).into_bytes())),
        SqlParam::Float(bits) => (0, Some(format_float_canonical(*bits).into_bytes())),
        SqlParam::Text(s) => (0, Some(s.as_bytes().to_vec())),
        SqlParam::Bytes(bs) => (1, Some(bs.clone())),
        SqlParam::Date(days) => (0, Some(format_date_iso(*days).into_bytes())),
        SqlParam::Timestamp(us) => (0, Some(format_timestamp_iso(*us).into_bytes())),
        SqlParam::Duration(us) => {
            if param_oid == oid::INTERVAL {
                (0, Some(format_pg_interval(*us).into_bytes()))
            } else {
                (0, Some(us.to_string().into_bytes()))
            }
        }
    }
}

pub fn format_pg_interval(micros: i64) -> String {
    let sign = if micros < 0 { "-" } else { "" };
    let abs = micros.unsigned_abs();
    let secs = abs / 1_000_000;
    let rem_us = abs % 1_000_000;
    if rem_us == 0 {
        format!("{sign}{secs} seconds")
    } else {
        format!("{sign}{secs}.{rem_us:06} seconds")
    }
}

pub fn decode_pg_cell(
    type_oid: u32,
    format_code: i16,
    raw: Option<&[u8]>,
    col_name: &str,
    ty: ScalarTy,
) -> Result<Payload, String> {
    let Some(bytes) = raw else {
        return if ty.nullable {
            Ok(Payload::None)
        } else {
            Err(format!(
                "unexpected NULL in non-nullable PostgreSQL column '{col_name}'"
            ))
        };
    };
    if format_code == 1 {
        decode_pg_binary(type_oid, bytes, col_name, ty.base)
    } else {
        decode_pg_text(type_oid, bytes, col_name, ty.base)
    }
}

pub fn decode_pg_binary(
    type_oid: u32,
    bytes: &[u8],
    col_name: &str,
    base: Base,
) -> Result<Payload, String> {
    let invalid = || format!("PostgreSQL column '{col_name}' invalid binary value for {base:?}");
    match (type_oid, base) {
        (oid::BOOL, Base::Bool) => match bytes {
            [0] => Ok(Payload::Bool(false)),
            [1] => Ok(Payload::Bool(true)),
            _ => Err(invalid()),
        },
        (oid::INT2, Base::Int) => {
            let arr: [u8; 2] = bytes.try_into().map_err(|_| invalid())?;
            Ok(Payload::Int(i64::from(i16::from_be_bytes(arr))))
        }
        (oid::INT4, Base::Int) => {
            let arr: [u8; 4] = bytes.try_into().map_err(|_| invalid())?;
            Ok(Payload::Int(i64::from(i32::from_be_bytes(arr))))
        }
        (oid::INT8, Base::Int) => {
            let arr: [u8; 8] = bytes.try_into().map_err(|_| invalid())?;
            Ok(Payload::Int(i64::from_be_bytes(arr)))
        }
        (oid::NUMERIC, Base::Int) => {
            let n = decode_binary_numeric_i64(bytes).ok_or_else(|| {
                format!("PostgreSQL column '{col_name}' numeric integer overflow or non-integer")
            })?;
            Ok(Payload::Int(n))
        }
        (oid::NUMERIC, Base::Decimal) => {
            let coeff = decode_binary_numeric(bytes).ok_or_else(invalid)?;
            Ok(Payload::Decimal(coeff))
        }
        (oid::INT2, Base::Decimal) => {
            let arr: [u8; 2] = bytes.try_into().map_err(|_| invalid())?;
            let v = i128::from(i16::from_be_bytes(arr)) * dana_core::oracle::scalar::SCALE;
            Ok(Payload::Decimal(v))
        }
        (oid::INT4, Base::Decimal) => {
            let arr: [u8; 4] = bytes.try_into().map_err(|_| invalid())?;
            let v = i128::from(i32::from_be_bytes(arr)) * dana_core::oracle::scalar::SCALE;
            Ok(Payload::Decimal(v))
        }
        (oid::INT8, Base::Decimal) => {
            let arr: [u8; 8] = bytes.try_into().map_err(|_| invalid())?;
            let v = i128::from(i64::from_be_bytes(arr))
                .checked_mul(dana_core::oracle::scalar::SCALE)
                .ok_or_else(invalid)?;
            Ok(Payload::Decimal(v))
        }
        (oid::FLOAT4, Base::Float) => {
            let arr: [u8; 4] = bytes.try_into().map_err(|_| invalid())?;
            let f = f64::from(f32::from_be_bytes(arr));
            normalize_float(f, col_name)
        }
        (oid::FLOAT8, Base::Float) => {
            let arr: [u8; 8] = bytes.try_into().map_err(|_| invalid())?;
            let f = f64::from_be_bytes(arr);
            normalize_float(f, col_name)
        }
        (oid::TEXT | oid::VARCHAR | oid::CHAR | oid::NAME, Base::Text) => {
            let s = std::str::from_utf8(bytes).map_err(|_| invalid())?;
            Ok(Payload::Text(s.to_owned()))
        }
        (oid::BYTEA, Base::Bytes) => Ok(Payload::Bytes(bytes.to_vec())),
        (oid::DATE, Base::Date) => {
            let arr: [u8; 4] = bytes.try_into().map_err(|_| invalid())?;
            let pg_days = i32::from_be_bytes(arr);
            if matches!(pg_days, i32::MIN | i32::MAX) {
                return Err(invalid());
            }
            let days = i64::from(pg_days) + PG_EPOCH_DAYS;
            if !(MIN_ISO_DAY..=MAX_ISO_DAY).contains(&days) {
                return Err(invalid());
            }
            Ok(Payload::Date(days as i32))
        }
        (oid::TIMESTAMPTZ, Base::Timestamp) => {
            let arr: [u8; 8] = bytes.try_into().map_err(|_| invalid())?;
            let pg_us = i64::from_be_bytes(arr);
            if matches!(pg_us, i64::MIN | i64::MAX) {
                return Err(invalid());
            }
            let unix_us = pg_us.checked_add(PG_EPOCH_MICROS).ok_or_else(invalid)?;
            let day = unix_us.div_euclid(MICROS_PER_DAY);
            if !(MIN_ISO_DAY..=MAX_ISO_DAY).contains(&day) {
                return Err(invalid());
            }
            Ok(Payload::Timestamp(unix_us))
        }
        (oid::INT8, Base::Duration) => {
            let arr: [u8; 8] = bytes.try_into().map_err(|_| invalid())?;
            Ok(Payload::Duration(i64::from_be_bytes(arr)))
        }
        (oid::INTERVAL, Base::Duration) => {
            if bytes.len() != 16 {
                return Err(invalid());
            }
            let us = i64::from_be_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            let days = i64::from(i32::from_be_bytes([
                bytes[8], bytes[9], bytes[10], bytes[11],
            ]));
            let months = i32::from_be_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
            if months != 0 {
                return Err(format!(
                    "PostgreSQL column '{col_name}' interval with non-zero months cannot convert losslessly to Duration"
                ));
            }
            let total = days
                .checked_mul(MICROS_PER_DAY)
                .and_then(|d| us.checked_add(d))
                .ok_or_else(invalid)?;
            Ok(Payload::Duration(total))
        }
        _ => Err(invalid()),
    }
}

pub fn decode_binary_numeric_scaled_bigint(bytes: &[u8]) -> Option<BigInt> {
    decode_binary_numeric(bytes).map(BigInt::from)
}

pub fn decode_binary_numeric(bytes: &[u8]) -> Option<i128> {
    let [n1, n2, w1, w2, s1, s2, _d1, _d2, digits @ ..] = bytes else {
        return None;
    };
    let count = usize::from(u16::from_be_bytes([*n1, *n2]));
    let weight = i32::from(i16::from_be_bytes([*w1, *w2]));
    let negative = match u16::from_be_bytes([*s1, *s2]) {
        0x0000 => false,
        0x4000 => true,
        _ => return None,
    };
    if digits.len() != count * 2 {
        return None;
    }
    let mut acc: u128 = 0;
    for (i, pair) in digits.as_chunks::<2>().0.iter().enumerate() {
        let digit = u128::from(u16::from_be_bytes([pair[0], pair[1]]));
        if digit >= 10_000 {
            return None;
        }
        if digit == 0 {
            continue;
        }
        let exponent = 4 * (weight - i32::try_from(i).ok()?);
        let scaled_exponent = exponent + 18;
        let term = if scaled_exponent >= 0 {
            let exp = u32::try_from(scaled_exponent).ok()?;
            if exp > 38 {
                return None;
            }
            let pow = 10u128.checked_pow(exp)?;
            digit.checked_mul(pow)?
        } else {
            let neg_exp = scaled_exponent.unsigned_abs();
            if neg_exp > 38 {
                return None;
            }
            let divisor = 10u128.checked_pow(neg_exp)?;
            if digit % divisor != 0 {
                return None;
            }
            digit / divisor
        };
        acc = acc.checked_add(term)?;
    }
    if acc > i128::MAX as u128 {
        return None;
    }
    let signed = acc as i128;
    Some(if negative { -signed } else { signed })
}

pub fn decode_binary_numeric_i64(bytes: &[u8]) -> Option<i64> {
    let [n1, n2, w1, w2, s1, s2, _d1, _d2, digits @ ..] = bytes else {
        return None;
    };
    let count = usize::from(u16::from_be_bytes([*n1, *n2]));
    let weight = i32::from(i16::from_be_bytes([*w1, *w2]));
    let negative = match u16::from_be_bytes([*s1, *s2]) {
        0x0000 => false,
        0x4000 => true,
        _ => return None,
    };
    if digits.len() != count * 2 {
        return None;
    }
    let mut mag: i128 = 0;
    for (i, pair) in digits.as_chunks::<2>().0.iter().enumerate() {
        let digit = i128::from(u16::from_be_bytes([pair[0], pair[1]]));
        if digit >= 10_000 {
            return None;
        }
        if digit == 0 {
            continue;
        }
        let exponent = 4 * (weight - i32::try_from(i).ok()?);
        if exponent < 0 {
            return None;
        }
        let pow = 10i128.checked_pow(u32::try_from(exponent).ok()?)?;
        let term = digit.checked_mul(pow)?;
        mag = mag.checked_add(term)?;
    }
    let signed = if negative { mag.checked_neg()? } else { mag };
    i64::try_from(signed).ok()
}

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
        Base::Timestamp => parse_pg_timestamp_text(s.trim(), col_name).map(Payload::Timestamp),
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

fn normalize_float(f: f64, col_name: &str) -> Result<Payload, String> {
    if !f.is_finite() {
        return Err(format!(
            "PostgreSQL column '{col_name}' contains non-finite float"
        ));
    }
    Ok(Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }))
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

fn parse_pg_timestamp_text(s: &str, col_name: &str) -> Result<i64, String> {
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
