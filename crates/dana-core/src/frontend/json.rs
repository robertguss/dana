#![forbid(unsafe_code)]
use super::literal::{parse_date, parse_duration, parse_int_lit, parse_timestamp};
use crate::ir::{Base, Code, Payload, ScalarTy, Value, unhex};
use std::collections::BTreeSet;
use std::fmt::Write as _;

const MAX_JSON_DEPTH: usize = 48;
const LBRACE: u8 = 0x7b;
const RBRACE: u8 = 0x7d;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Drop for Json {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        match self {
            Self::Array(items) => stack.append(items),
            Self::Object(entries) => {
                for (_, v) in entries.drain(..) {
                    stack.push(v);
                }
            }
            _ => {}
        }
        while let Some(mut node) = stack.pop() {
            match &mut node {
                Self::Array(items) => stack.append(items),
                Self::Object(entries) => {
                    for (_, v) in entries.drain(..) {
                        stack.push(v);
                    }
                }
                _ => {}
            }
        }
    }
}

impl Json {
    pub fn obj_get(&self, key: &str) -> Option<&Json> {
        let Json::Object(entries) = self else {
            return None;
        };
        entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    #[must_use]
    pub fn to_json_string(&self) -> String {
        let mut out = String::with_capacity(256);
        encode_json(self, &mut out);
        out
    }
}

pub fn encode_json(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Number(n) => out.push_str(n),
        Json::String(s) => write_string(out, s, true),
        Json::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                encode_json(item, out);
            }
            out.push(']');
        }
        Json::Object(entries) => {
            out.push('{');
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_string(out, k, true);
                out.push(':');
                encode_json(v, out);
            }
            out.push('}');
        }
    }
}

pub fn parse(src: &str) -> Result<Json, String> {
    let mut p = JsonParser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        depth: 0,
    };
    p.skip_ws();
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err("trailing characters after JSON value".into());
    }
    Ok(val)
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> JsonParser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err("JSON nesting exceeds maximum depth".into());
        }
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err("unexpected end of JSON".into());
        };
        self.depth += 1;
        let res = match b {
            b'n' => self.parse_lit(b"null", Json::Null),
            b't' => self.parse_lit(b"true", Json::Bool(true)),
            b'f' => self.parse_lit(b"false", Json::Bool(false)),
            b'"' => self.parse_string().map(Json::String),
            b'[' => self.parse_array(),
            LBRACE => self.parse_object(),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err("unexpected token in JSON".into()),
        };
        self.depth -= 1;
        res
    }

    fn parse_lit(&mut self, lit: &[u8], out: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(out)
        } else {
            Err("invalid JSON literal".into())
        }
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err("leading zero in JSON number".into());
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err("invalid JSON number".into()),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                return Err("expected fractional digits in JSON number".into());
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                return Err("expected exponent digits in JSON number".into());
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid UTF-8 in JSON number")?
            .to_owned();
        Ok(Json::Number(s))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err("raw control character in JSON string".into());
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated JSON escape".to_owned())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if !self.bytes[self.pos..].starts_with(b"\\u") {
                                return Err("unpaired high surrogate in JSON string".into());
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid low surrogate in JSON string".into());
                            }
                            let cp = 0x10000
                                + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| "invalid Unicode scalar".to_owned())?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err("unpaired low surrogate in JSON string".into());
                        } else {
                            let ch = char::from_u32(u32::from(code))
                                .ok_or_else(|| "invalid Unicode scalar".to_owned())?;
                            out.push(ch);
                        }
                    }
                    _ => return Err("invalid escape sequence in JSON string".into()),
                }
            } else {
                let ch = self.src[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| "EOF in string".to_owned())?;
                self.pos += ch.len_utf8();
                out.push(ch);
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("incomplete \\u escape in JSON string".into());
        }
        let hex_str = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid hex escape".to_owned())?;
        let val = u16::from_str_radix(hex_str, 16)
            .map_err(|_| "invalid hex digit in \\u escape".to_owned())?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_array(&mut self) -> Result<Json, String> {
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err("expected ',' or ']' in JSON array".into()),
            }
        }
    }

    fn parse_object(&mut self) -> Result<Json, String> {
        self.pos += 1;
        self.skip_ws();
        let mut entries = Vec::new();
        let mut seen = BTreeSet::new();
        if self.peek() == Some(RBRACE) {
            self.pos += 1;
            return Ok(Json::Object(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if !seen.insert(key.clone()) {
                return Err("duplicate JSON key in object".into());
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':' after JSON key".into());
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(RBRACE) => {
                    self.pos += 1;
                    return Ok(Json::Object(entries));
                }
                _ => return Err("expected ',' or '}' in JSON object".into()),
            }
        }
    }
}

pub fn decode_scalar(val: &Json, ty: ScalarTy) -> Result<Value, Code> {
    if matches!(val, Json::Null) {
        return if ty.nullable {
            Ok(Value(ty, Payload::None))
        } else {
            Err(Code::Decode)
        };
    }
    let payload = match (ty.base, val) {
        (Base::Int, Json::Number(raw)) => {
            if raw.contains(['.', 'e', 'E']) {
                return Err(Code::Decode);
            }
            let (neg, digits) = match raw.strip_prefix('-') {
                Some(d) => (true, d),
                None => (false, raw.as_str()),
            };
            Payload::Int(parse_int_lit(digits, neg, None).map_err(|_| Code::Decode)?)
        }
        (Base::Decimal, Json::Number(raw)) => Payload::Decimal(parse_json_decimal(raw)?),
        (Base::Float, Json::Number(raw)) => {
            let f = raw.parse::<f64>().map_err(|_| Code::Decode)?;
            if !f.is_finite() {
                return Err(Code::Decode);
            }
            Payload::Float(if f == 0.0 { 0 } else { f.to_bits() })
        }
        (Base::Bool, Json::Bool(b)) => Payload::Bool(*b),
        (Base::Text, Json::String(s)) => Payload::Text(s.clone()),
        (Base::Bytes, Json::String(s)) => Payload::Bytes(unhex(s).map_err(|_| Code::Decode)?),
        (Base::Date, Json::String(s)) => {
            Payload::Date(parse_date(s, None).map_err(|_| Code::Decode)?)
        }
        (Base::Timestamp, Json::String(s)) => {
            Payload::Timestamp(parse_timestamp(s, None).map_err(|_| Code::Decode)?)
        }
        (Base::Duration, Json::String(s)) => {
            Payload::Duration(parse_duration(s, None).map_err(|_| Code::Decode)?)
        }
        _ => return Err(Code::Decode),
    };
    let out = Value(ty, payload);
    if !out.valid() {
        return Err(Code::Decode);
    }
    Ok(out)
}

fn parse_json_decimal(raw: &str) -> Result<i128, Code> {
    let (neg, rest) = match raw.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, raw),
    };
    let (mant, exp_opt) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e)),
        None => (rest, None),
    };
    let (whole, frac) = match mant.split_once('.') {
        Some((w, f)) => (w, f),
        None => (mant, ""),
    };
    let combined = format!("{whole}{frac}");
    let sig_lead = combined.trim_start_matches('0');
    if sig_lead.is_empty() {
        return Ok(0);
    }
    let sig = sig_lead.trim_end_matches('0');
    if sig.len() > 39 {
        return Err(Code::Decode);
    }
    let exp = match exp_opt {
        Some(e) => e.parse::<i64>().map_err(|_| Code::Decode)?,
        None => 0i64,
    };
    let trailing_zeros = i64::try_from(sig_lead.len() - sig.len()).map_err(|_| Code::Decode)?;
    let frac_len = i64::try_from(frac.len()).map_err(|_| Code::Decode)?;
    let scale_shift = 18i64
        .checked_add(exp)
        .and_then(|v| v.checked_add(trailing_zeros))
        .and_then(|v| v.checked_sub(frac_len))
        .ok_or(Code::Decode)?;
    if !(0..=38).contains(&scale_shift) {
        return Err(Code::Decode);
    }
    let mut coeff = sig.parse::<u128>().map_err(|_| Code::Decode)?;
    for _ in 0..scale_shift {
        coeff = coeff.checked_mul(10).ok_or(Code::Decode)?;
    }
    if coeff > i128::MAX as u128 {
        return Err(Code::Decode);
    }
    let signed = coeff as i128;
    Ok(if neg { -signed } else { signed })
}

pub fn write_string(out: &mut String, s: &str, escape_for_display: bool) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20
                || c == '\x7f'
                || (escape_for_display && crate::host::is_forbidden_scalar(c)) =>
            {
                let u = c as u32;
                if u <= 0xFFFF {
                    let _ = write!(out, "\\u{u:04x}");
                } else {
                    let adj = u - 0x10000;
                    let hi = 0xD800 + (adj >> 10);
                    let lo = 0xDC00 + (adj & 0x3FF);
                    let _ = write!(out, "\\u{hi:04x}\\u{lo:04x}");
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
