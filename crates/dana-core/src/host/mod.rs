#![forbid(unsafe_code)]
pub mod lock;
pub mod lock_fmt;
mod lock_parse;
pub mod policy;

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostError {
    pub line: usize,
    pub message: String,
}

impl HostError {
    pub fn new(line: usize, message: impl Into<String>) -> Self {
        Self {
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let clean = sanitize_display(&self.message);
        if self.line == 0 {
            write!(f, "{clean}")
        } else {
            write!(f, "line {}: {clean}", self.line)
        }
    }
}

impl std::error::Error for HostError {}

pub fn is_forbidden_scalar(c: char) -> bool {
    let u = c as u32;
    if u < 128 {
        return (u < 32 && !matches!(u, 9 | 10 | 13)) || u == 127;
    }
    matches!(
        u,
        0x0080..=0x009F
            | 0x00AD
            | 0x034F
            | 0x061C
            | 0x115F..=0x1160
            | 0x17B4..=0x17B5
            | 0x180B..=0x180F
            | 0x200B..=0x200F
            | 0x2028..=0x202E
            | 0x2060..=0x206F
            | 0x3164
            | 0xFE00..=0xFE0F
            | 0xFEFF
            | 0xFFA0
            | 0xFFF0..=0xFFFB
            | 0x1BCA0..=0x1BCA3
            | 0x1D173..=0x1D17A
            | 0xE0000..=0xE0FFF
    )
}

pub fn validate_source_utf8(bytes: &[u8]) -> Result<&str, usize> {
    let text = std::str::from_utf8(bytes).map_err(|e| e.valid_up_to())?;
    for (idx, ch) in text.char_indices() {
        if is_forbidden_scalar(ch) {
            return Err(idx);
        }
    }
    Ok(text)
}

pub fn is_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

pub fn has_no_controls(s: &str) -> bool {
    !s.is_empty() && !s.chars().any(|c| c.is_control() || is_forbidden_scalar(c))
}

pub fn sanitize_display(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() || is_forbidden_scalar(c) => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{{{:04x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

pub const SUPPORTED_FILE_EXTS: [&str; 9] = [
    ".csv.gz", ".tsv.gz", ".csv.zst", ".tsv.zst", ".parquet", ".jsonl", ".json", ".csv", ".tsv",
];

pub fn is_valid_rel_path(path: &str) -> bool {
    has_no_controls(path)
        && !path.starts_with('/')
        && !path.contains('\\')
        && !path.split('/').any(|seg| matches!(seg, "" | "." | ".."))
}

pub fn is_valid_path_segment_fragment(val: &str) -> bool {
    !val.is_empty()
        && !matches!(val, "." | "..")
        && val
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

pub fn split_supported_file_ext(path: &str) -> Option<(&str, &'static str)> {
    SUPPORTED_FILE_EXTS
        .iter()
        .find_map(|&ext| path.strip_suffix(ext).map(|prefix| (prefix, ext)))
}

pub fn is_supported_file_path(path: &str) -> bool {
    if !is_valid_rel_path(path) || path.contains('*') {
        return false;
    }
    let leaf = path.rsplit('/').next().unwrap_or(path);
    split_supported_file_ext(leaf).is_some_and(|(stem, _)| !stem.is_empty())
}

pub fn is_supported_file_pattern(path: &str) -> bool {
    if !is_valid_rel_path(path) {
        return false;
    }
    let leaf = path.rsplit('/').next().unwrap_or(path);
    let Some((stem, _)) = split_supported_file_ext(leaf) else {
        return false;
    };
    if stem.is_empty() {
        return false;
    }
    for seg in path.split('/') {
        let stars = seg.bytes().filter(|&b| b == b'*').count();
        if stars > 1 {
            return false;
        }
    }
    true
}

pub fn match_single_segment_pattern(pattern: &str, concrete: &str) -> bool {
    if !is_supported_file_pattern(pattern) || !is_supported_file_path(concrete) {
        return false;
    }
    if !pattern.contains('*') {
        return pattern == concrete;
    }
    let p_segs: Vec<&str> = pattern.split('/').collect();
    let c_segs: Vec<&str> = concrete.split('/').collect();
    if p_segs.len() != c_segs.len() {
        return false;
    }
    for (p_seg, c_seg) in p_segs.iter().zip(c_segs.iter()) {
        if let Some((pre, suf)) = p_seg.split_once('*') {
            if c_seg.len() <= pre.len() + suf.len() {
                return false;
            }
            if !c_seg.starts_with(pre) || !c_seg.ends_with(suf) {
                return false;
            }
        } else if p_seg != c_seg {
            return false;
        }
    }
    true
}

pub fn is_valid_digest_hex(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub(crate) struct Scanner<'a> {
    pub(crate) src: &'a str,
    pub(crate) pos: usize,
    pub(crate) line: usize,
}

impl<'a> Scanner<'a> {
    pub(crate) fn new(src: &'a str, line: usize) -> Self {
        Self { src, pos: 0, line }
    }

    pub(crate) fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    pub(crate) fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    pub(crate) fn peek_byte(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    pub(crate) fn skip_hspace(&mut self) {
        while let Some(b) = self.peek_byte() {
            if b == b' ' || b == b'\t' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    pub(crate) fn skip_ws(&mut self) {
        while let Some(b) = self.peek_byte() {
            match b {
                b' ' | b'\t' | b'\r' => self.pos += 1,
                b'\n' => {
                    self.pos += 1;
                    self.line += 1;
                }
                _ => break,
            }
        }
    }

    pub(crate) fn eat_byte(&mut self, expected: u8) -> bool {
        if self.peek_byte() == Some(expected) {
            if expected == b'\n' {
                self.line += 1;
            }
            self.pos += 1;
            true
        } else {
            false
        }
    }

    pub(crate) fn expect_byte(&mut self, expected: u8) -> Result<(), HostError> {
        if self.eat_byte(expected) {
            Ok(())
        } else {
            Err(HostError::new(
                self.line,
                format!("expected '{}'", expected as char),
            ))
        }
    }

    pub(crate) fn read_ident(&mut self) -> Result<&'a str, HostError> {
        let start = self.pos;
        let bytes = self.src.as_bytes();
        let Some(&first) = bytes.get(self.pos) else {
            return Err(HostError::new(self.line, "expected identifier"));
        };
        if !(first.is_ascii_alphabetic() || first == b'_') {
            return Err(HostError::new(self.line, "expected identifier"));
        }
        self.pos += 1;
        while let Some(&b) = bytes.get(self.pos) {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(&self.src[start..self.pos])
    }

    pub(crate) fn read_string(&mut self) -> Result<String, HostError> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        let mut chars = self.src[self.pos..].char_indices();
        while let Some((offset, ch)) = chars.next() {
            if ch == '"' {
                self.pos += offset + 1;
                return Ok(out);
            }
            if (ch as u32) < 32 {
                return Err(HostError::new(self.line, "raw control character in string"));
            }
            if ch == '\\' {
                let Some((_, esc)) = chars.next() else {
                    return Err(HostError::new(self.line, "unterminated escape in string"));
                };
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '$' => out.push('$'),
                    _ => return Err(HostError::new(self.line, "invalid escape in string")),
                }
            } else if ch == '$' && self.src[self.pos + offset + 1..].starts_with('{') {
                return Err(HostError::new(
                    self.line,
                    "interpolation not allowed in host metadata string",
                ));
            } else {
                out.push(ch);
            }
        }
        Err(HostError::new(self.line, "unterminated string literal"))
    }

    pub(crate) fn read_nonneg_usize(&mut self) -> Result<usize, HostError> {
        let start = self.pos;
        let bytes = self.src.as_bytes();
        let Some(&first) = bytes.get(self.pos) else {
            return Err(HostError::new(self.line, "expected non-negative integer"));
        };
        if !first.is_ascii_digit() {
            return Err(HostError::new(self.line, "expected non-negative integer"));
        }
        self.pos += 1;
        if first == b'0' {
            if bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return Err(HostError::new(self.line, "leading zero in integer"));
            }
            return Ok(0);
        }
        while let Some(&b) = bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        self.src[start..self.pos]
            .parse::<usize>()
            .map_err(|_| HostError::new(self.line, "integer out of range"))
    }

    pub(crate) fn read_pos_usize(&mut self) -> Result<usize, HostError> {
        let start = self.pos;
        let bytes = self.src.as_bytes();
        let Some(&first) = bytes.get(self.pos) else {
            return Err(HostError::new(self.line, "expected positive integer"));
        };
        if !first.is_ascii_digit() || first == b'0' {
            return Err(HostError::new(self.line, "expected positive integer"));
        }
        self.pos += 1;
        while let Some(&b) = bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if bytes
            .get(self.pos)
            .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        {
            return Err(HostError::new(self.line, "invalid integer token"));
        }
        self.src[start..self.pos]
            .parse::<usize>()
            .map_err(|_| HostError::new(self.line, "integer out of range"))
    }
}
