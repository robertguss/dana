#![forbid(unsafe_code)]
pub mod lock;
pub mod lock_fmt;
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

pub fn is_valid_rel_path(path: &str) -> bool {
    has_no_controls(path)
        && !path.starts_with('/')
        && !path.contains('\\')
        && !path.split('/').any(|seg| matches!(seg, "" | "." | ".."))
}

pub fn is_supported_file_path(path: &str) -> bool {
    const EXTS: [&str; 9] = [
        ".csv.gz", ".tsv.gz", ".csv.zst", ".tsv.zst", ".parquet", ".jsonl", ".json", ".csv", ".tsv",
    ];
    if !is_valid_rel_path(path) {
        return false;
    }
    let leaf = path.rsplit('/').next().unwrap_or(path);
    EXTS.iter()
        .find_map(|ext| leaf.strip_suffix(ext))
        .is_some_and(|stem| !stem.is_empty())
}

pub fn is_valid_https_host(host: &str) -> bool {
    if host.is_empty() || host.len() > 253 {
        return false;
    }
    if !host
        .bytes()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'.' || b == b'-')
    {
        return false;
    }
    let labels: Vec<&str> = host.split('.').collect();
    if labels.len() < 2 {
        return false;
    }
    for label in &labels {
        if label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-') {
            return false;
        }
    }
    let tld = labels[labels.len() - 1];
    !tld.bytes().all(|b| b.is_ascii_digit())
        && !matches!(tld, "localhost" | "local" | "internal" | "invalid")
}

fn decode_hex_pair(hi: u8, lo: u8) -> Option<u8> {
    let h = match hi {
        b'0'..=b'9' => hi - b'0',
        b'a'..=b'f' => hi - b'a' + 10,
        b'A'..=b'F' => hi - b'A' + 10,
        _ => return None,
    };
    let l = match lo {
        b'0'..=b'9' => lo - b'0',
        b'a'..=b'f' => lo - b'a' + 10,
        b'A'..=b'F' => lo - b'A' + 10,
        _ => return None,
    };
    Some((h << 4) | l)
}

pub fn is_valid_https_path(path: &str) -> bool {
    if !path.starts_with('/') {
        return false;
    }
    if !path
        .bytes()
        .all(|b| (0x21..=0x7E).contains(&b) && !matches!(b, b'\\' | b'?' | b'#' | b'@'))
    {
        return false;
    }
    if path == "/" {
        return true;
    }
    for seg in path[1..].split('/') {
        if matches!(seg, "" | "." | "..") {
            return false;
        }
        let sb = seg.as_bytes();
        let mut decoded = Vec::with_capacity(sb.len());
        let mut i = 0;
        while i < sb.len() {
            if sb[i] == b'%' {
                if i + 2 >= sb.len() {
                    return false;
                }
                let Some(byte) = decode_hex_pair(sb[i + 1], sb[i + 2]) else {
                    return false;
                };
                if byte <= 0x20 || byte == 0x7F || matches!(byte, b'/' | b'\\') {
                    return false;
                }
                decoded.push(byte);
                i += 3;
            } else {
                decoded.push(sb[i]);
                i += 1;
            }
        }
        if decoded.as_slice() == b"." || decoded.as_slice() == b".." {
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
