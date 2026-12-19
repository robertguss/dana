#![forbid(unsafe_code)]

use crate::host::{is_forbidden_scalar, sanitize_display};
pub use crate::oracle::observer::{redacted_tags, untrusted_handle};
use std::path::{Path, PathBuf};

pub const MIN_LITERAL_SECRET_LEN: usize = 12;

const _: () = {
    assert!(MIN_LITERAL_SECRET_LEN >= 8);
};

#[derive(Debug)]
pub struct FirewallRules<S: AsRef<[u8]> = Vec<u8>> {
    host_paths: Vec<String>,
    literal_secrets: Vec<S>,
}

impl<S: AsRef<[u8]>> Default for FirewallRules<S> {
    fn default() -> Self {
        Self {
            host_paths: Vec::new(),
            literal_secrets: Vec::new(),
        }
    }
}

impl<S: AsRef<[u8]>> FirewallRules<S> {
    pub fn add_raw_path(&mut self, p: &Path) {
        let raw = strip_trailing_slashes(&p.to_string_lossy());
        if should_scrub_raw_path(p, &raw) {
            self.add_path_str(raw);
        }
    }

    pub fn add_path_str(&mut self, path: String) {
        if !path.is_empty() && !self.host_paths.contains(&path) {
            self.host_paths.push(path);
            self.host_paths.sort_by_key(|s| std::cmp::Reverse(s.len()));
        }
    }

    pub fn add_secret_value_with<F>(&mut self, secret: &[u8], make: F)
    where
        F: Fn(Vec<u8>) -> S,
    {
        let Ok(s) = std::str::from_utf8(secret) else {
            return;
        };
        self.push_secret_str_with(s, &make);
        let trimmed = s.trim_end_matches(['\r', '\n']);
        if trimmed != s {
            self.push_secret_str_with(trimmed, &make);
        }
        let sanitized = sanitize_display(trimmed);
        if sanitized != trimmed {
            self.push_secret_str_with(&sanitized, &make);
        }
    }

    fn push_secret_str_with<F>(&mut self, s: &str, make: &F)
    where
        F: Fn(Vec<u8>) -> S,
    {
        if s.len() >= MIN_LITERAL_SECRET_LEN
            && !self
                .literal_secrets
                .iter()
                .any(|existing| existing.as_ref() == s.as_bytes())
        {
            self.literal_secrets.push(make(s.as_bytes().to_vec()));
            self.literal_secrets
                .sort_by_key(|v| std::cmp::Reverse(v.as_ref().len()));
        }
    }

    #[must_use]
    pub fn scrub_text(&self, input: &str, preserve_newlines: bool) -> String {
        let mut text = scrub_embedded_uris(input);
        text = scrub_bearer_headers(&text);
        for secret in &self.literal_secrets {
            if let Ok(s) = std::str::from_utf8(secret.as_ref())
                && !s.is_empty()
                && text.contains(s)
            {
                text = text.replace(s, "[REDACTED:secret]");
            }
        }
        for path in &self.host_paths {
            if !path.is_empty() && text.contains(path.as_str()) {
                text = text.replace(path.as_str(), "<host-path>");
            }
        }
        if preserve_newlines {
            sanitize_multiline(&text)
        } else {
            sanitize_display(&text)
        }
    }

    #[must_use]
    pub fn scrub_error(&self, input: &str) -> String {
        self.scrub_text(input, false)
    }
}

impl FirewallRules<Vec<u8>> {
    pub fn add_secret_value(&mut self, secret: &[u8]) {
        self.add_secret_value_with(secret, |bytes| bytes);
    }
}

#[must_use]
pub fn is_postgres_uri(raw: &str) -> bool {
    let trimmed = raw.trim();
    trimmed.starts_with("postgres://") || trimmed.starts_with("postgresql://")
}

#[must_use]
pub fn redact_uri_credentials(uri: &str) -> String {
    let mut out = if let Some(scheme_end) = uri.find("://") {
        let after = &uri[scheme_end + 3..];
        let auth_end = after.find(['/', '?', '#']).unwrap_or(after.len());
        if let Some(at) = after[..auth_end].rfind('@') {
            format!(
                "{}://[REDACTED:secret]@{}",
                &uri[..scheme_end],
                &after[at + 1..]
            )
        } else {
            uri.to_owned()
        }
    } else {
        uri.to_owned()
    };
    if let Some(q_idx) = out.find('?') {
        let prefix = &out[..=q_idx];
        let rest = &out[q_idx + 1..];
        let (query, frag) = match rest.split_once('#') {
            Some((q, f)) => (q, Some(f)),
            None => (rest, None),
        };
        let redacted_query: Vec<String> = query
            .split('&')
            .map(|pair| {
                if let Some((k, _)) = pair.split_once('=')
                    && k.eq_ignore_ascii_case("password")
                {
                    format!("{k}=[REDACTED:secret]")
                } else {
                    pair.to_owned()
                }
            })
            .collect();
        let mut rebuilt = format!("{prefix}{}", redacted_query.join("&"));
        if let Some(f) = frag {
            rebuilt.push('#');
            rebuilt.push_str(f);
        }
        out = rebuilt;
    }
    out
}

#[must_use]
pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[must_use]
pub fn strip_trailing_slashes(s: &str) -> String {
    let mut trimmed = s;
    while trimmed.len() > 1 && trimmed.ends_with('/') {
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    trimmed.to_owned()
}

#[must_use]
pub fn should_scrub_raw_path(p: &Path, raw: &str) -> bool {
    if p.is_absolute() {
        raw.len() > 1
    } else {
        raw.contains('/') && raw.len() >= 4 && !matches!(raw, "./" | "../")
    }
}

#[must_use]
pub fn extract_pg_uri_file_paths(uri: &str) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut pw_paths = Vec::new();
    let mut cert_paths = Vec::new();
    let Some((_, q_and_frag)) = uri.split_once('?') else {
        return (pw_paths, cert_paths);
    };
    let query = q_and_frag.split('#').next().unwrap_or(q_and_frag);
    for pair in query.split('&') {
        if let Some((k, v)) = pair.split_once('=')
            && !v.is_empty()
        {
            if k.eq_ignore_ascii_case("password_file") || k.eq_ignore_ascii_case("sslkey") {
                let decoded = percent_decode_lossy(v);
                if !decoded.is_empty() {
                    pw_paths.push(PathBuf::from(decoded));
                }
            } else if k.eq_ignore_ascii_case("sslrootcert") || k.eq_ignore_ascii_case("sslcert") {
                let decoded = percent_decode_lossy(v);
                if !decoded.is_empty() {
                    cert_paths.push(PathBuf::from(decoded));
                }
            }
        }
    }
    (pw_paths, cert_paths)
}

#[must_use]
pub fn extract_raw_uri_password(uri: &str) -> Option<&str> {
    let scheme_end = uri.find("://")?;
    let after = &uri[scheme_end + 3..];
    let auth_end = after.find(['/', '?', '#']).unwrap_or(after.len());
    let authority = &after[..auth_end];
    let (userinfo, _) = authority.rsplit_once('@')?;
    let (_, pass) = userinfo.split_once(':')?;
    if pass.is_empty() { None } else { Some(pass) }
}

fn percent_decode_lossy(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_nibble(bytes[i + 1]), hex_nibble(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| input.to_owned())
}

#[must_use]
pub fn sanitize_multiline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push('\n'),
            '\t' => out.push('\t'),
            '\r' => out.push_str("\\r"),
            c if c.is_control() || is_forbidden_scalar(c) => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{{{:04x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

#[must_use]
pub fn scrub_embedded_uris(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while let Some((scheme_start, scheme_end)) = find_uri_scheme(rest) {
        let open_quote = if scheme_start > 0 {
            match rest.as_bytes()[scheme_start - 1] {
                b'\x22' => Some('\x22'),
                b'\'' => Some('\''),
                _ => None,
            }
        } else {
            None
        };
        out.push_str(&rest[..scheme_start]);
        let tail = &rest[scheme_start..];
        let after_scheme = (scheme_end - scheme_start) + 3;
        let bound_end = tail
            .find(|c: char| c.is_whitespace() || open_quote == Some(c))
            .unwrap_or(tail.len());
        let chunk = &tail[..bound_end];
        let after_part = &chunk[after_scheme..];
        let path_delim = after_part.find(['/', '?', '#']).unwrap_or(after_part.len());
        const URI_STOPS: [char; 7] = ['\'', '\x22', ')', ']', '}', ',', ';'];
        const QUERY_STOPS: [char; 2] = ['\'', '\x22'];
        let scan_start = if let Some(rel_at) = after_part[..path_delim].rfind('@') {
            after_scheme + rel_at + 1
        } else {
            after_scheme
        };
        let rest_after = &chunk[scan_start..];
        let pre_stop = rest_after.find(URI_STOPS).unwrap_or(rest_after.len());
        let end = if let Some(q_rel) = rest_after[..pre_stop].find('?') {
            let q_abs = scan_start + q_rel;
            let q_stop = chunk[q_abs..]
                .find(QUERY_STOPS)
                .unwrap_or(chunk.len() - q_abs);
            q_abs + q_stop
        } else {
            scan_start + pre_stop
        };
        let token = &tail[..end];
        out.push_str(&redact_uri_full(token));
        rest = &tail[end..];
    }
    out.push_str(rest);
    out
}

fn find_uri_scheme(s: &str) -> Option<(usize, usize)> {
    let bytes = s.as_bytes();
    let mut search_from = 0usize;
    while let Some(rel) = s[search_from..].find("://") {
        let sep = search_from + rel;
        let mut start = sep;
        while start > 0 {
            let b = bytes[start - 1];
            if b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.') {
                start -= 1;
            } else {
                break;
            }
        }
        if start < sep && bytes[start].is_ascii_alphabetic() {
            return Some((start, sep));
        }
        search_from = sep + 3;
    }
    None
}

fn redact_uri_full(uri: &str) -> String {
    let base = redact_uri_credentials(uri);
    let Some(q_idx) = base.find('?') else {
        return base;
    };
    let prefix = &base[..=q_idx];
    let rest = &base[q_idx + 1..];
    let (query, frag) = match rest.split_once('#') {
        Some((q, f)) => (q, Some(f)),
        None => (rest, None),
    };
    let mut changed = false;
    let redacted_query: Vec<String> = query
        .split('&')
        .map(|pair| {
            if let Some((k, _)) = pair.split_once('=')
                && is_sensitive_query_key(k)
            {
                changed = true;
                format!("{k}=[REDACTED:secret]")
            } else {
                pair.to_owned()
            }
        })
        .collect();
    if !changed {
        return base;
    }
    let mut rebuilt = format!("{prefix}{}", redacted_query.join("&"));
    if let Some(f) = frag {
        rebuilt.push('#');
        rebuilt.push_str(f);
    }
    rebuilt
}

fn is_sensitive_query_key(k: &str) -> bool {
    k.eq_ignore_ascii_case("password")
        || k.eq_ignore_ascii_case("password_file")
        || k.eq_ignore_ascii_case("token")
        || k.eq_ignore_ascii_case("access_token")
        || k.eq_ignore_ascii_case("secret")
        || k.eq_ignore_ascii_case("api_key")
        || k.eq_ignore_ascii_case("apikey")
        || k.eq_ignore_ascii_case("auth")
}

#[must_use]
pub fn scrub_bearer_headers(input: &str) -> String {
    let lower = input.to_ascii_lowercase();
    let needle = "authorization:";
    if !lower.contains(needle) {
        return input.to_owned();
    }
    let mut out = String::with_capacity(input.len());
    let mut pos = 0usize;
    while let Some(rel) = lower[pos..].find(needle) {
        let hdr_start = pos + rel;
        let after_colon = hdr_start + needle.len();
        let bytes = input.as_bytes();
        let mut cursor = after_colon;
        while cursor < bytes.len() && matches!(bytes[cursor], b' ' | b'\t') {
            cursor += 1;
        }
        let scheme_len = if lower[cursor..].starts_with("bearer")
            && bytes
                .get(cursor + 6)
                .is_some_and(|&b| matches!(b, b' ' | b'\t'))
        {
            Some(6)
        } else if lower[cursor..].starts_with("basic")
            && bytes
                .get(cursor + 5)
                .is_some_and(|&b| matches!(b, b' ' | b'\t'))
        {
            Some(5)
        } else {
            None
        };
        if let Some(slen) = scheme_len {
            let mut tok_start = cursor + slen;
            while tok_start < bytes.len() && matches!(bytes[tok_start], b' ' | b'\t') {
                tok_start += 1;
            }
            let tok_end = input[tok_start..]
                .find(|c: char| {
                    c.is_whitespace() || matches!(c, '\'' | '\x22' | ')' | ']' | '}' | ',' | ';')
                })
                .map_or(input.len(), |off| tok_start + off);
            if tok_end > tok_start {
                out.push_str(&input[pos..tok_start]);
                out.push_str("[REDACTED:secret]");
                pos = tok_end;
            } else {
                out.push_str(&input[pos..tok_start]);
                pos = tok_start;
            }
        } else {
            out.push_str(&input[pos..after_colon]);
            pos = after_colon;
        }
    }
    out.push_str(&input[pos..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_rules_scrub_uris_bearer_secrets_and_paths() {
        let mut rules = FirewallRules::default();
        rules.add_raw_path(Path::new("/var/private/dana"));
        rules.add_secret_value(b"supersecret-token\n");
        let raw = "failed at /var/private/dana/job.dana: postgres://u:pw@db:5432/app?password=abc Authorization: Bearer tok123 supersecret-token";
        let scrubbed = rules.scrub_error(raw);
        assert!(!scrubbed.contains("/var/private/dana"));
        assert!(!scrubbed.contains("pw@"));
        assert!(!scrubbed.contains("password=abc"));
        assert!(!scrubbed.contains("tok123"));
        assert!(!scrubbed.contains("supersecret-token"));
        assert!(scrubbed.contains("<host-path>/job.dana"));
        assert!(scrubbed.contains("[REDACTED:secret]"));
    }

    #[test]
    fn short_literal_secrets_below_threshold_do_not_corrupt_text() {
        let mut rules = FirewallRules::default();
        rules.add_secret_value(b"test");
        rules.add_secret_value(b"none");
        rules.add_secret_value(b"rows");
        rules.add_secret_value(b"elevenbytes");
        rules.add_secret_value(b"twelve_bytes");
        let raw = "test none rows elevenbytes twelve_bytes postgres://u:pw@db:5432/x Authorization: Bearer abc";
        let scrubbed = rules.scrub_error(raw);
        assert!(scrubbed.contains("test none rows elevenbytes"));
        assert!(!scrubbed.contains("twelve_bytes"));
        assert!(!scrubbed.contains("pw@"));
        assert!(!scrubbed.contains("Bearer abc"));
    }
}
