#![forbid(unsafe_code)]

use crate::db::{is_postgres_uri, parse_postgres_uri, redact_uri_credentials};
use crate::ffi::{SecretBuf, cleanse};
use crate::formats::fs_safe::read_private_secret_file;
use crate::host::{is_forbidden_scalar, sanitize_display};
pub use crate::oracle::observer::{redacted_tags, untrusted_handle};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const MIN_LITERAL_SECRET_LEN: usize = 4;

#[derive(Debug, Default)]
pub struct FirewallContext {
    host_paths: Vec<String>,
    literal_secrets: Vec<SecretBuf>,
}

impl FirewallContext {
    pub fn add_path(&mut self, p: &Path) {
        let raw = strip_trailing_slashes(&p.to_string_lossy());
        if should_scrub_raw_path(p, &raw) {
            self.push_path(raw);
        }
        if let Ok(canon) = std::fs::canonicalize(p) {
            let cs = strip_trailing_slashes(&canon.to_string_lossy());
            if cs.len() > 1 {
                self.push_path(cs);
            }
        }
    }

    fn push_path(&mut self, path: String) {
        if !path.is_empty() && !self.host_paths.contains(&path) {
            self.host_paths.push(path);
            self.host_paths.sort_by_key(|s| std::cmp::Reverse(s.len()));
        }
    }

    pub fn add_secret_value(&mut self, secret: &[u8]) {
        let Ok(s) = std::str::from_utf8(secret) else {
            return;
        };
        self.push_secret_str(s);
        let trimmed = s.trim_end_matches(['\r', '\n']);
        if trimmed != s {
            self.push_secret_str(trimmed);
        }
        let sanitized = sanitize_display(trimmed);
        if sanitized != trimmed {
            self.push_secret_str(&sanitized);
        }
    }

    fn push_secret_str(&mut self, s: &str) {
        if s.len() >= MIN_LITERAL_SECRET_LEN
            && !self
                .literal_secrets
                .iter()
                .any(|existing| existing.as_bytes() == s.as_bytes())
        {
            self.literal_secrets
                .push(SecretBuf::new(s.as_bytes().to_vec()));
            self.literal_secrets
                .sort_by_key(|v| std::cmp::Reverse(v.len()));
        }
    }

    pub fn add_db_binding(&mut self, spec: &str) {
        let trimmed = spec.trim();
        if trimmed.is_empty() {
            return;
        }
        if is_postgres_uri(trimmed) {
            if let Some(raw_pw) = extract_raw_uri_password(trimmed) {
                self.add_secret_value(raw_pw.as_bytes());
            }
            let (pw_files, cert_files) = extract_pg_uri_file_paths(trimmed);
            for path in pw_files {
                self.add_path(&path);
                if let Ok((mut bytes, _)) = read_private_secret_file(&path) {
                    self.add_secret_value(&bytes);
                    cleanse(&mut bytes);
                }
            }
            for path in cert_files {
                self.add_path(&path);
            }
            if let Ok(uri) = parse_postgres_uri(trimmed) {
                if let Some(pw) = &uri.password {
                    self.add_secret_value(pw.as_bytes());
                }
                if let Some((pw_path, _)) = &uri.password_file_identity {
                    self.add_path(pw_path);
                }
                if let Some(cert) = &uri.sslrootcert {
                    self.add_path(Path::new(cert));
                }
            }
        } else {
            self.add_path(Path::new(trimmed));
        }
    }

    pub fn from_host_bindings(
        workspace_raw: &Path,
        workspace_canon: &Path,
        root: Option<&PathBuf>,
        policy_paths: &[PathBuf],
        lock_path: Option<&PathBuf>,
        db_bindings: &BTreeMap<String, String>,
        secret_files: &BTreeMap<String, PathBuf>,
    ) -> Self {
        let mut ctx = Self::default();
        ctx.add_path(workspace_raw);
        ctx.add_path(workspace_canon);
        if let Some(r) = root {
            ctx.add_path(r);
        }
        for p in policy_paths {
            ctx.add_path(p);
        }
        if let Some(l) = lock_path {
            ctx.add_path(l);
        }
        for spec in db_bindings.values() {
            ctx.add_db_binding(spec);
        }
        for p in secret_files.values() {
            ctx.add_path(p);
            if let Ok((mut bytes, _)) = read_private_secret_file(p) {
                ctx.add_secret_value(&bytes);
                cleanse(&mut bytes);
            }
        }
        for (k, v) in std::env::vars() {
            if k.starts_with("DANA_SECRET_") {
                let mut bytes = v.into_bytes();
                ctx.add_secret_value(&bytes);
                cleanse(&mut bytes);
            } else if k.starts_with("DANA_DB_") {
                ctx.add_db_binding(&v);
            }
        }
        ctx
    }
}

#[must_use]
pub fn scrub_text(input: &str, ctx: &FirewallContext, preserve_newlines: bool) -> String {
    let mut text = scrub_embedded_uris(input);
    text = scrub_bearer_headers(&text);
    for secret in &ctx.literal_secrets {
        if let Ok(s) = std::str::from_utf8(secret.as_bytes())
            && !s.is_empty()
            && text.contains(s)
        {
            text = text.replace(s, "[REDACTED:secret]");
        }
    }
    for path in &ctx.host_paths {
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
pub fn scrub_error(input: &str, ctx: &FirewallContext) -> String {
    scrub_text(input, ctx, false)
}

fn strip_trailing_slashes(s: &str) -> String {
    let mut trimmed = s;
    while trimmed.len() > 1 && trimmed.ends_with('/') {
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    trimmed.to_owned()
}

fn should_scrub_raw_path(p: &Path, raw: &str) -> bool {
    if p.is_absolute() {
        raw.len() > 1
    } else {
        raw.contains('/') && raw.len() >= 4 && !matches!(raw, "./" | "../")
    }
}

pub(crate) fn extract_pg_uri_file_paths(uri: &str) -> (Vec<PathBuf>, Vec<PathBuf>) {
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
            if k.eq_ignore_ascii_case("password_file") {
                let decoded = percent_decode_lossy(v);
                if !decoded.is_empty() {
                    pw_paths.push(PathBuf::from(decoded));
                }
            } else if k.eq_ignore_ascii_case("sslrootcert") {
                let decoded = percent_decode_lossy(v);
                if !decoded.is_empty() {
                    cert_paths.push(PathBuf::from(decoded));
                }
            }
        }
    }
    (pw_paths, cert_paths)
}

fn extract_raw_uri_password(uri: &str) -> Option<&str> {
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
            && let (Some(hi), Some(lo)) = (
                crate::db::hex_nibble(bytes[i + 1]),
                crate::db::hex_nibble(bytes[i + 2]),
            )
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

fn sanitize_multiline(s: &str) -> String {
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

fn scrub_embedded_uris(input: &str) -> String {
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
        let end = if let Some(rel_at) = after_part[..path_delim].rfind('@') {
            let after_at = after_scheme + rel_at + 1;
            let stop = chunk[after_at..]
                .find(URI_STOPS)
                .unwrap_or(chunk.len() - after_at);
            after_at + stop
        } else {
            let stop = after_part.find(URI_STOPS).unwrap_or(after_part.len());
            after_scheme + stop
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

fn scrub_bearer_headers(input: &str) -> String {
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
        if lower[cursor..].starts_with("bearer")
            && bytes
                .get(cursor + 6)
                .is_some_and(|&b| matches!(b, b' ' | b'\t'))
        {
            let mut tok_start = cursor + 6;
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
