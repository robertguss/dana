#![forbid(unsafe_code)]

use crate::db::redact_uri_credentials;
use crate::ffi::SecretBuf;
use crate::host::{is_forbidden_scalar, sanitize_display};
use crate::ir::hex;
use crate::ir::sha256::sha256;
use std::path::PathBuf;

#[derive(Debug, Default)]
pub struct FirewallContext {
    pub host_paths: Vec<String>,
    pub literal_secrets: Vec<SecretBuf>,
}

impl FirewallContext {
    pub fn add_path(&mut self, p: &std::path::Path) {
        let raw = p.to_string_lossy().into_owned();
        if !raw.is_empty() && !self.host_paths.contains(&raw) {
            self.host_paths.push(raw);
        }
        if let Ok(canon) = std::fs::canonicalize(p) {
            let cs = canon.to_string_lossy().into_owned();
            if !cs.is_empty() && !self.host_paths.contains(&cs) {
                self.host_paths.push(cs);
            }
        }
        self.host_paths.sort_by_key(|s| std::cmp::Reverse(s.len()));
    }

    pub fn add_secret_value(&mut self, secret: &[u8]) {
        if let Ok(s) = std::str::from_utf8(secret)
            && s.len() >= 4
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

    pub fn from_host_bindings(
        workspace: &std::path::Path,
        root: Option<&PathBuf>,
        policy_paths: &[PathBuf],
        lock_path: Option<&PathBuf>,
        secret_files: &std::collections::BTreeMap<String, PathBuf>,
    ) -> Self {
        let mut ctx = Self::default();
        ctx.add_path(workspace);
        if let Some(r) = root {
            ctx.add_path(r);
        }
        for p in policy_paths {
            ctx.add_path(p);
        }
        if let Some(l) = lock_path {
            ctx.add_path(l);
        }
        for p in secret_files.values() {
            ctx.add_path(p);
            if let Ok((mut bytes, _)) = crate::formats::fs_safe::read_private_secret_file(p) {
                ctx.add_secret_value(&bytes);
                crate::ffi::cleanse(&mut bytes);
            }
        }
        for (k, v) in std::env::vars() {
            if k.starts_with("DANA_SECRET_") {
                ctx.add_secret_value(v.as_bytes());
            }
        }
        ctx
    }
}

#[must_use]
pub fn untrusted_handle(bytes: &[u8]) -> String {
    format!(
        "[UNTRUSTED_TEXT:sha256:{}:len={}]",
        hex(&sha256(bytes)),
        bytes.len()
    )
}

#[must_use]
pub fn redacted_tags(tags: &[String]) -> String {
    let mut sorted: Vec<String> = tags.to_vec();
    sorted.sort();
    sorted.dedup();
    format!("[REDACTED:{}]", sorted.join(","))
}

#[must_use]
pub fn scrub_text(input: &str, ctx: &FirewallContext, preserve_newlines: bool) -> String {
    let mut text = scrub_embedded_uris(input);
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
    while let Some(idx) = find_uri_scheme(rest) {
        out.push_str(&rest[..idx]);
        let tail = &rest[idx..];
        let end = tail
            .find(|c: char| c.is_whitespace() || matches!(c, '\'' | '\x22' | ')' | ']' | '}' | ','))
            .unwrap_or(tail.len());
        let token = &tail[..end];
        out.push_str(&redact_uri_credentials(token));
        rest = &tail[end..];
    }
    out.push_str(rest);
    out
}

fn find_uri_scheme(s: &str) -> Option<usize> {
    let p1 = s.find("postgres://");
    let p2 = s.find("postgresql://");
    match (p1, p2) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}
