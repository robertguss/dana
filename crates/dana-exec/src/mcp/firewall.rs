#![forbid(unsafe_code)]

use crate::db::parse_postgres_uri;
use crate::ffi::{SecretBuf, cleanse};
use crate::formats::fs_safe::read_private_secret_file;
use dana_core::firewall::{
    FirewallRules, extract_raw_uri_password, is_postgres_uri, strip_trailing_slashes,
};
pub use dana_core::firewall::{extract_pg_uri_file_paths, redacted_tags, untrusted_handle};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Debug, Default)]
pub struct FirewallContext {
    rules: FirewallRules<SecretBuf>,
}

impl FirewallContext {
    pub fn add_path(&mut self, p: &Path) {
        self.rules.add_raw_path(p);
        if let Ok(canon) = std::fs::canonicalize(p) {
            let cs = strip_trailing_slashes(&canon.to_string_lossy());
            if cs.len() > 1 {
                self.rules.add_path_str(cs);
            }
        }
    }

    pub fn add_secret_value(&mut self, secret: &[u8]) {
        self.rules.add_secret_value_with(secret, SecretBuf::new);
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
    ctx.rules.scrub_text(input, preserve_newlines)
}

#[must_use]
pub fn scrub_error(input: &str, ctx: &FirewallContext) -> String {
    ctx.rules.scrub_error(input)
}
