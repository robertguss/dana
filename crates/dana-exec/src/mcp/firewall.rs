#![forbid(unsafe_code)]

use crate::db::parse_postgres_uri;
use crate::ffi::{SecretBuf, cleanse};
use crate::formats::fs_safe::read_private_secret_file;
use dana_core::firewall::{
    FirewallRules, extract_raw_uri_password, is_postgres_uri, strip_trailing_slashes,
};
pub use dana_core::firewall::{extract_pg_uri_file_paths, redacted_tags, untrusted_handle};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};
use std::time::SystemTime;

#[derive(Clone, Debug, PartialEq, Eq)]
struct SecretFileStamp {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: Option<SystemTime>,
}

#[derive(Debug)]
struct TrackedSecretFile {
    path: PathBuf,
    stamp: Option<SecretFileStamp>,
}

#[derive(Debug, Default)]
struct FirewallInner {
    rules: FirewallRules<SecretBuf>,
    secret_files: Vec<TrackedSecretFile>,
}

#[derive(Debug, Default)]
pub struct FirewallContext {
    inner: Mutex<FirewallInner>,
}

#[cfg(unix)]
fn stat_secret_stamp(path: &Path) -> Option<SecretFileStamp> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return None;
    }
    Some(SecretFileStamp {
        dev: meta.dev(),
        ino: meta.ino(),
        len: meta.len(),
        mtime: meta.modified().ok(),
    })
}

#[cfg(not(unix))]
fn stat_secret_stamp(path: &Path) -> Option<SecretFileStamp> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return None;
    }
    Some(SecretFileStamp {
        dev: 0,
        ino: 0,
        len: meta.len(),
        mtime: meta.modified().ok(),
    })
}

impl FirewallContext {
    pub fn add_path(&mut self, p: &Path) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        add_path_inner(&mut guard.rules, p);
    }

    pub fn add_secret_value(&mut self, secret: &[u8]) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        guard.rules.add_secret_value_with(secret, SecretBuf::new);
    }

    pub fn add_secret_file(&mut self, path: &Path) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        track_and_load_secret_file(&mut guard, path);
    }

    pub fn add_db_binding(&mut self, spec: &str) {
        let trimmed = spec.trim();
        if trimmed.is_empty() {
            return;
        }
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        if is_postgres_uri(trimmed) {
            if let Some(raw_pw) = extract_raw_uri_password(trimmed) {
                guard
                    .rules
                    .add_secret_value_with(raw_pw.as_bytes(), SecretBuf::new);
            }
            let (pw_files, cert_files) = extract_pg_uri_file_paths(trimmed);
            for path in pw_files {
                track_and_load_secret_file(&mut guard, &path);
            }
            for path in cert_files {
                add_path_inner(&mut guard.rules, &path);
            }
            if let Ok(uri) = parse_postgres_uri(trimmed) {
                if let Some(pw) = &uri.password {
                    guard
                        .rules
                        .add_secret_value_with(pw.as_bytes(), SecretBuf::new);
                }
                if let Some((pw_path, _)) = &uri.password_file_identity {
                    track_and_load_secret_file(&mut guard, pw_path);
                }
                if let Some(cert) = &uri.sslrootcert {
                    add_path_inner(&mut guard.rules, Path::new(cert));
                }
            }
        } else {
            add_path_inner(&mut guard.rules, Path::new(trimmed));
        }
    }

    pub fn refresh_secret_files(&self) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        refresh_tracked_secrets_inner(&mut guard);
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
            ctx.add_secret_file(p);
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

fn add_path_inner(rules: &mut FirewallRules<SecretBuf>, p: &Path) {
    rules.add_raw_path(p);
    if let Ok(canon) = fs::canonicalize(p) {
        let cs = strip_trailing_slashes(&canon.to_string_lossy());
        if cs.len() > 1 {
            rules.add_path_str(cs);
        }
    }
}

fn track_and_load_secret_file(inner: &mut FirewallInner, path: &Path) {
    add_path_inner(&mut inner.rules, path);
    let stamp = stat_secret_stamp(path);
    if let Ok((mut bytes, _)) = read_private_secret_file(path) {
        inner.rules.add_secret_value_with(&bytes, SecretBuf::new);
        cleanse(&mut bytes);
    }
    if let Some(existing) = inner.secret_files.iter_mut().find(|s| s.path == path) {
        existing.stamp = stamp;
    } else {
        inner.secret_files.push(TrackedSecretFile {
            path: path.to_path_buf(),
            stamp,
        });
    }
}

fn refresh_tracked_secrets_inner(inner: &mut FirewallInner) {
    let mut updates: Vec<(usize, Option<SecretFileStamp>, Vec<u8>)> = Vec::new();
    for (idx, tracked) in inner.secret_files.iter().enumerate() {
        let current = stat_secret_stamp(&tracked.path);
        if current != tracked.stamp {
            let bytes = read_private_secret_file(&tracked.path)
                .map(|(b, _)| b)
                .unwrap_or_default();
            updates.push((idx, current, bytes));
        }
    }
    for (idx, stamp, mut bytes) in updates {
        if !bytes.is_empty() {
            inner.rules.add_secret_value_with(&bytes, SecretBuf::new);
            cleanse(&mut bytes);
        }
        inner.secret_files[idx].stamp = stamp;
    }
}

#[must_use]
pub fn scrub_text(input: &str, ctx: &FirewallContext, preserve_newlines: bool) -> String {
    let mut guard = ctx.inner.lock().unwrap_or_else(PoisonError::into_inner);
    refresh_tracked_secrets_inner(&mut guard);
    guard.rules.scrub_text(input, preserve_newlines)
}

#[must_use]
pub fn scrub_error(input: &str, ctx: &FirewallContext) -> String {
    let mut guard = ctx.inner.lock().unwrap_or_else(PoisonError::into_inner);
    refresh_tracked_secrets_inner(&mut guard);
    guard.rules.scrub_error(input)
}
