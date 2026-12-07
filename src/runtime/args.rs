#![forbid(unsafe_code)]

use crate::db::redact_uri_credentials;
use crate::ffi::SecretBuf;
use crate::formats::parquet::ParquetCompression;
use crate::host::lock::{SchemaLock, parse_lock};
use crate::host::policy::{Policy, intersect_policies, parse_policy};
use crate::host::sanitize_display;
use std::collections::BTreeMap;
use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct RunConfig {
    pub file: PathBuf,
    pub policy: Policy,
    pub lock: Option<SchemaLock>,
    pub root: Option<PathBuf>,
    pub db_bindings: BTreeMap<String, String>,
    pub secret_files: BTreeMap<String, PathBuf>,
    pub allow_export: bool,
    pub parquet_compression: ParquetCompression,
}

impl fmt::Debug for RunConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let redacted_dbs: BTreeMap<&String, String> = self
            .db_bindings
            .iter()
            .map(|(k, v)| (k, redact_uri_credentials(v)))
            .collect();
        f.debug_struct("RunConfig")
            .field("file", &self.file)
            .field("policy", &self.policy)
            .field("lock", &self.lock)
            .field("root", &self.root)
            .field("db_bindings", &redacted_dbs)
            .field("secret_files", &self.secret_files)
            .field("allow_export", &self.allow_export)
            .field("parquet_compression", &self.parquet_compression)
            .finish()
    }
}

fn parse_kv_str(arg: &str, flag: &str) -> Result<(String, String), String> {
    let Some((k, v)) = arg.split_once('=') else {
        return Err(format!("expected NAME=VALUE after {flag}"));
    };
    if k.is_empty() || v.is_empty() {
        return Err(format!("empty name or value after {flag}"));
    }
    Ok((k.to_owned(), v.to_owned()))
}

fn parse_kv_pair(arg: &str, flag: &str) -> Result<(String, PathBuf), String> {
    let Some((k, v)) = arg.split_once('=') else {
        return Err(format!("expected NAME=PATH after {flag}"));
    };
    if k.is_empty() || v.is_empty() {
        return Err(format!("empty name or path after {flag}"));
    }
    Ok((k.to_owned(), PathBuf::from(v)))
}

pub(super) fn collect_env_bindings(prefix: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in env::vars() {
        if let Some(rest) = k.strip_prefix(prefix)
            && !rest.is_empty()
        {
            out.insert(rest.to_owned(), v);
        }
    }
    out
}

pub(super) fn lookup_env_binding(
    env_map: &BTreeMap<String, String>,
    name: &str,
) -> Result<Option<String>, String> {
    if let Some(exact) = env_map.get(name) {
        let upper = name.to_ascii_uppercase();
        if let Some(up_val) = env_map.get(&upper)
            && up_val != exact
        {
            return Err(format!("conflicting environment bindings for '{name}'"));
        }
        return Ok(Some(exact.clone()));
    }
    let mut matched: Option<String> = None;
    for (k, v) in env_map {
        if k.eq_ignore_ascii_case(name) {
            if let Some(prev) = &matched
                && prev != v
            {
                return Err(format!("conflicting case-variants in env for '{name}'"));
            }
            matched = Some(v.clone());
        }
    }
    Ok(matched)
}

pub(super) fn collect_env_secrets() -> BTreeMap<String, SecretBuf> {
    let mut out = BTreeMap::new();
    for (k, v) in env::vars() {
        if let Some(rest) = k.strip_prefix("DANA_SECRET_")
            && !rest.is_empty()
        {
            out.insert(rest.to_owned(), SecretBuf::new(v.into_bytes()));
        }
    }
    out
}

pub(super) fn lookup_env_secret<'a>(
    env_map: &'a BTreeMap<String, SecretBuf>,
    name: &str,
) -> Result<Option<&'a [u8]>, String> {
    if let Some(exact) = env_map.get(name) {
        let upper = name.to_ascii_uppercase();
        if let Some(up_val) = env_map.get(&upper)
            && up_val.as_bytes() != exact.as_bytes()
        {
            return Err(format!("conflicting environment bindings for '{name}'"));
        }
        return Ok(Some(exact.as_bytes()));
    }
    let mut matched: Option<&'a [u8]> = None;
    for (k, v) in env_map {
        if k.eq_ignore_ascii_case(name) {
            if let Some(prev) = matched
                && prev != v.as_bytes()
            {
                return Err(format!("conflicting case-variants in env for '{name}'"));
            }
            matched = Some(v.as_bytes());
        }
    }
    Ok(matched)
}

pub fn parse_run_args(rest: &[String]) -> Result<RunConfig, String> {
    parse_exec_args(rest, true, "run")
}

pub fn parse_dry_run_args(rest: &[String]) -> Result<RunConfig, String> {
    if rest.iter().any(|a| a == "--allow-export") {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    parse_exec_args(rest, false, "dry-run")
}

fn parse_exec_args(
    rest: &[String],
    allow_write_flags: bool,
    cmd: &str,
) -> Result<RunConfig, String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut root: Option<PathBuf> = None;
    let mut db_bindings: BTreeMap<String, String> = BTreeMap::new();
    let mut secret_files: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut allow_export = false;
    let mut parquet_compression = ParquetCompression::Zstd;
    let mut file: Option<PathBuf> = None;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --lock".to_owned())?;
                if lock_path.is_some() {
                    return Err("duplicate --lock flag".into());
                }
                lock_path = Some(PathBuf::from(val));
            }
            "--root" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --root".to_owned())?;
                if root.is_some() {
                    return Err("duplicate --root flag".into());
                }
                root = Some(PathBuf::from(val));
            }
            "--db" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing NAME=PATH_OR_URI after --db".to_owned())?;
                let (name, spec) = parse_kv_str(val, "--db")?;
                if db_bindings.insert(name.clone(), spec).is_some() {
                    return Err(format!("duplicate --db binding for '{name}'"));
                }
            }
            "--secret-file" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY=PATH after --secret-file".to_owned())?;
                let (key, path) = parse_kv_pair(val, "--secret-file")?;
                if secret_files.insert(key.clone(), path).is_some() {
                    return Err(format!("duplicate --secret-file binding for '{key}'"));
                }
            }
            "--allow-export" if allow_write_flags => {
                allow_export = true;
            }
            "--parquet-compression" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing codec after --parquet-compression".to_owned())?;
                parquet_compression = ParquetCompression::parse_cli(val)?;
            }
            arg if arg.starts_with('-') => {
                return Err(format!(
                    "unknown flag '{}' for dana {cmd}",
                    sanitize_display(arg)
                ));
            }
            arg => {
                if file.is_some() {
                    return Err(format!(
                        "unexpected extra argument '{}'",
                        sanitize_display(arg)
                    ));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let file = file.ok_or_else(|| {
        if allow_write_flags {
            "usage: dana run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... [--allow-export] [--parquet-compression zstd|gzip|uncompressed] FILE".to_owned()
        } else {
            "usage: dana dry-run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... FILE".to_owned()
        }
    })?;

    let (maybe_policy, lock) = load_host_policy_and_lock(&policy_paths, lock_path)?;
    let policy = maybe_policy.unwrap_or_default();

    if let Some(env_root) = env::var_os("DANA_ROOT")
        && !env_root.is_empty()
    {
        let env_rp = PathBuf::from(env_root);
        match &root {
            Some(cli_rp) if cli_rp != &env_rp => {
                return Err("conflicting --root flag and DANA_ROOT environment variable".into());
            }
            None => root = Some(env_rp),
            _ => {}
        }
    }

    Ok(RunConfig {
        file,
        policy,
        lock,
        root,
        db_bindings,
        secret_files,
        allow_export,
        parquet_compression,
    })
}

pub fn load_host_policy_and_lock(
    cli_policy_paths: &[PathBuf],
    mut lock_path: Option<PathBuf>,
) -> Result<(Option<Policy>, Option<SchemaLock>), String> {
    let mut all_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        all_policy_paths.extend(env::split_paths(&env_pol));
    }
    all_policy_paths.extend(cli_policy_paths.iter().cloned());

    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => lock_path = Some(env_lp),
            _ => {}
        }
    }

    read_host_policy_and_lock(&all_policy_paths, lock_path.as_deref(), |_, _| Ok(()))
}

pub(crate) enum HostConfigKind {
    Policy,
    Lock,
}

pub(crate) fn read_host_policy_and_lock(
    all_policy_paths: &[PathBuf],
    lock_path: Option<&Path>,
    mut snapshot: impl FnMut(HostConfigKind, &[u8]) -> Result<(), String>,
) -> Result<(Option<Policy>, Option<SchemaLock>), String> {
    let policy = if !all_policy_paths.is_empty() {
        let mut parsed_policies = Vec::with_capacity(all_policy_paths.len());
        for p in all_policy_paths {
            let bytes =
                fs::read(p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
            let pol = parse_policy(&bytes)
                .map_err(|e| format!("policy error in {}: {e}", p.display()))?;
            parsed_policies.push(pol);
            snapshot(HostConfigKind::Policy, &bytes)?;
        }
        Some(intersect_policies(&parsed_policies))
    } else {
        None
    };

    let lock = if let Some(lp) = lock_path {
        let bytes =
            fs::read(lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
        let lock =
            parse_lock(&bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?;
        snapshot(HostConfigKind::Lock, &bytes)?;
        Some(lock)
    } else {
        None
    };

    Ok((policy, lock))
}
