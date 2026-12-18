#![forbid(unsafe_code)]

use crate::db::redact_uri_credentials;
use crate::formats::parquet::ParquetCompression;
use crate::runtime::explain::ExplainConstants;
use crate::runtime::ledger::{effective_ledger_path, is_valid_run_id, validate_idempotency_key};
use crate::runtime::versions::hash_policy_raw_snapshots;
use crate::secret::SecretBuf;
use dana_core::firewall::FirewallRules;
use dana_core::host::is_valid_digest_hex;
use dana_core::host::lock::{SchemaLock, parse_lock};
use dana_core::host::policy::{Policy, intersect_policies, parse_policy};
use dana_core::ir::{hex, sha256::sha256};
use std::collections::BTreeMap;
use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default)]
pub struct DurabilityConfig {
    pub ledger: Option<PathBuf>,
    pub resume_run_id: Option<String>,
    pub idempotency_key: Option<String>,
    pub expected_policy_sha256: Option<String>,
    pub expected_lock_sha256: Option<String>,
    pub input_manifest: Option<PathBuf>,
    pub policy_sha256: Option<String>,
    pub lock_sha256: Option<String>,
}

impl DurabilityConfig {
    #[must_use]
    pub fn needs_versions(&self) -> bool {
        self.ledger.is_some()
            || self.resume_run_id.is_some()
            || self.idempotency_key.is_some()
            || self.input_manifest.is_some()
    }
}

#[derive(Clone)]
pub struct RunConfig {
    pub file: PathBuf,
    pub policy: Policy,
    pub lock: Option<SchemaLock>,
    pub root: Option<PathBuf>,
    pub db_bindings: BTreeMap<String, String>,
    pub secret_files: BTreeMap<String, PathBuf>,
    pub params: BTreeMap<String, String>,
    pub allow_export: bool,
    pub parquet_compression: ParquetCompression,
    pub max_memory_bytes: Option<usize>,
    pub durability: DurabilityConfig,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreviewMode {
    Strict,
    AllowPreview,
}

#[derive(Clone, Debug)]
pub struct DryRunConfig {
    pub run: RunConfig,
    pub preview: PreviewMode,
}

#[derive(Clone, Debug)]
pub struct SourceArgs {
    pub file: PathBuf,
    pub policy: Policy,
    pub lock: Option<SchemaLock>,
    pub params: BTreeMap<String, String>,
}

#[derive(Clone, Debug)]
pub struct ExplainArgs {
    pub source: SourceArgs,
    pub json: bool,
    pub constants: ExplainConstants,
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
            .field("params", &self.params)
            .field("allow_export", &self.allow_export)
            .field("parquet_compression", &self.parquet_compression)
            .field("max_memory_bytes", &self.max_memory_bytes)
            .field("durability", &self.durability)
            .finish()
    }
}

fn parse_param_kv(arg: &str) -> Result<(String, String), String> {
    let Some((k, v)) = arg.split_once('=') else {
        return Err("expected NAME=VALUE after --param".into());
    };
    if k.is_empty() {
        return Err("empty parameter name after --param".into());
    }
    Ok((k.to_owned(), v.to_owned()))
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

fn scrub_cli_token(arg: &str) -> String {
    FirewallRules::<Vec<u8>>::default().scrub_error(arg)
}

fn collect_prefixed<T>(prefix: &str, value: impl Fn(String) -> T) -> BTreeMap<String, T> {
    env::vars_os()
        .filter_map(|(key, raw)| {
            let key = key.into_string().ok()?;
            let name = key.strip_prefix(prefix).filter(|name| !name.is_empty())?;
            let raw = raw.into_string().ok()?;
            Some((name.to_owned(), value(raw)))
        })
        .collect()
}

pub(super) fn collect_env_bindings(prefix: &str) -> BTreeMap<String, String> {
    collect_prefixed(prefix, |value| value)
}

pub(super) fn collect_env_secrets() -> BTreeMap<String, SecretBuf> {
    collect_prefixed("DANA_SECRET_", |value| SecretBuf::new(value.into_bytes()))
}

fn lookup_prefixed<'a, T>(
    values: &'a BTreeMap<String, T>,
    name: &str,
    bytes: impl Fn(&T) -> &[u8],
) -> Result<Option<&'a T>, String> {
    if let Some(exact) = values.get(name) {
        let upper = name.to_ascii_uppercase();
        if values
            .get(&upper)
            .is_some_and(|other| bytes(other) != bytes(exact))
        {
            return Err(format!("conflicting environment bindings for '{name}'"));
        }
        return Ok(Some(exact));
    }
    let mut matched = None;
    for (key, value) in values {
        if key.eq_ignore_ascii_case(name) {
            if matched.is_some_and(|prior| bytes(prior) != bytes(value)) {
                return Err(format!("conflicting case-variants in env for '{name}'"));
            }
            matched = Some(value);
        }
    }
    Ok(matched)
}

pub(super) fn lookup_env_binding(
    values: &BTreeMap<String, String>,
    name: &str,
) -> Result<Option<String>, String> {
    Ok(lookup_prefixed(values, name, String::as_bytes)?.cloned())
}

pub(super) fn lookup_env_secret<'a>(
    values: &'a BTreeMap<String, SecretBuf>,
    name: &str,
) -> Result<Option<&'a [u8]>, String> {
    Ok(lookup_prefixed(values, name, SecretBuf::as_bytes)?.map(SecretBuf::as_bytes))
}

pub fn parse_run_args(rest: &[String]) -> Result<RunConfig, String> {
    if rest
        .iter()
        .any(|a| a == "--allow-preview" || a.starts_with("--allow-preview="))
    {
        return Err("--allow-preview is only accepted by 'dana dry-run'".into());
    }
    if rest
        .iter()
        .any(|a| a == "--show-constants" || a.starts_with("--show-constants="))
    {
        return Err("--show-constants is only accepted by 'dana explain'".into());
    }
    let (cfg, _) = parse_exec_args(rest, true, "run")?;
    Ok(cfg)
}

pub fn parse_dry_run_args(rest: &[String]) -> Result<DryRunConfig, String> {
    if rest
        .iter()
        .any(|a| a == "--allow-export" || a.starts_with("--allow-export="))
    {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    if rest
        .iter()
        .any(|a| a == "--show-constants" || a.starts_with("--show-constants="))
    {
        return Err("--show-constants is only accepted by 'dana explain'".into());
    }
    let (run, preview) = parse_exec_args(rest, false, "dry-run")?;
    Ok(DryRunConfig { run, preview })
}

fn parse_exec_args(
    rest: &[String],
    allow_write_flags: bool,
    cmd: &str,
) -> Result<(RunConfig, PreviewMode), String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut root: Option<PathBuf> = None;
    let mut db_bindings: BTreeMap<String, String> = BTreeMap::new();
    let mut secret_files: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut params: BTreeMap<String, String> = BTreeMap::new();
    let mut allow_export = false;
    let mut preview = PreviewMode::Strict;
    let mut parquet_compression = ParquetCompression::Zstd;
    let mut max_memory_bytes: Option<usize> = None;
    let mut ledger: Option<PathBuf> = None;
    let mut resume_run_id: Option<String> = None;
    let mut idempotency_key: Option<String> = None;
    let mut expected_policy_sha256: Option<String> = None;
    let mut expected_lock_sha256: Option<String> = None;
    let mut input_manifest: Option<PathBuf> = None;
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
                    return Err(format!(
                        "duplicate --db binding for '{}'",
                        scrub_cli_token(&name)
                    ));
                }
            }
            "--secret-file" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY=PATH after --secret-file".to_owned())?;
                let (key, path) = parse_kv_pair(val, "--secret-file")?;
                if secret_files.insert(key.clone(), path).is_some() {
                    return Err(format!(
                        "duplicate --secret-file binding for '{}'",
                        scrub_cli_token(&key)
                    ));
                }
            }
            "--param" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing NAME=VALUE after --param".to_owned())?;
                let (name, value) = parse_param_kv(val)?;
                if params.insert(name.clone(), value).is_some() {
                    return Err(format!(
                        "duplicate --param binding for '{}'",
                        scrub_cli_token(&name)
                    ));
                }
            }
            "--allow-export" if allow_write_flags => {
                allow_export = true;
            }
            "--allow-preview" if !allow_write_flags => {
                preview = PreviewMode::AllowPreview;
            }
            "--parquet-compression" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing codec after --parquet-compression".to_owned())?;
                parquet_compression = ParquetCompression::parse_cli(val)?;
            }
            "--max-memory-mb" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing MiB integer after --max-memory-mb".to_owned())?;
                if max_memory_bytes.is_some() {
                    return Err("duplicate --max-memory-mb flag".into());
                }
                max_memory_bytes = Some(parse_max_memory_mb(val, "--max-memory-mb")?);
            }
            "--ledger" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --ledger".to_owned())?;
                if ledger.is_some() {
                    return Err("duplicate --ledger flag".into());
                }
                ledger = Some(PathBuf::from(val));
            }
            "--resume" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing RUN_ID after --resume".to_owned())?;
                if resume_run_id.is_some() {
                    return Err("duplicate --resume flag".into());
                }
                if !is_valid_run_id(val) {
                    return Err("invalid --resume RUN_ID: expected 32 lowercase hex digits".into());
                }
                resume_run_id = Some(val.clone());
            }
            "--idempotency-key" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY after --idempotency-key".to_owned())?;
                if idempotency_key.is_some() {
                    return Err("duplicate --idempotency-key flag".into());
                }
                validate_idempotency_key(val)?;
                idempotency_key = Some(val.clone());
            }
            "--expected-policy-sha256" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing HEX after --expected-policy-sha256".to_owned())?;
                if expected_policy_sha256.is_some() {
                    return Err("duplicate --expected-policy-sha256 flag".into());
                }
                if !is_valid_digest_hex(val) {
                    return Err(
                        "invalid --expected-policy-sha256: expected 64 lowercase hex digits".into(),
                    );
                }
                expected_policy_sha256 = Some(val.clone());
            }
            "--expected-lock-sha256" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing HEX after --expected-lock-sha256".to_owned())?;
                if expected_lock_sha256.is_some() {
                    return Err("duplicate --expected-lock-sha256 flag".into());
                }
                if !is_valid_digest_hex(val) {
                    return Err(
                        "invalid --expected-lock-sha256: expected 64 lowercase hex digits".into(),
                    );
                }
                expected_lock_sha256 = Some(val.clone());
            }
            "--input-manifest" if allow_write_flags => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --input-manifest".to_owned())?;
                if input_manifest.is_some() {
                    return Err("duplicate --input-manifest flag".into());
                }
                input_manifest = Some(PathBuf::from(val));
            }
            arg if arg.starts_with('-') => {
                return Err(format!(
                    "unknown flag '{}' for dana {cmd}",
                    scrub_cli_token(arg)
                ));
            }
            arg => {
                if file.is_some() {
                    return Err(format!(
                        "unexpected extra argument '{}'",
                        scrub_cli_token(arg)
                    ));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let file = file.ok_or_else(|| {
        if allow_write_flags {
            "usage: dana run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... [--param NAME=VALUE]... [--allow-export] [--max-memory-mb N] [--ledger PATH] [--resume RUN_ID] [--idempotency-key KEY] [--expected-policy-sha256 HEX] [--expected-lock-sha256 HEX] [--input-manifest PATH] [--parquet-compression zstd|gzip|uncompressed] FILE".to_owned()
        } else {
            "usage: dana dry-run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... [--param NAME=VALUE]... [--max-memory-mb N] [--allow-preview] FILE".to_owned()
        }
    })?;

    if resume_run_id.is_some() && idempotency_key.is_some() {
        return Err("--resume and --idempotency-key cannot be combined".into());
    }

    let (all_policy_paths, eff_lock_path) = effective_metadata_paths(&policy_paths, lock_path)?;
    let mut policy_snapshots: Vec<Vec<u8>> = Vec::new();
    let mut lock_raw_sha256: Option<String> = None;
    let (maybe_policy, lock) = read_host_policy_and_lock(
        &all_policy_paths,
        eff_lock_path.as_deref(),
        |kind, bytes| {
            match kind {
                HostConfigKind::Policy => policy_snapshots.push(bytes.to_vec()),
                HostConfigKind::Lock => lock_raw_sha256 = Some(hex(&sha256(bytes))),
            }
            Ok(())
        },
    )?;
    let policy = maybe_policy.unwrap_or_default();
    let policy_sha256 = Some(hash_policy_raw_snapshots(&policy_snapshots));

    let root = effective_root(root)?;
    let max_memory_bytes = effective_max_memory_bytes(max_memory_bytes)?;
    let ledger = if allow_write_flags {
        effective_ledger_path(ledger)?
    } else {
        None
    };

    Ok((
        RunConfig {
            file,
            policy,
            lock,
            root,
            db_bindings,
            secret_files,
            params,
            allow_export,
            parquet_compression,
            max_memory_bytes,
            durability: DurabilityConfig {
                ledger,
                resume_run_id,
                idempotency_key,
                expected_policy_sha256,
                expected_lock_sha256,
                input_manifest,
                policy_sha256,
                lock_sha256: lock_raw_sha256,
            },
        },
        preview,
    ))
}

pub fn load_host_policy_and_lock(
    cli_policy_paths: &[PathBuf],
    lock_path: Option<PathBuf>,
) -> Result<(Option<Policy>, Option<SchemaLock>), String> {
    let (all_policy_paths, lock_path) = effective_metadata_paths(cli_policy_paths, lock_path)?;
    read_host_policy_and_lock(&all_policy_paths, lock_path.as_deref(), |_, _| Ok(()))
}

pub(crate) fn effective_metadata_paths(
    cli_policy_paths: &[PathBuf],
    mut lock_path: Option<PathBuf>,
) -> Result<(Vec<PathBuf>, Option<PathBuf>), String> {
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

    Ok((all_policy_paths, lock_path))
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
            let bytes = fs::read(p).map_err(|e| format!("failed to read policy file: {e}"))?;
            let pol = parse_policy(&bytes).map_err(|e| format!("policy error: {e}"))?;
            parsed_policies.push(pol);
            snapshot(HostConfigKind::Policy, &bytes)?;
        }
        Some(intersect_policies(&parsed_policies))
    } else {
        None
    };

    let lock = if let Some(lp) = lock_path {
        let bytes = fs::read(lp).map_err(|e| format!("failed to read lock file: {e}"))?;
        let lock = parse_lock(&bytes).map_err(|e| format!("lock error: {e}"))?;
        snapshot(HostConfigKind::Lock, &bytes)?;
        Some(lock)
    } else {
        None
    };

    Ok((policy, lock))
}

pub fn parse_explain_args(rest: &[String]) -> Result<ExplainArgs, String> {
    parse_source_args_inner(rest, "explain", true)
}

pub fn parse_source_args(rest: &[String], cmd: &str) -> Result<SourceArgs, String> {
    parse_source_args_inner(rest, cmd, false).map(|e| e.source)
}

fn parse_source_args_inner(
    rest: &[String],
    cmd: &str,
    allow_explain_flags: bool,
) -> Result<ExplainArgs, String> {
    if rest
        .iter()
        .any(|a| a == "--allow-export" || a.starts_with("--allow-export="))
    {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    if rest
        .iter()
        .any(|a| a == "--allow-preview" || a.starts_with("--allow-preview="))
    {
        return Err("--allow-preview is only accepted by 'dana dry-run'".into());
    }
    if !allow_explain_flags
        && rest
            .iter()
            .any(|a| a == "--show-constants" || a.starts_with("--show-constants="))
    {
        return Err("--show-constants is only accepted by 'dana explain'".into());
    }
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut params: BTreeMap<String, String> = BTreeMap::new();
    let mut json = false;
    let mut constants = ExplainConstants::Masked;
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
            "--param" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing NAME=VALUE after --param".to_owned())?;
                let (name, value) = parse_param_kv(val)?;
                if params.insert(name.clone(), value).is_some() {
                    return Err(format!(
                        "duplicate --param binding for '{}'",
                        scrub_cli_token(&name)
                    ));
                }
            }
            "--json" if allow_explain_flags => {
                json = true;
            }
            "--show-constants" if allow_explain_flags => {
                constants = ExplainConstants::Concrete;
            }
            arg if arg.starts_with('-') => {
                return Err(format!(
                    "unknown flag '{}' for dana {cmd}",
                    scrub_cli_token(arg)
                ));
            }
            arg => {
                if file.is_some() {
                    return Err(format!(
                        "unexpected extra argument '{}'",
                        scrub_cli_token(arg)
                    ));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }
    let file = file.ok_or_else(|| {
        if allow_explain_flags {
            "usage: dana explain [--policy PATH]... [--lock PATH] [--param NAME=VALUE]... [--json] [--show-constants] FILE".to_owned()
        } else {
            format!("usage: dana {cmd} [--policy PATH]... [--lock PATH] [--param NAME=VALUE]... FILE")
        }
    })?;

    let (maybe_policy, lock) = load_host_policy_and_lock(&policy_paths, lock_path)?;
    Ok(ExplainArgs {
        source: SourceArgs {
            file,
            policy: maybe_policy.unwrap_or_default(),
            lock,
            params,
        },
        json,
        constants,
    })
}

pub(crate) fn effective_root(root: Option<PathBuf>) -> Result<Option<PathBuf>, String> {
    let env_root = env::var_os("DANA_ROOT")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from);
    if let (Some(cli), Some(env)) = (&root, &env_root)
        && cli != env
    {
        return Err("conflicting --root flag and DANA_ROOT environment variable".into());
    }
    Ok(root.or(env_root))
}

fn parse_max_memory_mb(raw: &str, source: &str) -> Result<usize, String> {
    let mb: usize = raw
        .parse()
        .map_err(|_| format!("invalid {source}: expected positive integer MiB"))?;
    if mb == 0 {
        return Err(format!("invalid {source}: must be at least 1 MiB"));
    }
    mb.checked_mul(1024 * 1024)
        .ok_or_else(|| format!("invalid {source}: value overflows memory limit"))
}

fn effective_max_memory_bytes(cli: Option<usize>) -> Result<Option<usize>, String> {
    let env_val = match env::var_os("DANA_MAX_MEMORY_MB") {
        Some(raw) => {
            let s = raw.into_string().map_err(|_| {
                "invalid DANA_MAX_MEMORY_MB: expected positive integer MiB".to_owned()
            })?;
            Some(parse_max_memory_mb(&s, "DANA_MAX_MEMORY_MB")?)
        }
        None => None,
    };
    if let (Some(c), Some(e)) = (cli, env_val)
        && c != e
    {
        return Err(
            "conflicting --max-memory-mb flag and DANA_MAX_MEMORY_MB environment variable".into(),
        );
    }
    Ok(cli.or(env_val))
}
