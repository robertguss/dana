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

fn has_flag(rest: &[String], flag: &str) -> bool {
    let prefix = format!("{flag}=");
    rest.iter().any(|a| a == flag || a.starts_with(&prefix))
}

fn next_flag_val<'a>(
    rest: &'a [String],
    i: &mut usize,
    missing_msg: &str,
) -> Result<&'a String, String> {
    *i += 1;
    rest.get(*i).ok_or_else(|| missing_msg.to_owned())
}

fn set_once<T>(slot: &mut Option<T>, val: T, flag: &str) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("duplicate {flag} flag"));
    }
    *slot = Some(val);
    Ok(())
}

struct ParsedExecArgs {
    policy_paths: Vec<PathBuf>,
    lock_path: Option<PathBuf>,
    root: Option<PathBuf>,
    db_bindings: BTreeMap<String, String>,
    secret_files: BTreeMap<String, PathBuf>,
    params: BTreeMap<String, String>,
    allow_export: bool,
    preview: PreviewMode,
    parquet_compression: ParquetCompression,
    max_memory_bytes: Option<usize>,
    ledger: Option<PathBuf>,
    resume_run_id: Option<String>,
    idempotency_key: Option<String>,
    expected_policy_sha256: Option<String>,
    expected_lock_sha256: Option<String>,
    input_manifest: Option<PathBuf>,
    file: Option<PathBuf>,
}

impl Default for ParsedExecArgs {
    fn default() -> Self {
        Self {
            policy_paths: Vec::new(),
            lock_path: None,
            root: None,
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            preview: PreviewMode::Strict,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            ledger: None,
            resume_run_id: None,
            idempotency_key: None,
            expected_policy_sha256: None,
            expected_lock_sha256: None,
            input_manifest: None,
            file: None,
        }
    }
}

fn parse_exec_args(
    rest: &[String],
    allow_write_flags: bool,
    cmd: &str,
) -> Result<(RunConfig, PreviewMode), String> {
    let mut parsed = ParsedExecArgs::default();
    let mut i = 0;
    while i < rest.len() {
        parse_exec_token(&mut parsed, rest, &mut i, allow_write_flags, cmd)?;
        i += 1;
    }
    finalize_exec_args(parsed, allow_write_flags)
}

fn parse_exec_token(
    p: &mut ParsedExecArgs,
    rest: &[String],
    i: &mut usize,
    allow_write_flags: bool,
    cmd: &str,
) -> Result<(), String> {
    match rest[*i].as_str() {
        "--policy" => {
            let val = next_flag_val(rest, i, "missing path after --policy")?;
            p.policy_paths.push(PathBuf::from(val));
        }
        "--lock" => {
            let val = next_flag_val(rest, i, "missing path after --lock")?;
            set_once(&mut p.lock_path, PathBuf::from(val), "--lock")?;
        }
        "--root" => {
            let val = next_flag_val(rest, i, "missing path after --root")?;
            set_once(&mut p.root, PathBuf::from(val), "--root")?;
        }
        "--db" => {
            let val = next_flag_val(rest, i, "missing NAME=PATH_OR_URI after --db")?;
            let (name, spec) = parse_kv_str(val, "--db")?;
            if p.db_bindings.insert(name.clone(), spec).is_some() {
                return Err(format!(
                    "duplicate --db binding for '{}'",
                    scrub_cli_token(&name)
                ));
            }
        }
        "--secret-file" => {
            let val = next_flag_val(rest, i, "missing KEY=PATH after --secret-file")?;
            let (key, path) = parse_kv_pair(val, "--secret-file")?;
            if p.secret_files.insert(key.clone(), path).is_some() {
                return Err(format!(
                    "duplicate --secret-file binding for '{}'",
                    scrub_cli_token(&key)
                ));
            }
        }
        "--param" => {
            let val = next_flag_val(rest, i, "missing NAME=VALUE after --param")?;
            let (name, value) = parse_param_kv(val)?;
            if p.params.insert(name.clone(), value).is_some() {
                return Err(format!(
                    "duplicate --param binding for '{}'",
                    scrub_cli_token(&name)
                ));
            }
        }
        "--allow-export" if allow_write_flags => p.allow_export = true,
        "--allow-preview" if !allow_write_flags => p.preview = PreviewMode::AllowPreview,
        "--max-memory-mb" => {
            let val = next_flag_val(rest, i, "missing MiB integer after --max-memory-mb")?;
            if p.max_memory_bytes.is_some() {
                return Err("duplicate --max-memory-mb flag".into());
            }
            p.max_memory_bytes = Some(parse_max_memory_mb(val, "--max-memory-mb")?);
        }
        flag if allow_write_flags && parse_write_only_flag(p, flag, rest, i)? => {}
        arg if arg.starts_with('-') => {
            return Err(format!(
                "unknown flag '{}' for dana {cmd}",
                scrub_cli_token(arg)
            ));
        }
        arg => {
            if p.file.is_some() {
                return Err(format!(
                    "unexpected extra argument '{}'",
                    scrub_cli_token(arg)
                ));
            }
            p.file = Some(PathBuf::from(arg));
        }
    }
    Ok(())
}

fn parse_write_only_flag(
    p: &mut ParsedExecArgs,
    flag: &str,
    rest: &[String],
    i: &mut usize,
) -> Result<bool, String> {
    match flag {
        "--parquet-compression" => {
            let val = next_flag_val(rest, i, "missing codec after --parquet-compression")?;
            p.parquet_compression = ParquetCompression::parse_cli(val)?;
        }
        "--ledger" => {
            let val = next_flag_val(rest, i, "missing path after --ledger")?;
            set_once(&mut p.ledger, PathBuf::from(val), "--ledger")?;
        }
        "--resume" => {
            let val = next_flag_val(rest, i, "missing RUN_ID after --resume")?;
            if p.resume_run_id.is_some() {
                return Err("duplicate --resume flag".into());
            }
            if !is_valid_run_id(val) {
                return Err("invalid --resume RUN_ID: expected 32 lowercase hex digits".into());
            }
            p.resume_run_id = Some(val.clone());
        }
        "--idempotency-key" => {
            let val = next_flag_val(rest, i, "missing KEY after --idempotency-key")?;
            if p.idempotency_key.is_some() {
                return Err("duplicate --idempotency-key flag".into());
            }
            validate_idempotency_key(val)?;
            p.idempotency_key = Some(val.clone());
        }
        "--expected-policy-sha256" => {
            let val = next_flag_val(rest, i, "missing HEX after --expected-policy-sha256")?;
            if p.expected_policy_sha256.is_some() {
                return Err("duplicate --expected-policy-sha256 flag".into());
            }
            if !is_valid_digest_hex(val) {
                return Err(
                    "invalid --expected-policy-sha256: expected 64 lowercase hex digits".into(),
                );
            }
            p.expected_policy_sha256 = Some(val.clone());
        }
        "--expected-lock-sha256" => {
            let val = next_flag_val(rest, i, "missing HEX after --expected-lock-sha256")?;
            if p.expected_lock_sha256.is_some() {
                return Err("duplicate --expected-lock-sha256 flag".into());
            }
            if !is_valid_digest_hex(val) {
                return Err(
                    "invalid --expected-lock-sha256: expected 64 lowercase hex digits".into(),
                );
            }
            p.expected_lock_sha256 = Some(val.clone());
        }
        "--input-manifest" => {
            let val = next_flag_val(rest, i, "missing path after --input-manifest")?;
            set_once(
                &mut p.input_manifest,
                PathBuf::from(val),
                "--input-manifest",
            )?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_exec_args(
    p: ParsedExecArgs,
    allow_write_flags: bool,
) -> Result<(RunConfig, PreviewMode), String> {
    let file = p.file.ok_or_else(|| {
        if allow_write_flags {
            "usage: dana run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... [--param NAME=VALUE]... [--allow-export] [--max-memory-mb N] [--ledger PATH] [--resume RUN_ID] [--idempotency-key KEY] [--expected-policy-sha256 HEX] [--expected-lock-sha256 HEX] [--input-manifest PATH] [--parquet-compression zstd|gzip|uncompressed] FILE".to_owned()
        } else {
            "usage: dana dry-run [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]... [--param NAME=VALUE]... [--max-memory-mb N] [--allow-preview] FILE".to_owned()
        }
    })?;

    if p.resume_run_id.is_some() && p.idempotency_key.is_some() {
        return Err("--resume and --idempotency-key cannot be combined".into());
    }

    let (all_policy_paths, eff_lock_path) = effective_metadata_paths(&p.policy_paths, p.lock_path)?;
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

    let root = effective_root(p.root)?;
    let max_memory_bytes = effective_max_memory_bytes(p.max_memory_bytes)?;
    let ledger = if allow_write_flags {
        effective_ledger_path(p.ledger)?
    } else {
        None
    };

    Ok((
        RunConfig {
            file,
            policy,
            lock,
            root,
            db_bindings: p.db_bindings,
            secret_files: p.secret_files,
            params: p.params,
            allow_export: p.allow_export,
            parquet_compression: p.parquet_compression,
            max_memory_bytes,
            durability: DurabilityConfig {
                ledger,
                resume_run_id: p.resume_run_id,
                idempotency_key: p.idempotency_key,
                expected_policy_sha256: p.expected_policy_sha256,
                expected_lock_sha256: p.expected_lock_sha256,
                input_manifest: p.input_manifest,
                policy_sha256,
                lock_sha256: lock_raw_sha256,
            },
        },
        p.preview,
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
    if has_flag(rest, "--allow-export") {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    if has_flag(rest, "--allow-preview") {
        return Err("--allow-preview is only accepted by 'dana dry-run'".into());
    }
    if !allow_explain_flags && has_flag(rest, "--show-constants") {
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
                let val = next_flag_val(rest, &mut i, "missing path after --policy")?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                let val = next_flag_val(rest, &mut i, "missing path after --lock")?;
                set_once(&mut lock_path, PathBuf::from(val), "--lock")?;
            }
            "--param" => {
                let val = next_flag_val(rest, &mut i, "missing NAME=VALUE after --param")?;
                let (name, value) = parse_param_kv(val)?;
                if params.insert(name.clone(), value).is_some() {
                    return Err(format!(
                        "duplicate --param binding for '{}'",
                        scrub_cli_token(&name)
                    ));
                }
            }
            "--json" if allow_explain_flags => json = true,
            "--show-constants" if allow_explain_flags => constants = ExplainConstants::Concrete,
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
