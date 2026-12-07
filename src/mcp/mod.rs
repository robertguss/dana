#![forbid(unsafe_code)]

pub mod firewall;
pub mod rpc;
pub mod tools;
mod worker;

pub use worker::mcp_worker_cli;

use crate::db::{is_postgres_uri, redact_uri_credentials};
use crate::formats::fs_safe::{FileIdentity, HostFs, host_file_identity};
use crate::host::lock::SchemaLock;
use crate::host::policy::Policy;
use crate::host::{is_valid_rel_path, sanitize_display};
use crate::mcp::firewall::{FirewallContext, extract_pg_uri_file_paths};
use crate::net::https::HttpsRuntimeOptions;
use crate::runtime::read_host_policy_and_lock;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::io::{self, BufReader, Read};
use std::path::{Path, PathBuf};

const MAX_WORKSPACE_FILE_BYTES: usize = 4 * 1024 * 1024;

pub struct McpConfig {
    workspace_fs: HostFs,
    pub policy: Policy,
    pub lock: Option<SchemaLock>,
    pub root: Option<PathBuf>,
    pub db_bindings: BTreeMap<String, String>,
    pub secret_files: BTreeMap<String, PathBuf>,
    pub https_opts: HttpsRuntimeOptions,
    pub firewall: FirewallContext,
    forbidden_file_ids: BTreeSet<FileIdentity>,
    worker: Option<worker::CompileWorker>,
}

impl fmt::Debug for McpConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let redacted_dbs: BTreeMap<&String, String> = self
            .db_bindings
            .iter()
            .map(|(k, v)| (k, redact_uri_credentials(v)))
            .collect();
        f.debug_struct("McpConfig")
            .field("workspace", &self.workspace_fs.root())
            .field("policy", &self.policy)
            .field("lock", &self.lock)
            .field("root", &self.root)
            .field("db_bindings", &redacted_dbs)
            .field("secret_files", &self.secret_files)
            .field("firewall", &self.firewall)
            .finish()
    }
}

struct HostBindings<'a> {
    workspace: PathBuf,
    policy: Policy,
    lock: Option<SchemaLock>,
    root: Option<PathBuf>,
    policy_paths: &'a [PathBuf],
    lock_path: Option<&'a PathBuf>,
    db_bindings: BTreeMap<String, String>,
    secret_files: BTreeMap<String, PathBuf>,
    https_opts: HttpsRuntimeOptions,
}

impl McpConfig {
    pub fn new(
        workspace: PathBuf,
        policy: Policy,
        lock: Option<SchemaLock>,
        root: Option<PathBuf>,
        db_bindings: BTreeMap<String, String>,
        secret_files: BTreeMap<String, PathBuf>,
        https_opts: HttpsRuntimeOptions,
    ) -> Result<Self, String> {
        Self::build(HostBindings {
            workspace,
            policy,
            lock,
            root,
            policy_paths: &[],
            lock_path: None,
            db_bindings,
            secret_files,
            https_opts,
        })
    }

    fn build(b: HostBindings<'_>) -> Result<Self, String> {
        let workspace_fs = HostFs::new(&b.workspace)?;
        if let Some(ref root_dir) = b.root {
            let root_fs = HostFs::new(root_dir)?;
            if workspace_fs.root().starts_with(root_fs.root())
                || root_fs.root().starts_with(workspace_fs.root())
            {
                return Err("workspace directory must not overlap host --root directory".into());
            }
        }
        let host_files =
            collect_host_file_paths(b.policy_paths, b.lock_path, &b.secret_files, &b.db_bindings);
        for hf in &host_files {
            if path_resides_inside(hf, workspace_fs.root()) {
                return Err("host-protected file must not reside inside agent workspace".into());
            }
        }
        let firewall = FirewallContext::from_host_bindings(
            &b.workspace,
            workspace_fs.root(),
            b.root.as_ref(),
            b.policy_paths,
            b.lock_path,
            &b.db_bindings,
            &b.secret_files,
        );
        let forbidden_file_ids = collect_forbidden_ids(&host_files);
        Ok(Self {
            workspace_fs,
            policy: b.policy,
            lock: b.lock,
            root: b.root,
            db_bindings: b.db_bindings,
            secret_files: b.secret_files,
            https_opts: b.https_opts,
            firewall,
            forbidden_file_ids,
            worker: None,
        })
    }

    pub fn read_workspace_dana(&self, rel: &str) -> Result<(PathBuf, Vec<u8>), String> {
        if !is_valid_rel_path(rel) {
            return Err("file path must be a safe relative path within workspace".into());
        }
        let leaf = rel.rsplit('/').next().unwrap_or(rel);
        let Some(stem) = leaf.strip_suffix(".dana") else {
            return Err("MCP tools only accept .dana files within workspace".into());
        };
        if stem.is_empty() {
            return Err("invalid .dana file name".into());
        }
        let (file, resolved_path, id) = self.workspace_fs.open_read(rel).map_err(|_| {
            "workspace file missing, outside workspace, or forbidden symlink".to_owned()
        })?;
        if self.forbidden_file_ids.contains(&id) {
            return Err("workspace file aliases a host-protected file".into());
        }
        let mut bytes = Vec::new();
        let cap = (MAX_WORKSPACE_FILE_BYTES + 1) as u64;
        file.take(cap)
            .read_to_end(&mut bytes)
            .map_err(|_| "failed to read workspace file".to_owned())?;
        if bytes.len() > MAX_WORKSPACE_FILE_BYTES {
            return Err("workspace .dana file exceeds 4 MiB limit".into());
        }
        Ok((resolved_path, bytes))
    }
}

pub fn mcp_cli(rest: &[String]) -> Result<(), String> {
    let exe =
        env::current_exe().map_err(|_| "cannot resolve executable for MCP compiler worker")?;
    let cfg = parse_mcp_config(rest, Some(worker::CompileWorker::new(exe)))?;
    let stdin = io::stdin();
    let stdout = io::stdout();
    let reader = BufReader::with_capacity(64 * 1024, stdin.lock());
    let mut writer = stdout.lock();
    rpc::serve_stdio(&cfg, reader, &mut writer)
}

pub fn parse_mcp_args(rest: &[String]) -> Result<McpConfig, String> {
    parse_mcp_config(rest, None)
}

fn parse_mcp_config(
    rest: &[String],
    mut worker: Option<worker::CompileWorker>,
) -> Result<McpConfig, String> {
    if rest
        .iter()
        .any(|a| a == "--allow-export" || a.starts_with("--allow-export="))
    {
        return Err("--allow-export is forbidden on 'dana mcp'".into());
    }
    let mut workspace: Option<PathBuf> = None;
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut root: Option<PathBuf> = None;
    let mut db_bindings: BTreeMap<String, String> = BTreeMap::new();
    let mut secret_files: BTreeMap<String, PathBuf> = BTreeMap::new();

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--workspace" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing directory after --workspace".to_owned())?;
                if workspace.is_some() {
                    return Err("duplicate --workspace flag".into());
                }
                workspace = Some(PathBuf::from(val));
            }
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
                        sanitize_display(&name)
                    ));
                }
            }
            "--secret-file" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY=PATH after --secret-file".to_owned())?;
                let (key, path) = parse_kv_path(val, "--secret-file")?;
                if secret_files.insert(key.clone(), path).is_some() {
                    return Err(format!(
                        "duplicate --secret-file binding for '{}'",
                        sanitize_display(&key)
                    ));
                }
            }
            arg => {
                return Err(format!(
                    "unknown argument '{}' for dana mcp",
                    sanitize_display(arg)
                ));
            }
        }
        i += 1;
    }

    let workspace_dir = workspace.ok_or_else(|| {
        "usage: dana mcp --workspace DIR [--policy PATH]... [--lock PATH] [--root DIR] [--db NAME=PATH_OR_URI]... [--secret-file KEY=PATH]...".to_owned()
    })?;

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

    let mut effective_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        effective_policy_paths.extend(env::split_paths(&env_pol));
    }
    effective_policy_paths.extend(policy_paths.iter().cloned());

    let mut effective_lock_path = lock_path.clone();
    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &effective_lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => effective_lock_path = Some(env_lp),
            _ => {}
        }
    }

    let (maybe_policy, lock) = read_host_policy_and_lock(
        &effective_policy_paths,
        effective_lock_path.as_deref(),
        |kind, bytes| {
            if let Some(worker) = &mut worker {
                worker.record_config(kind, bytes)?;
            }
            Ok(())
        },
    )?;
    let policy = maybe_policy.unwrap_or_default();

    let mut cfg = McpConfig::build(HostBindings {
        workspace: workspace_dir,
        policy,
        lock,
        root,
        policy_paths: &effective_policy_paths,
        lock_path: effective_lock_path.as_ref(),
        db_bindings,
        secret_files,
        https_opts: HttpsRuntimeOptions::default(),
    })?;
    cfg.worker = worker;
    Ok(cfg)
}

fn collect_host_file_paths(
    policy_paths: &[PathBuf],
    lock_path: Option<&PathBuf>,
    secret_files: &BTreeMap<String, PathBuf>,
    db_bindings: &BTreeMap<String, String>,
) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = Vec::new();
    paths.extend(policy_paths.iter().cloned());
    if let Some(l) = lock_path {
        paths.push(l.clone());
    }
    paths.extend(secret_files.values().cloned());
    for spec in db_bindings.values() {
        push_db_host_paths(spec, &mut paths);
    }
    for (k, v) in env::vars() {
        if k.starts_with("DANA_DB_") {
            push_db_host_paths(&v, &mut paths);
        }
    }
    paths
}

fn push_db_host_paths(spec: &str, out: &mut Vec<PathBuf>) {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return;
    }
    if is_postgres_uri(trimmed) {
        let (pw_files, cert_files) = extract_pg_uri_file_paths(trimmed);
        out.extend(pw_files);
        out.extend(cert_files);
    } else {
        out.push(PathBuf::from(trimmed));
    }
}

fn path_resides_inside(candidate: &Path, dir_canon: &Path) -> bool {
    if let Ok(canon) = fs::canonicalize(candidate) {
        return canon.starts_with(dir_canon);
    }
    if let Some(parent) = candidate.parent() {
        let p = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if let Ok(p_canon) = fs::canonicalize(p) {
            let joined = match candidate.file_name() {
                Some(name) => p_canon.join(name),
                None => p_canon,
            };
            return joined.starts_with(dir_canon);
        }
    }
    false
}

fn collect_forbidden_ids(paths: &[PathBuf]) -> BTreeSet<FileIdentity> {
    let mut ids = BTreeSet::new();
    for p in paths {
        if let Some(id) = host_file_identity(p) {
            ids.insert(id);
        }
        if let Ok(canon) = fs::canonicalize(p)
            && let Some(id) = host_file_identity(&canon)
        {
            ids.insert(id);
        }
    }
    ids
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

fn parse_kv_path(arg: &str, flag: &str) -> Result<(String, PathBuf), String> {
    let Some((k, v)) = arg.split_once('=') else {
        return Err(format!("expected KEY=PATH after {flag}"));
    };
    if k.is_empty() || v.is_empty() {
        return Err(format!("empty key or path after {flag}"));
    }
    Ok((k.to_owned(), PathBuf::from(v)))
}
