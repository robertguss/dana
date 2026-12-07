#![forbid(unsafe_code)]

pub mod firewall;
pub mod rpc;
pub mod tools;

use crate::formats::fs_safe::{FileIdentity, HostFs, host_file_identity};
use crate::host::lock::SchemaLock;
use crate::host::policy::Policy;
use crate::host::{is_valid_rel_path, sanitize_display};
use crate::mcp::firewall::FirewallContext;
use crate::net::https::HttpsRuntimeOptions;
use crate::runtime::load_host_policy_and_lock;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::io::{self, BufReader, Read};
use std::path::PathBuf;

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
        let workspace_fs = HostFs::new(&workspace)?;
        let firewall = FirewallContext::from_host_bindings(
            workspace_fs.root(),
            root.as_ref(),
            &[],
            None,
            &secret_files,
        );
        let forbidden_file_ids = collect_forbidden_ids(&[], None, &secret_files, &db_bindings);
        Ok(Self {
            workspace_fs,
            policy,
            lock,
            root,
            db_bindings,
            secret_files,
            https_opts,
            firewall,
            forbidden_file_ids,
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
    let cfg = parse_mcp_args(rest)?;
    let stdin = io::stdin();
    let stdout = io::stdout();
    let reader = BufReader::with_capacity(64 * 1024, stdin.lock());
    let mut writer = stdout.lock();
    rpc::serve_stdio(&cfg, reader, &mut writer)
}

pub fn parse_mcp_args(rest: &[String]) -> Result<McpConfig, String> {
    if rest.iter().any(|a| a == "--allow-export") {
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
                    return Err(format!("duplicate --db binding for '{name}'"));
                }
            }
            "--secret-file" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing KEY=PATH after --secret-file".to_owned())?;
                let (key, path) = parse_kv_path(val, "--secret-file")?;
                if secret_files.insert(key.clone(), path).is_some() {
                    return Err(format!("duplicate --secret-file binding for '{key}'"));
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
    let workspace_fs = HostFs::new(&workspace_dir)?;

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

    let (maybe_policy, lock) = load_host_policy_and_lock(&policy_paths, lock_path.clone())?;
    let policy = maybe_policy.unwrap_or_default();
    let firewall = FirewallContext::from_host_bindings(
        workspace_fs.root(),
        root.as_ref(),
        &policy_paths,
        lock_path.as_ref(),
        &secret_files,
    );
    let forbidden_file_ids = collect_forbidden_ids(
        &policy_paths,
        lock_path.as_ref(),
        &secret_files,
        &db_bindings,
    );

    Ok(McpConfig {
        workspace_fs,
        policy,
        lock,
        root,
        db_bindings,
        secret_files,
        https_opts: HttpsRuntimeOptions::default(),
        firewall,
        forbidden_file_ids,
    })
}

fn collect_forbidden_ids(
    policy_paths: &[PathBuf],
    lock_path: Option<&PathBuf>,
    secret_files: &BTreeMap<String, PathBuf>,
    db_bindings: &BTreeMap<String, String>,
) -> BTreeSet<FileIdentity> {
    let mut ids = BTreeSet::new();
    for p in policy_paths {
        if let Some(id) = host_file_identity(p) {
            ids.insert(id);
        }
    }
    if let Some(l) = lock_path
        && let Some(id) = host_file_identity(l)
    {
        ids.insert(id);
    }
    for p in secret_files.values() {
        if let Some(id) = host_file_identity(p) {
            ids.insert(id);
        }
    }
    for v in db_bindings.values() {
        if !crate::db::is_postgres_uri(v)
            && let Some(id) = host_file_identity(&PathBuf::from(v))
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
