#![forbid(unsafe_code)]

pub mod firewall;
pub mod rpc;
pub mod tools;
mod worker;

pub use worker::mcp_worker_cli;

use crate::db::is_postgres_uri;
use crate::formats::fs_safe::{FileIdentity, HostFs, host_file_identity};
use crate::mcp::firewall::{FirewallContext, extract_pg_uri_file_paths};
use crate::runtime::args::effective_metadata_paths;
use crate::runtime::loader::{has_multiple_hardlinks, is_forbidden_host_id, load_mcp_workspace};
use crate::runtime::read_host_policy_and_lock;
use dana_core::frontend::SourceBundle;
use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::Policy;
use dana_core::host::{is_valid_rel_path, sanitize_display};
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
    pub firewall: FirewallContext,
    host_file_paths: Vec<PathBuf>,
    forbidden_file_ids: BTreeSet<FileIdentity>,
    worker: Option<worker::CompileWorker>,
}

impl fmt::Debug for McpConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("McpConfig")
            .field("workspace", &self.workspace_fs.root())
            .field("policy", &self.policy)
            .field("lock", &self.lock)
            .field("firewall", &self.firewall)
            .finish()
    }
}

impl McpConfig {
    pub fn new(
        workspace: PathBuf,
        policy: Policy,
        lock: Option<SchemaLock>,
    ) -> Result<Self, String> {
        Self::with_host_files(workspace, policy, lock, &[], None)
    }

    pub fn with_host_files(
        workspace: PathBuf,
        policy: Policy,
        lock: Option<SchemaLock>,
        policy_paths: &[PathBuf],
        lock_path: Option<&PathBuf>,
    ) -> Result<Self, String> {
        let workspace_fs = HostFs::new(&workspace)?;
        let host_file_paths = collect_host_file_paths(policy_paths, lock_path);
        for hf in &host_file_paths {
            if path_resides_inside(hf, workspace_fs.root()) {
                return Err("host-protected file must not reside inside agent workspace".into());
            }
        }
        let empty_dbs = BTreeMap::new();
        let empty_secs = BTreeMap::new();
        let firewall = FirewallContext::from_host_bindings(
            &workspace,
            workspace_fs.root(),
            None,
            policy_paths,
            lock_path,
            &empty_dbs,
            &empty_secs,
        );
        let forbidden_file_ids = collect_forbidden_ids(&host_file_paths);
        Ok(Self {
            workspace_fs,
            policy,
            lock,
            firewall,
            host_file_paths,
            forbidden_file_ids,
            worker: None,
        })
    }

    #[must_use]
    pub fn is_forbidden_host_identity(&self, id: FileIdentity) -> bool {
        is_forbidden_host_id(id, &self.forbidden_file_ids, &self.host_file_paths)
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
        if self.is_forbidden_host_identity(id) {
            return Err("workspace file aliases a host-protected file".into());
        }
        if has_multiple_hardlinks(&file) {
            return Err("workspace file hardlinks are forbidden".into());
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

    pub fn load_workspace_bundle(&self, rel: &str) -> Result<(PathBuf, SourceBundle), String> {
        load_mcp_workspace(
            &self.workspace_fs,
            rel,
            &self.forbidden_file_ids,
            &self.host_file_paths,
        )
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
    for (k, _) in env::vars() {
        if k.starts_with("DANA_SECRET_") {
            return Err(
                "DANA_SECRET_* environment variables are forbidden on 'dana mcp' (zero live secret access)"
                    .into(),
            );
        }
        if k.starts_with("DANA_DB_") {
            return Err(
                "DANA_DB_* environment variables are forbidden on 'dana mcp' (zero live data access)"
                    .into(),
            );
        }
        if k == "DANA_ROOT" {
            return Err(
                "DANA_ROOT environment variable is forbidden on 'dana mcp' (zero live data access)"
                    .into(),
            );
        }
    }
    for arg in rest {
        for (flag, reason) in [
            (
                "--allow-export",
                "--allow-export is forbidden on 'dana mcp'",
            ),
            (
                "--allow-preview",
                "--allow-preview is forbidden on 'dana mcp'",
            ),
            (
                "--root",
                "--root is forbidden on 'dana mcp' (zero live data access)",
            ),
            (
                "--db",
                "--db is forbidden on 'dana mcp' (zero live data access)",
            ),
            (
                "--secret-file",
                "--secret-file is forbidden on 'dana mcp' (zero live secret access)",
            ),
        ] {
            if arg == flag || arg.starts_with(&format!("{flag}=")) {
                return Err(reason.into());
            }
        }
    }

    let mut workspace: Option<PathBuf> = None;
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;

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
        "usage: dana mcp --workspace DIR [--policy PATH]... [--lock PATH]".to_owned()
    })?;

    let (effective_policy_paths, effective_lock_path) =
        effective_metadata_paths(&policy_paths, lock_path)?;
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

    let mut cfg = McpConfig::with_host_files(
        workspace_dir,
        policy,
        lock,
        &effective_policy_paths,
        effective_lock_path.as_ref(),
    )?;
    cfg.worker = worker;
    Ok(cfg)
}

fn collect_host_file_paths(policy_paths: &[PathBuf], lock_path: Option<&PathBuf>) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = Vec::new();
    paths.extend(policy_paths.iter().cloned());
    if let Some(l) = lock_path {
        paths.push(l.clone());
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
