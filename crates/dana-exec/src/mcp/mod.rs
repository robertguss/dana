#![forbid(unsafe_code)]

pub mod firewall;
pub mod rpc;
pub mod tools;
mod worker;

pub use worker::mcp_worker_cli;

use crate::formats::fs_safe::{FileIdentity, HostFs, host_file_identity};
use crate::mcp::firewall::FirewallContext;
use crate::runtime::args::effective_metadata_paths;
use crate::runtime::loader::{is_forbidden_host_id, load_mcp_workspace_opts};
use crate::runtime::read_host_policy_and_lock;
use dana_core::firewall::FirewallRules;
use dana_core::frontend::SourceBundle;
use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::Policy;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::io::{self, BufReader};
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

    pub fn load_workspace_bundle(&self, rel: &str) -> Result<(PathBuf, SourceBundle), String> {
        self.load_workspace_bundle_with_excerpts(rel, true)
    }

    pub fn load_workspace_bundle_with_excerpts(
        &self,
        rel: &str,
        include_excerpts: bool,
    ) -> Result<(PathBuf, SourceBundle), String> {
        load_mcp_workspace_opts(
            &self.workspace_fs,
            rel,
            &self.forbidden_file_ids,
            &self.host_file_paths,
            include_excerpts,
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

fn reject_forbidden_mcp_env() -> Result<(), String> {
    for (k, _) in env::vars_os() {
        let key = k.to_string_lossy();
        if key.starts_with("DANA_SECRET_") {
            return Err(
                "DANA_SECRET_* environment variables are forbidden on 'dana mcp' (zero live secret access)"
                    .into(),
            );
        }
        if key.starts_with("DANA_DB_") {
            return Err(
                "DANA_DB_* environment variables are forbidden on 'dana mcp' (zero live data access)"
                    .into(),
            );
        }
        if key == "DANA_ROOT" {
            return Err(
                "DANA_ROOT environment variable is forbidden on 'dana mcp' (zero live data access)"
                    .into(),
            );
        }
        if key == "DANA_LEDGER" {
            return Err(
                "DANA_LEDGER environment variable is forbidden on 'dana mcp' (zero ledger access)"
                    .into(),
            );
        }
        if key == "DANA_MAX_MEMORY_MB" {
            return Err(
                "DANA_MAX_MEMORY_MB environment variable is forbidden on 'dana mcp'".into(),
            );
        }
    }
    Ok(())
}

const FORBIDDEN_MCP_FLAGS: [(&str, &str); 13] = [
    (
        "--allow-export",
        "--allow-export is forbidden on 'dana mcp'",
    ),
    (
        "--allow-preview",
        "--allow-preview is forbidden on 'dana mcp'",
    ),
    (
        "--show-constants",
        "--show-constants is forbidden on 'dana mcp'",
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
    (
        "--ledger",
        "--ledger is forbidden on 'dana mcp' (zero ledger access)",
    ),
    (
        "--resume",
        "--resume is forbidden on 'dana mcp' (zero ledger access)",
    ),
    (
        "--idempotency-key",
        "--idempotency-key is forbidden on 'dana mcp' (zero ledger access)",
    ),
    (
        "--expected-policy-sha256",
        "--expected-policy-sha256 is forbidden on 'dana mcp'",
    ),
    (
        "--expected-lock-sha256",
        "--expected-lock-sha256 is forbidden on 'dana mcp'",
    ),
    (
        "--input-manifest",
        "--input-manifest is forbidden on 'dana mcp' (zero live data access)",
    ),
    (
        "--max-memory-mb",
        "--max-memory-mb is forbidden on 'dana mcp'",
    ),
];

fn reject_forbidden_mcp_flags(rest: &[String]) -> Result<(), String> {
    for arg in rest {
        for (flag, reason) in FORBIDDEN_MCP_FLAGS {
            if arg == flag || arg.starts_with(&format!("{flag}=")) {
                return Err(reason.into());
            }
        }
    }
    Ok(())
}

fn parse_mcp_cli_flags(
    rest: &[String],
) -> Result<(PathBuf, Vec<PathBuf>, Option<PathBuf>), String> {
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
                    FirewallRules::<Vec<u8>>::default().scrub_error(arg)
                ));
            }
        }
        i += 1;
    }

    let workspace_dir = workspace.ok_or_else(|| {
        "usage: dana mcp --workspace DIR [--policy PATH]... [--lock PATH]".to_owned()
    })?;
    Ok((workspace_dir, policy_paths, lock_path))
}

fn parse_mcp_config(
    rest: &[String],
    mut worker: Option<worker::CompileWorker>,
) -> Result<McpConfig, String> {
    reject_forbidden_mcp_env()?;
    reject_forbidden_mcp_flags(rest)?;
    let (workspace_dir, policy_paths, lock_path) = parse_mcp_cli_flags(rest)?;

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
    paths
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
