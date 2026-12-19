#![forbid(unsafe_code)]

use super::{MAX_WORKSPACE_FILE_BYTES, rpc::MAX_RPC_LINE_BYTES, tools::compile_bundle};
use crate::runtime::HostConfigKind;
use dana_core::frontend::{SourceBundle, imports::MAX_IMPORT_FILES};
use dana_core::host::{
    lock::{SchemaLock, parse_lock},
    policy::{Policy, intersect_policies, parse_policy},
};
use std::{
    collections::BTreeMap,
    env,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

const MAX_CONFIG_BYTES: usize = 16 * 1024 * 1024;
const MAX_WORKER_PARAMS: usize = 256;
const MAX_WORKER_OPTIONS: usize = 16;
const MAX_WORKER_ALIASES: usize = MAX_IMPORT_FILES * 4;
const VIRTUAL_MEMORY_KIB: usize = 512 * 1024;
const PS_BIN: &str = "/bin/ps";
const TIME_LIMIT: Duration = Duration::from_secs(5);
const POLICY: u8 = 0;
const LOCK: u8 = 1;
const FILE: u8 = 3;
const ALIAS: u8 = 4;
const PARAM: u8 = 5;
const DONE: u8 = 6;
const OPTION: u8 = 7;
const WORKER_SAFE_ENV_KEYS: [&str; 7] = [
    "PATH",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "DYLD_FALLBACK_LIBRARY_PATH",
    "TZ",
    "LC_ALL",
    "LANG",
];

#[derive(Clone, Copy)]
pub(super) enum CompileTool {
    Check,
    Explain,
    Test,
    ColumnLineage,
}

impl CompileTool {
    fn arg(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Explain => "explain",
            Self::Test => "test",
            Self::ColumnLineage => "column_lineage",
        }
    }
}

pub(super) enum WorkerError {
    Io,
    Timeout,
    MemoryLimit,
    Failed,
    OutputLimit,
}

impl WorkerError {
    pub(super) fn message(&self) -> &'static str {
        match self {
            Self::Io => "compiler worker communication failed",
            Self::Timeout => "compiler worker exceeded its time limit",
            Self::MemoryLimit => "compiler worker exceeded its memory limit",
            Self::Failed => "compiler worker exited unsuccessfully",
            Self::OutputLimit => "compiler worker exceeded its output limit",
        }
    }
}

pub(super) struct CompileWorker {
    exe: PathBuf,
    config: Vec<u8>,
}

impl CompileWorker {
    pub(super) fn new(exe: PathBuf) -> Self {
        Self {
            exe,
            config: Vec::new(),
        }
    }

    pub(super) fn record_config(
        &mut self,
        kind: HostConfigKind,
        contents: &[u8],
    ) -> Result<(), String> {
        let remaining = MAX_CONFIG_BYTES - self.config.len();
        if contents.len() > remaining.saturating_sub(5) || remaining < 5 {
            return Err("host policy and lock exceed compiler worker input limit".into());
        }
        let tag = match kind {
            HostConfigKind::Policy => POLICY,
            HostConfigKind::Lock => LOCK,
        };
        write_record(&mut self.config, tag, contents)
            .map_err(|_| "cannot record compiler worker configuration".to_owned())
    }

    pub(super) fn run(
        &self,
        tool: CompileTool,
        bundle: &SourceBundle,
        params: &BTreeMap<String, String>,
        options: &BTreeMap<String, String>,
    ) -> Result<Result<String, String>, WorkerError> {
        let mut payload = Vec::new();
        for (path, bytes) in &bundle.files {
            write_pair_record(&mut payload, FILE, path.as_bytes(), bytes)
                .map_err(|_| WorkerError::Io)?;
        }
        for (alias, target) in &bundle.aliases {
            write_pair_record(&mut payload, ALIAS, alias.as_bytes(), target.as_bytes())
                .map_err(|_| WorkerError::Io)?;
        }
        for (k, v) in params {
            write_pair_record(&mut payload, PARAM, k.as_bytes(), v.as_bytes())
                .map_err(|_| WorkerError::Io)?;
        }
        for (k, v) in options {
            write_pair_record(&mut payload, OPTION, k.as_bytes(), v.as_bytes())
                .map_err(|_| WorkerError::Io)?;
        }
        write_record(&mut payload, DONE, bundle.entry.as_bytes()).map_err(|_| WorkerError::Io)?;
        if self.config.len().saturating_add(payload.len()) > MAX_CONFIG_BYTES {
            return Err(WorkerError::Io);
        }
        let mut child = spawn_worker_process(&self.exe, tool.arg()).map_err(|_| WorkerError::Io)?;
        let output = supervise(&mut child, TIME_LIMIT, |mut stdin| {
            stdin.write_all(&self.config)?;
            stdin.write_all(&payload)
        })?;
        let (&status, text) = output.split_first().ok_or(WorkerError::Io)?;
        let text = std::str::from_utf8(text).map_err(|_| WorkerError::Io)?;
        match status {
            0 => Ok(Ok(text.to_owned())),
            1 => Ok(Err(text.to_owned())),
            2 => Err(WorkerError::OutputLimit),
            _ => Err(WorkerError::Io),
        }
    }
}

fn apply_safe_worker_env(cmd: &mut Command) {
    cmd.env_clear();
    for key in WORKER_SAFE_ENV_KEYS {
        if let Some(val) = env::var_os(key) {
            cmd.env(key, val);
        }
    }
}

#[cfg(target_os = "linux")]
fn spawn_worker_process(exe: &Path, tool_arg: &str) -> io::Result<Child> {
    let mut cmd = Command::new("/bin/sh");
    cmd.args([
        "-c",
        "ulimit -v \"$1\" && shift && exec \"$@\"",
        "dana-compiler",
    ])
    .arg(VIRTUAL_MEMORY_KIB.to_string())
    .arg(exe)
    .args(["--mcp-worker", tool_arg]);
    apply_safe_worker_env(&mut cmd);
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
}

#[cfg(not(target_os = "linux"))]
fn spawn_worker_process(exe: &Path, tool_arg: &str) -> io::Result<Child> {
    let mut cmd = Command::new(exe);
    cmd.args(["--mcp-worker", tool_arg]);
    apply_safe_worker_env(&mut cmd);
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
}

fn child_rss_kib_with(ps_bin: &Path, pid: u32) -> Result<Option<u64>, WorkerError> {
    let out = Command::new(ps_bin)
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .env_clear()
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .map_err(|_| WorkerError::Io)?;
    if !out.status.success() {
        return Ok(None);
    }
    let text = std::str::from_utf8(&out.stdout).map_err(|_| WorkerError::Io)?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    trimmed.parse().map(Some).map_err(|_| WorkerError::Io)
}

fn default_rss_limit_kib() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        None
    }
    #[cfg(not(target_os = "linux"))]
    {
        Some(VIRTUAL_MEMORY_KIB as u64)
    }
}

fn supervise(
    child: &mut Child,
    timeout: Duration,
    write_input: impl FnOnce(std::process::ChildStdin) -> io::Result<()> + Send,
) -> Result<Vec<u8>, WorkerError> {
    supervise_with(child, timeout, default_rss_limit_kib(), write_input)
}

fn supervise_with(
    child: &mut Child,
    timeout: Duration,
    rss_limit_kib: Option<u64>,
    write_input: impl FnOnce(std::process::ChildStdin) -> io::Result<()> + Send,
) -> Result<Vec<u8>, WorkerError> {
    supervise_with_ps(
        child,
        timeout,
        rss_limit_kib,
        Path::new(PS_BIN),
        write_input,
    )
}

fn supervise_with_ps(
    child: &mut Child,
    timeout: Duration,
    rss_limit_kib: Option<u64>,
    ps_bin: &Path,
    write_input: impl FnOnce(std::process::ChildStdin) -> io::Result<()> + Send,
) -> Result<Vec<u8>, WorkerError> {
    let deadline = Instant::now() + timeout;
    thread::scope(|scope| {
        let result = (|| {
            let stdin = child.stdin.take().ok_or(WorkerError::Io)?;
            let stdout = child.stdout.take().ok_or(WorkerError::Io)?;
            let input = thread::Builder::new()
                .spawn_scoped(scope, move || write_input(stdin))
                .map_err(|_| WorkerError::Io)?;
            let output = thread::Builder::new()
                .spawn_scoped(scope, move || {
                    let mut bytes = Vec::new();
                    stdout
                        .take((MAX_RPC_LINE_BYTES + 1) as u64)
                        .read_to_end(&mut bytes)?;
                    Ok::<_, io::Error>(bytes)
                })
                .map_err(|_| WorkerError::Io)?;
            let mut ticks: u32 = 0;
            let mut rss_misses: u8 = 0;
            loop {
                match child.try_wait().map_err(|_| WorkerError::Io)? {
                    Some(status) if status.success() => break,
                    Some(_) => return Err(WorkerError::Failed),
                    None if Instant::now() >= deadline => return Err(WorkerError::Timeout),
                    None => {
                        if let Some(limit) = rss_limit_kib
                            && ticks.is_multiple_of(5)
                        {
                            match child_rss_kib_with(ps_bin, child.id())? {
                                Some(rss) => {
                                    rss_misses = 0;
                                    if rss > limit {
                                        return Err(WorkerError::MemoryLimit);
                                    }
                                }
                                None => match child.try_wait().map_err(|_| WorkerError::Io)? {
                                    Some(status) if status.success() => break,
                                    Some(_) => return Err(WorkerError::Failed),
                                    None => {
                                        rss_misses = rss_misses.saturating_add(1);
                                        if rss_misses >= 2 {
                                            return Err(WorkerError::Io);
                                        }
                                    }
                                },
                            }
                        }
                        ticks = ticks.wrapping_add(1);
                        thread::sleep(Duration::from_millis(5));
                    }
                }
            }
            input
                .join()
                .map_err(|_| WorkerError::Io)?
                .map_err(|_| WorkerError::Io)?;
            let bytes = output
                .join()
                .map_err(|_| WorkerError::Io)?
                .map_err(|_| WorkerError::Io)?;
            if bytes.len() > MAX_RPC_LINE_BYTES {
                return Err(WorkerError::OutputLimit);
            }
            Ok(bytes)
        })();
        if result.is_err() {
            let _ = child.kill();
            let _ = child.wait();
        }
        result
    })
}

fn write_record(mut output: impl Write, tag: u8, contents: &[u8]) -> io::Result<()> {
    let len = u32::try_from(contents.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "compiler input too large"))?;
    output.write_all(&[tag])?;
    output.write_all(&len.to_be_bytes())?;
    output.write_all(contents)
}

fn write_pair_record(
    mut output: impl Write,
    tag: u8,
    first: &[u8],
    second: &[u8],
) -> io::Result<()> {
    let first_len = u32::try_from(first.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "compiler input too large"))?;
    let total = 4usize
        .checked_add(first.len())
        .and_then(|n| n.checked_add(second.len()))
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "compiler input too large"))?;
    output.write_all(&[tag])?;
    output.write_all(&total.to_be_bytes())?;
    output.write_all(&first_len.to_be_bytes())?;
    output.write_all(first)?;
    output.write_all(second)
}

fn decode_pair(data: &[u8]) -> Result<(String, Vec<u8>), String> {
    if data.len() < 4 {
        return Err("invalid compiler worker pair record".into());
    }
    let first_len = u32::from_be_bytes([data[0], data[1], data[2], data[3]]) as usize;
    let rest = &data[4..];
    if first_len > rest.len() {
        return Err("invalid compiler worker pair length".into());
    }
    let first = std::str::from_utf8(&rest[..first_len])
        .map_err(|_| "invalid UTF-8 in compiler worker record")?
        .to_owned();
    Ok((first, rest[first_len..].to_vec()))
}

struct WorkerInput {
    bundle: SourceBundle,
    policies: Vec<Policy>,
    lock: Option<SchemaLock>,
    params: BTreeMap<String, String>,
    options: BTreeMap<String, String>,
}

fn read_worker_frame(
    stdin: &mut impl Read,
    remaining: &mut usize,
) -> Result<(u8, Vec<u8>), String> {
    let mut header = [0; 5];
    stdin
        .read_exact(&mut header)
        .map_err(|_| "incomplete compiler worker input")?;
    let [tag, a, b, c, d] = header;
    let len = u32::from_be_bytes([a, b, c, d]) as usize;
    if *remaining < 5 || len > *remaining - 5 {
        return Err("invalid compiler worker input".into());
    }
    *remaining -= len + 5;
    let mut data = vec![0; len];
    stdin
        .read_exact(&mut data)
        .map_err(|_| "incomplete compiler worker input")?;
    Ok((tag, data))
}

fn insert_utf8_pair(
    map: &mut BTreeMap<String, String>,
    limit: usize,
    data: &[u8],
    limit_err: &str,
    utf8_err: &str,
) -> Result<(), String> {
    if map.len() >= limit {
        return Err(limit_err.into());
    }
    let (key, val_bytes) = decode_pair(data)?;
    let val = String::from_utf8(val_bytes).map_err(|_| utf8_err.to_owned())?;
    map.insert(key, val);
    Ok(())
}

fn read_worker_input(stdin: &mut impl Read) -> Result<WorkerInput, String> {
    let mut policies = Vec::new();
    let mut lock = None;
    let mut files: Vec<(String, Vec<u8>)> = Vec::new();
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut params: BTreeMap<String, String> = BTreeMap::new();
    let mut options: BTreeMap<String, String> = BTreeMap::new();
    let mut remaining = MAX_CONFIG_BYTES;
    let entry = loop {
        let (tag, data) = read_worker_frame(stdin, &mut remaining)?;
        match tag {
            POLICY => policies.push(parse_policy(&data).map_err(|_| "invalid worker policy")?),
            LOCK if lock.is_none() => {
                lock = Some(parse_lock(&data).map_err(|_| "invalid worker schema lock")?);
            }
            FILE => {
                if files.len() >= MAX_IMPORT_FILES {
                    return Err("too many workspace files in compiler worker input".into());
                }
                let (path, content) = decode_pair(&data)?;
                if content.len() > MAX_WORKSPACE_FILE_BYTES {
                    return Err("workspace file exceeds compiler worker limit".into());
                }
                files.push((path, content));
            }
            ALIAS => insert_utf8_pair(
                &mut aliases,
                MAX_WORKER_ALIASES,
                &data,
                "too many aliases in compiler worker input",
                "invalid UTF-8 alias target in worker input",
            )?,
            PARAM => insert_utf8_pair(
                &mut params,
                MAX_WORKER_PARAMS,
                &data,
                "too many params in compiler worker input",
                "invalid UTF-8 param value in worker input",
            )?,
            OPTION => insert_utf8_pair(
                &mut options,
                MAX_WORKER_OPTIONS,
                &data,
                "too many options in compiler worker input",
                "invalid UTF-8 option value in worker input",
            )?,
            DONE => {
                let entry = String::from_utf8(data)
                    .map_err(|_| "invalid UTF-8 entry path in worker input")?;
                if entry.is_empty() || files.is_empty() {
                    return Err("missing entry file in compiler worker input".into());
                }
                break entry;
            }
            _ => return Err("invalid compiler worker input".into()),
        }
    };
    Ok(WorkerInput {
        bundle: SourceBundle::multi(entry, files, aliases),
        policies,
        lock,
        params,
        options,
    })
}

pub fn mcp_worker_cli(args: &[String]) -> Result<(), String> {
    let tool = match args {
        [arg] if arg == "check" => CompileTool::Check,
        [arg] if arg == "explain" => CompileTool::Explain,
        [arg] if arg == "test" => CompileTool::Test,
        [arg] if arg == "column_lineage" => CompileTool::ColumnLineage,
        _ => return Err("invalid compiler worker command".into()),
    };
    let mut stdin = io::stdin().lock();
    let input = read_worker_input(&mut stdin)?;
    let policy = intersect_policies(&input.policies);
    let (mut status, mut text) = match compile_bundle(
        tool,
        &input.bundle,
        &input.params,
        &input.options,
        &policy,
        input.lock.as_ref(),
    ) {
        Ok(text) => (0, text),
        Err(text) => (1, text),
    };
    if text.len() >= MAX_RPC_LINE_BYTES {
        status = 2;
        text.clear();
    }
    let mut stdout = io::stdout().lock();
    stdout
        .write_all(&[status])
        .and_then(|()| stdout.write_all(text.as_bytes()))
        .map_err(|_| "failed to write compiler worker response".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn supervision_reaps_failed_and_overdue_workers() -> io::Result<()> {
        let child = |script: &str| {
            Command::new("/bin/sh")
                .args(["-c", script])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
        };
        let mut failed = child("exit 1")?;
        assert!(matches!(
            supervise(&mut failed, TIME_LIMIT, |_| Ok(())),
            Err(WorkerError::Failed)
        ));
        assert!(failed.try_wait()?.is_some());

        let mut overdue = child("exec /bin/sleep 30")?;
        assert!(matches!(
            supervise(&mut overdue, Duration::from_millis(25), |_| Ok(())),
            Err(WorkerError::Timeout)
        ));
        assert!(overdue.try_wait()?.is_some());

        let mut mem_over = child("exec /bin/sleep 30")?;
        assert!(matches!(
            supervise_with(&mut mem_over, TIME_LIMIT, Some(1), |_| Ok(())),
            Err(WorkerError::MemoryLimit)
        ));
        assert!(mem_over.try_wait()?.is_some());

        let mut missing_ps = child("exec /bin/sleep 30")?;
        assert!(matches!(
            supervise_with_ps(
                &mut missing_ps,
                TIME_LIMIT,
                Some(1024 * 1024),
                Path::new("/nonexistent-dana-ps-bin"),
                |_| Ok(()),
            ),
            Err(WorkerError::Io)
        ));
        assert!(missing_ps.try_wait()?.is_some());

        let mut failing_ps = child("exec /bin/sleep 30")?;
        assert!(matches!(
            supervise_with_ps(
                &mut failing_ps,
                TIME_LIMIT,
                Some(1024 * 1024),
                Path::new("/bin/false"),
                |_| Ok(()),
            ),
            Err(WorkerError::Io)
        ));
        assert!(failing_ps.try_wait()?.is_some());

        let mut bad_ps = child("exec /bin/sleep 30")?;
        assert!(matches!(
            supervise_with_ps(
                &mut bad_ps,
                TIME_LIMIT,
                Some(1024 * 1024),
                Path::new("/bin/echo"),
                |_| Ok(()),
            ),
            Err(WorkerError::Io)
        ));
        assert!(bad_ps.try_wait()?.is_some());

        let mut good = child("printf ok")?;
        assert!(matches!(supervise(&mut good, TIME_LIMIT, |_| Ok(())), Ok(out) if out == b"ok"));
        Ok(())
    }

    #[test]
    fn broker_returns_a_request_error_after_worker_exit_and_keeps_serving() -> Result<(), String> {
        use crate::mcp::McpConfig;
        use dana_core::{frontend::json, host::policy::Policy};

        let mut cfg = McpConfig::new(
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples"),
            Policy::default(),
            None,
        )?;
        cfg.worker = Some(CompileWorker::new(PathBuf::from("/bin/false")));
        let input = concat!(
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"check","arguments":{"file":"expenses.dana"}}}"#,
            "\n",
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
            "\n",
        );
        let mut output = Vec::new();
        crate::mcp::rpc::serve_stdio(&cfg, input.as_bytes(), &mut output)?;
        let text = std::str::from_utf8(&output).map_err(|err| err.to_string())?;
        let replies = text
            .lines()
            .map(json::parse)
            .collect::<Result<Vec<_>, _>>()?;
        assert_eq!(replies.len(), 2);
        let error = replies[0].obj_get("error").ok_or("missing worker error")?;
        assert_eq!(
            error.obj_get("code"),
            Some(&json::Json::Number("-32603".into()))
        );
        assert!(replies[1].obj_get("result").is_some());
        Ok(())
    }
}
