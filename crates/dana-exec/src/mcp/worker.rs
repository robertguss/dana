#![forbid(unsafe_code)]

use super::{MAX_WORKSPACE_FILE_BYTES, rpc::MAX_RPC_LINE_BYTES, tools::compile_source};
use crate::runtime::HostConfigKind;
use dana_core::host::{
    lock::parse_lock,
    policy::{intersect_policies, parse_policy},
};
use std::{
    env,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

const MAX_CONFIG_BYTES: usize = 16 * 1024 * 1024;
#[cfg(target_os = "linux")]
const VIRTUAL_MEMORY_KIB: usize = 512 * 1024;
const TIME_LIMIT: Duration = Duration::from_secs(5);
const POLICY: u8 = 0;
const LOCK: u8 = 1;
const SOURCE: u8 = 2;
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
}

impl CompileTool {
    fn arg(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Explain => "explain",
            Self::Test => "test",
        }
    }
}

pub(super) enum WorkerError {
    Io,
    Timeout,
    Failed,
    OutputLimit,
}

impl WorkerError {
    pub(super) fn message(&self) -> &'static str {
        match self {
            Self::Io => "compiler worker communication failed",
            Self::Timeout => "compiler worker exceeded its time limit",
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
        source: &[u8],
    ) -> Result<Result<String, String>, WorkerError> {
        let mut child = spawn_worker_process(&self.exe, tool.arg()).map_err(|_| WorkerError::Io)?;
        let output = supervise(&mut child, TIME_LIMIT, |mut stdin| {
            stdin.write_all(&self.config)?;
            write_record(&mut stdin, SOURCE, source)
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
        "ulimit -v \"$1\" 2>/dev/null || true; shift; exec \"$@\"",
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

fn supervise(
    child: &mut Child,
    timeout: Duration,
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
            loop {
                match child.try_wait().map_err(|_| WorkerError::Io)? {
                    Some(status) if status.success() => break,
                    Some(_) => return Err(WorkerError::Failed),
                    None if Instant::now() >= deadline => return Err(WorkerError::Timeout),
                    None => thread::sleep(Duration::from_millis(5)),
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

pub fn mcp_worker_cli(args: &[String]) -> Result<(), String> {
    let tool = match args {
        [arg] if arg == "check" => CompileTool::Check,
        [arg] if arg == "explain" => CompileTool::Explain,
        [arg] if arg == "test" => CompileTool::Test,
        _ => return Err("invalid compiler worker command".into()),
    };
    let mut stdin = io::stdin().lock();
    let mut policies = Vec::new();
    let mut lock = None;
    let mut remaining = MAX_CONFIG_BYTES;
    let source = loop {
        let mut header = [0; 5];
        stdin
            .read_exact(&mut header)
            .map_err(|_| "incomplete compiler worker input")?;
        let [tag, a, b, c, d] = header;
        let len = u32::from_be_bytes([a, b, c, d]) as usize;
        match tag {
            SOURCE if len <= MAX_WORKSPACE_FILE_BYTES => (),
            POLICY | LOCK if len <= remaining.saturating_sub(5) && remaining >= 5 => {
                remaining -= len + 5;
            }
            _ => return Err("invalid compiler worker input".into()),
        }
        let mut data = vec![0; len];
        stdin
            .read_exact(&mut data)
            .map_err(|_| "incomplete compiler worker input")?;
        match tag {
            SOURCE => break data,
            POLICY => policies.push(parse_policy(&data).map_err(|_| "invalid worker policy")?),
            LOCK if lock.is_none() => {
                lock = Some(parse_lock(&data).map_err(|_| "invalid worker schema lock")?);
            }
            _ => return Err("invalid compiler worker input".into()),
        }
    };
    let policy = intersect_policies(&policies);
    let (mut status, mut text) = match compile_source(tool, &source, &policy, lock.as_ref()) {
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

        let mut good = child("printf ok")?;
        assert!(matches!(supervise(&mut good, TIME_LIMIT, |_| Ok(())), Ok(out) if out == b"ok"));
        Ok(())
    }

    #[test]
    fn broker_returns_a_request_error_after_worker_exit_and_keeps_serving() -> Result<(), String> {
        use crate::mcp::McpConfig;
        use dana_core::{frontend::json, host::policy::Policy};
        use std::collections::BTreeMap;

        let mut cfg = McpConfig::new(
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples"),
            Policy::default(),
            None,
            None,
            BTreeMap::new(),
            BTreeMap::new(),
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
