//! Embedded zero-crate reactive HTTP/JSON kernel (`dana kernel`) for notebooks and AI tooling.
//!
//! # Architecture & Security
//! - Compiled under `#[forbid(unsafe_code)]` with zero external crates (`std::net::TcpListener`).
//! - Binds strictly to loopback addresses (`127.0.0.1`, `localhost`, `::1`).
//! - Requires `Authorization: Bearer <token>` on every endpoint except `GET /v1/health`.
//! - Enforces work-dir path confinement, `dana.policy` sensitivity ceilings, and central
//!   `[REDACTED:<tags>]` serialization across values, table pagination, `profile()`, SVG charts,
//!   and `.dana` / HTML / Markdown exports.

pub mod dag;
pub mod export;
pub mod protocol;
pub mod server;

use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::JoinHandle;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::core::syntax::{Policy, TagSet};
use crate::db::schema_lock::SchemaLockFile;
use crate::vm::VmConfig;

use self::dag::KernelEngine;
use self::protocol::{json_obj, json_str, json_u64, json_usize};
use self::server::{bind_loopback_listener, run_http_server};
use crate::formats::json::to_json_compact;

static TOKEN_SEQ: AtomicU64 = AtomicU64::new(1);

/// Runtime configuration for [`start_kernel_server`] and `dana kernel`.
#[derive(Clone, Debug)]
pub struct KernelConfig {
    pub host: String,
    pub port: u16,
    /// Bearer auth token; empty generates a fresh 32-byte random hex token at startup.
    pub token: String,
    pub ready_file: Option<PathBuf>,
    pub work_dir: PathBuf,
    pub policy: Option<Policy>,
    pub schema_lock: Option<SchemaLockFile>,
    pub db_bindings: Vec<(String, String)>,
    pub sqlite_attachments: Vec<(Option<String>, String, String)>,
    pub show_sensitive: TagSet,
    pub vm_cfg: VmConfig,
}

impl Default for KernelConfig {
    fn default() -> Self {
        Self {
            host: "127.0.0.1".to_string(),
            port: 0,
            token: String::new(),
            ready_file: None,
            work_dir: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            policy: None,
            schema_lock: None,
            db_bindings: Vec::new(),
            sqlite_attachments: Vec::new(),
            show_sensitive: TagSet::empty(),
            vm_cfg: VmConfig::default(),
        }
    }
}

/// Live handle to an embedded background `dana kernel` HTTP server.
#[derive(Debug)]
pub struct KernelHandle {
    url: String,
    port: u16,
    token: String,
    stop_flag: Arc<AtomicBool>,
    join_handle: Option<JoinHandle<()>>,
    done_rx: Mutex<mpsc::Receiver<()>>,
}

impl KernelHandle {
    /// Base loopback URL (`http://127.0.0.1:<port>`).
    #[must_use]
    pub fn url(&self) -> &str {
        &self.url
    }

    /// Bound TCP port.
    #[must_use]
    pub const fn port(&self) -> u16 {
        self.port
    }

    /// Active Bearer authentication token.
    #[must_use]
    pub fn token(&self) -> &str {
        &self.token
    }

    /// Signal shutdown and wait for the listener thread to exit.
    pub fn shutdown(mut self) {
        self.stop_internal();
    }

    /// Block until the server stops via `/v1/shutdown` or an unrecoverable error.
    pub fn wait(mut self) {
        if let Ok(rx) = self.done_rx.lock() {
            let _ = rx.recv();
        }
        if let Some(jh) = self.join_handle.take() {
            let _ = jh.join();
        }
    }

    fn stop_internal(&mut self) {
        self.stop_flag.store(true, Ordering::SeqCst);
        wake_loopback(&self.url);
        if let Some(jh) = self.join_handle.take() {
            let _ = jh.join();
        }
    }
}

impl Drop for KernelHandle {
    fn drop(&mut self) {
        self.stop_internal();
    }
}

fn wake_loopback(url: &str) {
    let Some(authority) = url.strip_prefix("http://") else {
        return;
    };
    if let Ok(mut stream) = std::net::TcpStream::connect(authority) {
        use std::io::Write as _;
        let _ = write!(
            stream,
            "GET /v1/health HTTP/1.1\r\nHost: {authority}\r\nConnection: close\r\n\r\n"
        );
    }
}

/// Validate that `host` resolves to loopback only (`127.0.0.1`, `localhost`, `::1`, `[::1]`).
///
/// # Errors
/// Returns an error string if a non-loopback address or wildcard (`0.0.0.0`) is supplied.
pub fn validate_loopback_host(host: &str) -> Result<String, String> {
    let trimmed = host.trim();
    if trimmed.eq_ignore_ascii_case("localhost") {
        return Ok("127.0.0.1".to_string());
    }
    if trimmed == "127.0.0.1" {
        return Ok("127.0.0.1".to_string());
    }
    if trimmed == "::1" || trimmed == "[::1]" {
        return Ok("::1".to_string());
    }
    Err(format!(
        "dana kernel refuses non-loopback host `{trimmed}` (only 127.0.0.1, localhost, and ::1 are allowed)"
    ))
}

fn generate_random_hex_token() -> String {
    let mut bytes = [0u8; 32];
    let mut read_ok = false;
    if let Ok(mut f) = fs::File::open("/dev/urandom") {
        use std::io::Read as _;
        if f.read_exact(&mut bytes).is_ok() {
            read_ok = true;
        }
    }
    if !read_ok {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let pid = u128::from(std::process::id());
        let seq = u128::from(TOKEN_SEQ.fetch_add(1, Ordering::Relaxed));
        let mut state: u64 = (nanos as u64)
            ^ ((nanos >> 64) as u64)
            ^ (pid as u64).rotate_left(17)
            ^ (seq as u64).rotate_left(41)
            ^ 0x9E37_79B9_7F4A_7C15;
        for b in &mut bytes {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *b = (state & 0xFF) as u8;
        }
    }
    let mut out = String::with_capacity(64);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn write_ready_file(path: &PathBuf, payload: &str) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create ready-file directory: {e}"))?;
    }
    let seq = TOKEN_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("kernel-ready.json");
    let tmp_path = path.with_file_name(format!(".{file_name}.tmp.{pid}.{seq}"));

    #[cfg(unix)]
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp_path)
        .map_err(|e| format!("failed to create ready-file `{}`: {e}", tmp_path.display()))?;
    #[cfg(not(unix))]
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| format!("failed to create ready-file `{}`: {e}", tmp_path.display()))?;

    {
        use std::io::Write as _;
        file.write_all(payload.as_bytes())
            .and_then(|()| file.write_all(b"\n"))
            .and_then(|()| file.sync_all())
            .map_err(|e| format!("failed writing ready-file: {e}"))?;
    }
    #[cfg(unix)]
    {
        let _ = fs::set_permissions(&tmp_path, fs::Permissions::from_mode(0o600));
    }
    fs::rename(&tmp_path, path)
        .map_err(|e| format!("failed committing ready-file `{}`: {e}", path.display()))
}

/// Start an embedded `dana kernel` HTTP/1.1 server on loopback.
///
/// # Errors
/// Returns an error if `host` is not loopback, `work_dir` cannot be canonicalized, policy forbids
/// requested `show_sensitive` tags, TCP bind fails, or `ready_file` cannot be written.
pub fn start_kernel_server(cfg: KernelConfig) -> Result<KernelHandle, String> {
    let bind_host = validate_loopback_host(&cfg.host)?;
    if let Some(policy) = &cfg.policy
        && policy.forbid_repl_sensitive
        && !cfg.show_sensitive.is_empty()
    {
        return Err(
            "privacy policy forbids `--show-sensitive` (`forbid repl_show_sensitive`)".to_string(),
        );
    }

    let token = if cfg.token.trim().is_empty() {
        generate_random_hex_token()
    } else {
        cfg.token.trim().to_string()
    };

    let engine = KernelEngine::new(cfg.clone())?;
    let (listener, port) = bind_loopback_listener(&bind_host, cfg.port)?;
    let url = if bind_host == "::1" {
        format!("http://[::1]:{port}")
    } else {
        format!("http://{bind_host}:{port}")
    };

    if let Some(ready_path) = &cfg.ready_file {
        let ready_json = to_json_compact(&json_obj(vec![
            ("url", json_str(&url)),
            ("port", json_usize(usize::from(port))),
            ("token", json_str(&token)),
            ("pid", json_u64(u64::from(std::process::id()))),
        ]));
        write_ready_file(ready_path, &ready_json)?;
    }

    let stop_flag = Arc::new(AtomicBool::new(false));
    let (done_tx, done_rx) = mpsc::channel();
    let state = Arc::new(Mutex::new(engine));
    let srv_stop = Arc::clone(&stop_flag);
    let srv_token = token.clone();
    let jh = std::thread::spawn(move || {
        run_http_server(listener, state, srv_token, srv_stop);
        let _ = done_tx.send(());
    });

    Ok(KernelHandle {
        url,
        port,
        token,
        stop_flag,
        join_handle: Some(jh),
        done_rx: Mutex::new(done_rx),
    })
}

/// CLI blocking runner for `dana kernel`: starts the loopback server, announces readiness, and
/// serves requests until `/v1/shutdown`.
#[must_use]
pub fn run_kernel_blocking(cfg: KernelConfig) -> i32 {
    let has_ready_file = cfg.ready_file.is_some();
    match start_kernel_server(cfg) {
        Ok(handle) => {
            if !has_ready_file {
                let ready_json = to_json_compact(&json_obj(vec![
                    ("url", json_str(handle.url())),
                    ("port", json_usize(usize::from(handle.port()))),
                    ("token", json_str(handle.token())),
                    ("pid", json_u64(u64::from(std::process::id()))),
                ]));
                println!("{ready_json}");
                use std::io::Write as _;
                let _ = std::io::stdout().flush();
            }
            handle.wait();
            0
        }
        Err(e) => {
            eprintln!("dana kernel: {e}");
            1
        }
    }
}
