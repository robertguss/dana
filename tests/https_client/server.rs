#![forbid(unsafe_code)]

use dana::ffi::tls::TlsServerAcceptor;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

static SERVER_SEQ: AtomicUsize = AtomicUsize::new(1);

#[derive(Clone, Debug)]
pub struct RecordedRequest {
    pub target: String,
    pub headers: BTreeMap<String, String>,
}

#[derive(Clone, Debug)]
pub struct ScriptedResponse {
    pub raw_wire: Vec<u8>,
    pub close_after: bool,
    pub delay: Duration,
}

impl ScriptedResponse {
    pub fn ok_json(body: &str) -> Self {
        Self::ok_with_headers(body.as_bytes(), &[], false)
    }

    pub fn ok_with_headers(body: &[u8], extra_headers: &[(&str, &str)], close_after: bool) -> Self {
        let mut raw = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n",
            body.len()
        )
        .into_bytes();
        for (k, v) in extra_headers {
            raw.extend_from_slice(format!("{k}: {v}\r\n").as_bytes());
        }
        if close_after {
            raw.extend_from_slice(b"Connection: close\r\n");
        } else {
            raw.extend_from_slice(b"Connection: keep-alive\r\n");
        }
        raw.extend_from_slice(b"\r\n");
        raw.extend_from_slice(body);
        Self {
            raw_wire: raw,
            close_after,
            delay: Duration::ZERO,
        }
    }

    pub fn ok_chunked(chunks: &[&[u8]], extra_headers: &[(&str, &str)]) -> Self {
        let mut raw = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n".to_vec();
        for (k, v) in extra_headers {
            raw.extend_from_slice(format!("{k}: {v}\r\n").as_bytes());
        }
        raw.extend_from_slice(b"Connection: keep-alive\r\n\r\n");
        for chunk in chunks {
            raw.extend_from_slice(format!("{:x}\r\n", chunk.len()).as_bytes());
            raw.extend_from_slice(chunk);
            raw.extend_from_slice(b"\r\n");
        }
        raw.extend_from_slice(b"0\r\n\r\n");
        Self {
            raw_wire: raw,
            close_after: false,
            delay: Duration::ZERO,
        }
    }

    pub fn raw(wire: Vec<u8>, close_after: bool) -> Self {
        Self {
            raw_wire: wire,
            close_after,
            delay: Duration::ZERO,
        }
    }

    pub fn with_delay(mut self, delay: Duration) -> Self {
        self.delay = delay;
        self
    }
}

pub type HandlerFn = Arc<dyn Fn(&RecordedRequest, usize) -> ScriptedResponse + Send + Sync>;

pub struct LocalTlsServer {
    pub addr: SocketAddr,
    pub cert_path: PathBuf,
    temp_dir: PathBuf,
    recorded: Arc<Mutex<Vec<RecordedRequest>>>,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl LocalTlsServer {
    pub fn start(san_host: &str, handler: HandlerFn) -> Result<Self, String> {
        let seq = SERVER_SEQ.fetch_add(1, Ordering::Relaxed);
        let temp_dir = env::temp_dir().join(format!("dana-tls-test-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&temp_dir);
        fs::create_dir_all(&temp_dir).map_err(|e| format!("create temp dir failed: {e}"))?;
        let cert_path = temp_dir.join("server.crt");
        let key_path = temp_dir.join("server.key");
        generate_cert_for_host(san_host, &cert_path, &key_path)?;

        let acceptor = TlsServerAcceptor::from_pem_files(
            &cert_path.to_string_lossy(),
            &key_path.to_string_lossy(),
        )?;
        let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| format!("bind failed: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("local_addr failed: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("set_nonblocking failed: {e}"))?;

        let recorded = Arc::new(Mutex::new(Vec::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let recorded_bg = Arc::clone(&recorded);
        let stop_bg = Arc::clone(&stop);
        let req_count = Arc::new(AtomicUsize::new(0));

        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((tcp, _)) => {
                        let _ = tcp.set_nonblocking(false);
                        let _ = tcp.set_read_timeout(Some(Duration::from_secs(5)));
                        let _ = tcp.set_write_timeout(Some(Duration::from_secs(5)));
                        let Ok(mut tls) = acceptor.accept(tcp) else {
                            continue;
                        };
                        let rec = Arc::clone(&recorded_bg);
                        let h = Arc::clone(&handler);
                        let cnt = Arc::clone(&req_count);
                        let _ = thread::spawn(move || {
                            serve_keepalive(&mut tls, &rec, &h, &cnt);
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Ok(Self {
            addr,
            cert_path,
            temp_dir,
            recorded,
            stop,
            handle: Some(handle),
        })
    }

    pub fn recorded_requests(&self) -> Vec<RecordedRequest> {
        match self.recorded.lock() {
            Ok(g) => g.clone(),
            Err(_) => Vec::new(),
        }
    }
}

impl Drop for LocalTlsServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        let _ = fs::remove_dir_all(&self.temp_dir);
    }
}

fn serve_keepalive(
    tls: &mut dana::ffi::tls::TlsStream,
    recorded: &Arc<Mutex<Vec<RecordedRequest>>>,
    handler: &HandlerFn,
    req_count: &Arc<AtomicUsize>,
) {
    let mut pending = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        let header_end = loop {
            if let Some(pos) = find_double_crlf(&pending) {
                break pos;
            }
            match tls.read(&mut buf) {
                Ok(0) | Err(_) => return,
                Ok(n) => pending.extend_from_slice(&buf[..n]),
            }
        };
        let req_bytes: Vec<u8> = pending.drain(..header_end + 4).collect();
        let Some(req) = parse_request(&req_bytes) else {
            return;
        };
        let idx = req_count.fetch_add(1, Ordering::Relaxed);
        if let Ok(mut g) = recorded.lock() {
            g.push(req.clone());
        }
        let resp = handler(&req, idx);
        if !resp.delay.is_zero() {
            thread::sleep(resp.delay);
        }
        if tls.write_all(&resp.raw_wire).is_err() {
            return;
        }
        let _ = tls.flush();
        if resp.close_after {
            return;
        }
    }
}

fn find_double_crlf(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

fn parse_request(raw: &[u8]) -> Option<RecordedRequest> {
    let text = std::str::from_utf8(raw).ok()?;
    let mut lines = text.split("\r\n");
    let first = lines.next()?;
    let mut parts = first.split(' ');
    let _method = parts.next()?;
    let target = parts.next()?.to_owned();
    let mut headers = BTreeMap::new();
    for line in lines {
        if line.is_empty() {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_owned());
        }
    }
    Some(RecordedRequest { target, headers })
}

pub fn generate_cert_for_host(host: &str, cert_path: &Path, key_path: &Path) -> Result<(), String> {
    let out = Command::new("openssl")
        .args([
            "req",
            "-x509",
            "-newkey",
            "rsa:2048",
            "-nodes",
            "-days",
            "2",
            "-subj",
            &format!("/CN={host}"),
            "-addext",
            &format!("subjectAltName=DNS:{host}"),
            "-keyout",
        ])
        .arg(key_path)
        .arg("-out")
        .arg(cert_path)
        .output()
        .map_err(|e| format!("failed to run openssl: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "openssl failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}
