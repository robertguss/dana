#![forbid(unsafe_code)]

use crate::db::{PostgresUri, SslMode};
use crate::ffi::{SecretBuf, TlsClientConfig, TlsStream, cleanse};
use dana_core::host::sanitize_display;
use std::collections::BTreeMap;
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::time::Duration;

const PG_PROTOCOL_V3: i32 = 196_608;
const PG_SSL_REQUEST_CODE: i32 = 80_877_103;
const PG_CANCEL_REQUEST_CODE: i32 = 80_877_102;
const DEFAULT_CONNECT_TIMEOUT: Duration = Duration::from_secs(30);
const DEFAULT_QUERY_IO_TIMEOUT: Duration = Duration::from_secs(300);
const CANCEL_TIMEOUT: Duration = Duration::from_secs(2);
pub const MAX_WIRE_MESSAGE_BYTES: usize = 64 * 1024 * 1024;
const MAX_SERVER_PARAMS: usize = 256;
const READ_CHUNK_BYTES: usize = 64 * 1024;

pub enum PgTransport {
    Plain(TcpStream),
    Tls(TlsStream),
}

impl fmt::Debug for PgTransport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plain(_) => f.write_str("PgTransport::Plain"),
            Self::Tls(_) => f.write_str("PgTransport::Tls"),
        }
    }
}

impl PgTransport {
    fn set_io_timeouts(&self, timeout: Duration) -> Result<(), String> {
        let res = match self {
            Self::Plain(s) => s
                .set_read_timeout(Some(timeout))
                .and_then(|()| s.set_write_timeout(Some(timeout))),
            Self::Tls(s) => s
                .set_read_timeout(Some(timeout))
                .and_then(|()| s.set_write_timeout(Some(timeout))),
        };
        res.map_err(|e| format!("cannot set PostgreSQL socket timeout: {e}"))
    }
}

impl Read for PgTransport {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Plain(s) => s.read(buf),
            Self::Tls(s) => s.read(buf),
        }
    }
}

impl Write for PgTransport {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            Self::Plain(s) => s.write(buf),
            Self::Tls(s) => s.write(buf),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Plain(s) => s.flush(),
            Self::Tls(s) => s.flush(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct PgFieldDesc {
    pub name: String,
    pub type_oid: u32,
    pub format_code: i16,
}

pub struct PgWire {
    transport: PgTransport,
    read_buf: Vec<u8>,
    read_pos: usize,
    read_len: usize,
    pub server_params: BTreeMap<String, String>,
    pub in_tls: bool,
    pub tls_verified_full: bool,
    pub peer_is_loopback: bool,
    pub usable: bool,
    endpoint: PgEndpoint,
    backend_key: Option<SecretBuf>,
    io_timed_out: bool,
}

struct PgEndpoint {
    address: SocketAddr,
    host: String,
    sslmode: SslMode,
    root_cert: Option<String>,
}

impl fmt::Debug for PgWire {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PgWire")
            .field("in_tls", &self.in_tls)
            .field("usable", &self.usable)
            .finish_non_exhaustive()
    }
}

impl PgWire {
    pub fn connect(uri: &PostgresUri) -> Result<Self, String> {
        let timeout = uri
            .connect_timeout_secs
            .map_or(DEFAULT_CONNECT_TIMEOUT, |secs| {
                Duration::from_secs(secs.max(1))
            });
        let tcp = connect_tcp(uri, timeout)?;
        set_io_timeouts(&tcp, timeout)?;
        let address = tcp
            .peer_addr()
            .map_err(|e| format!("PostgreSQL peer: {e}"))?;
        let peer_is_loopback = address.ip().is_loopback();
        let endpoint = PgEndpoint {
            address,
            host: uri.host.clone(),
            sslmode: uri.sslmode,
            root_cert: uri.sslrootcert.clone(),
        };
        let (transport, in_tls) = negotiate_tls(tcp, &endpoint)?;
        let tls_verified_full = in_tls && uri.sslmode == SslMode::VerifyFull;
        Ok(Self {
            transport,
            read_buf: vec![0u8; 16 * 1024],
            read_pos: 0,
            read_len: 0,
            server_params: BTreeMap::new(),
            in_tls,
            tls_verified_full,
            peer_is_loopback,
            usable: true,
            endpoint,
            backend_key: None,
            io_timed_out: false,
        })
    }

    pub(super) fn set_backend_key(&mut self, body: Vec<u8>) -> Result<(), String> {
        let key = SecretBuf::new(body);
        if key.len() != 8 || self.backend_key.is_some() {
            self.usable = false;
            return Err("invalid PostgreSQL cancellation key exchange".into());
        }
        self.backend_key = Some(key);
        Ok(())
    }

    #[must_use]
    pub fn peer_addr(&self) -> SocketAddr {
        self.endpoint.address
    }

    pub(super) fn set_query_io_timeout(&self, uri: &PostgresUri) -> Result<(), String> {
        let timeout = uri
            .io_timeout_secs
            .map_or(DEFAULT_QUERY_IO_TIMEOUT, |secs| {
                Duration::from_secs(secs.max(1))
            });
        self.transport.set_io_timeouts(timeout)
    }

    pub(super) fn cancel_if_timed_out(&self) {
        if self.io_timed_out {
            let _ = self.cancel();
        }
    }

    fn cancel(&self) -> Result<(), String> {
        let Some(key) = &self.backend_key else {
            return Ok(());
        };
        let tcp = TcpStream::connect_timeout(&self.endpoint.address, CANCEL_TIMEOUT)
            .map_err(|_| "cannot connect to PostgreSQL cancellation endpoint")?;
        set_io_timeouts(&tcp, CANCEL_TIMEOUT)?;
        let (mut transport, in_tls) = negotiate_tls(tcp, &self.endpoint)?;
        if !in_tls && (self.in_tls || !self.peer_is_loopback) {
            return Err("refusing unprotected PostgreSQL cancellation key transport".into());
        }
        let mut frame = [0u8; 16];
        frame[..4].copy_from_slice(&16i32.to_be_bytes());
        frame[4..8].copy_from_slice(&PG_CANCEL_REQUEST_CODE.to_be_bytes());
        frame[8..].copy_from_slice(key.as_bytes());
        let sent = transport.write_all(&frame);
        cleanse(&mut frame);
        sent.and_then(|()| transport.flush())
            .map_err(|_| "failed to send PostgreSQL cancellation".to_owned())?;
        let mut drain = [0u8; 256];
        while matches!(transport.read(&mut drain), Ok(n) if n > 0) {}
        Ok(())
    }

    fn io_failure(&mut self, op: &str, error: io::Error) -> String {
        self.usable = false;
        self.io_timed_out = matches!(
            error.kind(),
            io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
        );
        format!("PostgreSQL {op} failed: {error}")
    }

    pub fn insert_server_param(&mut self, key: String, val: String) {
        if self.server_params.contains_key(&key) || self.server_params.len() < MAX_SERVER_PARAMS {
            self.server_params.insert(key, val);
        }
    }

    pub fn read_exact_buffered(&mut self, mut dst: &mut [u8]) -> Result<(), String> {
        while !dst.is_empty() {
            if self.read_pos < self.read_len {
                let avail = self.read_len - self.read_pos;
                let take = avail.min(dst.len());
                dst[..take].copy_from_slice(&self.read_buf[self.read_pos..self.read_pos + take]);
                self.read_pos += take;
                dst = &mut dst[take..];
            } else {
                let n = match self.transport.read(&mut self.read_buf) {
                    Ok(n) => n,
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(self.io_failure("read", e)),
                };
                if n == 0 {
                    self.usable = false;
                    return Err("unexpected EOF from PostgreSQL server".into());
                }
                self.read_pos = 0;
                self.read_len = n;
            }
        }
        Ok(())
    }

    pub fn read_message(&mut self) -> Result<(u8, Vec<u8>), String> {
        let mut hdr = [0u8; 5];
        self.read_exact_buffered(&mut hdr)?;
        let (tag, body_len) = match parse_pg_frame_header(hdr) {
            Ok(v) => v,
            Err(e) => {
                self.usable = false;
                return Err(e);
            }
        };
        let mut body = Vec::with_capacity(body_len.min(READ_CHUNK_BYTES));
        let mut remaining = body_len;
        while remaining > 0 {
            let chunk = remaining.min(READ_CHUNK_BYTES);
            let old_len = body.len();
            body.resize(old_len + chunk, 0);
            self.read_exact_buffered(&mut body[old_len..old_len + chunk])?;
            remaining -= chunk;
        }
        Ok((tag, body))
    }

    pub fn write_all_flush(&mut self, bytes: &[u8]) -> Result<(), String> {
        if let Err(e) = self.transport.write_all(bytes) {
            return Err(self.io_failure("write", e));
        }
        if let Err(e) = self.transport.flush() {
            return Err(self.io_failure("flush", e));
        }
        Ok(())
    }

    pub fn send_tagged(&mut self, tag: u8, payload: &[u8]) -> Result<(), String> {
        let mut frame = Vec::with_capacity(5 + payload.len());
        append_tagged(&mut frame, tag, payload)?;
        self.write_all_flush(&frame)
    }

    pub fn send_startup(&mut self, uri: &PostgresUri) -> Result<(), String> {
        let mut body = Vec::new();
        body.extend_from_slice(&PG_PROTOCOL_V3.to_be_bytes());
        push_cstr(&mut body, "user")?;
        push_cstr(&mut body, &uri.user)?;
        push_cstr(&mut body, "database")?;
        push_cstr(&mut body, &uri.database)?;
        push_cstr(&mut body, "client_encoding")?;
        push_cstr(&mut body, "UTF8")?;
        push_cstr(&mut body, "TimeZone")?;
        push_cstr(&mut body, "UTC")?;
        push_cstr(&mut body, "DateStyle")?;
        push_cstr(&mut body, "ISO, YMD")?;
        body.push(0);

        let total_len = i32::try_from(body.len() + 4)
            .map_err(|_| "PostgreSQL startup message too large".to_owned())?;
        let mut frame = Vec::with_capacity(body.len() + 4);
        frame.extend_from_slice(&total_len.to_be_bytes());
        frame.extend_from_slice(&body);
        self.write_all_flush(&frame)
    }
}

fn connect_tcp(uri: &PostgresUri, timeout: Duration) -> Result<TcpStream, String> {
    let addrs = (uri.host.as_str(), uri.port)
        .to_socket_addrs()
        .map_err(|e| format!("DNS resolution failed for '{}': {e}", uri.host))?;
    let mut last_err = None;
    for addr in addrs {
        match TcpStream::connect_timeout(&addr, timeout) {
            Ok(tcp) => {
                let _ = tcp.set_nodelay(true);
                return Ok(tcp);
            }
            Err(e) => last_err = Some(e),
        }
    }
    Err(format!(
        "failed to connect to {}:{}: {}",
        uri.host,
        uri.port,
        last_err.map_or_else(|| "no resolved addresses".to_owned(), |e| e.to_string())
    ))
}

fn set_io_timeouts(tcp: &TcpStream, timeout: Duration) -> Result<(), String> {
    tcp.set_read_timeout(Some(timeout))
        .and_then(|()| tcp.set_write_timeout(Some(timeout)))
        .map_err(|e| format!("cannot set PostgreSQL socket timeout: {e}"))
}

fn negotiate_tls(mut tcp: TcpStream, endpoint: &PgEndpoint) -> Result<(PgTransport, bool), String> {
    if endpoint.sslmode == SslMode::Disable {
        return Ok((PgTransport::Plain(tcp), false));
    }

    let mut req = [0u8; 8];
    req[0..4].copy_from_slice(&8i32.to_be_bytes());
    req[4..8].copy_from_slice(&PG_SSL_REQUEST_CODE.to_be_bytes());
    tcp.write_all(&req)
        .map_err(|e| format!("failed to send SSLRequest: {e}"))?;
    tcp.flush()
        .map_err(|e| format!("failed to flush SSLRequest: {e}"))?;

    let mut resp = [0u8; 1];
    tcp.read_exact(&mut resp)
        .map_err(|e| format!("failed to read SSLRequest response: {e}"))?;

    match resp[0] {
        b'S' => {
            let tls_cfg = match endpoint.sslmode {
                SslMode::Disable => return Ok((PgTransport::Plain(tcp), false)),
                SslMode::Prefer | SslMode::Require => TlsClientConfig {
                    verify_peer: false,
                    verify_hostname: false,
                    ca_cert_path: None,
                },
                SslMode::VerifyCa => TlsClientConfig {
                    verify_peer: true,
                    verify_hostname: false,
                    ca_cert_path: endpoint.root_cert.clone(),
                },
                SslMode::VerifyFull => TlsClientConfig {
                    verify_peer: true,
                    verify_hostname: true,
                    ca_cert_path: endpoint.root_cert.clone(),
                },
            };
            let tls = TlsStream::connect(tcp, &endpoint.host, &tls_cfg)
                .map_err(|e| format!("PostgreSQL TLS handshake failed: {e}"))?;
            Ok((PgTransport::Tls(tls), true))
        }
        b'N' => {
            if endpoint.sslmode == SslMode::Prefer {
                Ok((PgTransport::Plain(tcp), false))
            } else {
                Err(format!(
                    "PostgreSQL server rejected TLS upgrade (sslmode={:?})",
                    endpoint.sslmode
                ))
            }
        }
        other => Err(format!(
            "unexpected byte 0x{other:02x} in response to PostgreSQL SSLRequest"
        )),
    }
}

pub fn parse_pg_frame_header(hdr: [u8; 5]) -> Result<(u8, usize), String> {
    let tag = hdr[0];
    let len_i32 = i32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]);
    if len_i32 < 4 {
        return Err(format!(
            "invalid PostgreSQL frame length {len_i32} for tag '{}'",
            tag as char
        ));
    }
    let body_len = (len_i32 - 4) as usize;
    if body_len > MAX_WIRE_MESSAGE_BYTES {
        return Err(format!(
            "PostgreSQL frame length {body_len} exceeds limit {MAX_WIRE_MESSAGE_BYTES}"
        ));
    }
    Ok((tag, body_len))
}

pub fn push_cstr(buf: &mut Vec<u8>, s: &str) -> Result<(), String> {
    if s.as_bytes().contains(&0) {
        return Err("PostgreSQL wire string contains interior NUL byte".into());
    }
    buf.extend_from_slice(s.as_bytes());
    buf.push(0);
    Ok(())
}

pub fn append_tagged(out: &mut Vec<u8>, tag: u8, payload: &[u8]) -> Result<(), String> {
    let len = i32::try_from(payload.len() + 4)
        .map_err(|_| "outgoing PostgreSQL frame exceeds i32::MAX".to_owned())?;
    out.push(tag);
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(payload);
    Ok(())
}

pub fn parse_cstr_list(bytes: &[u8]) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut start = 0;
    while start < bytes.len() {
        let Some(rel_nul) = bytes[start..].iter().position(|&b| b == 0) else {
            return Err("unterminated C string list in PostgreSQL message".into());
        };
        if rel_nul == 0 {
            break;
        }
        let s = std::str::from_utf8(&bytes[start..start + rel_nul])
            .map_err(|_| "invalid UTF-8 in PostgreSQL C string list".to_owned())?;
        out.push(s.to_owned());
        start += rel_nul + 1;
    }
    Ok(out)
}

pub fn parse_single_cstr(bytes: &[u8]) -> String {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[..end]).into_owned()
}

pub fn parse_param_status(bytes: &[u8]) -> Option<(String, String)> {
    let nul1 = bytes.iter().position(|&b| b == 0)?;
    let key = String::from_utf8_lossy(&bytes[..nul1]).into_owned();
    let rest = &bytes[nul1 + 1..];
    let nul2 = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    let val = String::from_utf8_lossy(&rest[..nul2]).into_owned();
    Some((key, val))
}

pub fn parse_error_response_sanitized(bytes: &[u8]) -> String {
    let mut severity: Option<String> = None;
    let mut code: Option<String> = None;
    let mut i = 0;
    while i < bytes.len() {
        let field_type = bytes[i];
        i += 1;
        if field_type == 0 {
            break;
        }
        let nul = bytes[i..]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(bytes.len() - i);
        let val = String::from_utf8_lossy(&bytes[i..i + nul]).into_owned();
        i += nul + 1;
        match field_type {
            b'V' => severity = Some(val),
            b'S' if severity.is_none() => severity = Some(val),
            b'C' => code = Some(val),
            _ => {}
        }
    }
    let safe_sev = match severity.as_deref() {
        Some("ERROR") => Some("ERROR"),
        Some("FATAL") => Some("FATAL"),
        Some("PANIC") => Some("PANIC"),
        _ => None,
    };
    let safe_code = code.as_deref().filter(|c| {
        c.len() == 5
            && c.bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
    });
    match (safe_sev, safe_code) {
        (Some(sev), Some(c)) => format!("PostgreSQL {sev} [SQLSTATE {}]", sanitize_display(c)),
        (None, Some(c)) => format!("PostgreSQL error [SQLSTATE {}]", sanitize_display(c)),
        (Some(sev), None) => format!("PostgreSQL {sev}"),
        (None, None) => "PostgreSQL server error".to_owned(),
    }
}

pub fn parse_param_description(bytes: &[u8]) -> Result<Vec<u32>, String> {
    if bytes.len() < 2 {
        return Err("truncated PostgreSQL ParameterDescription".into());
    }
    let count = i16::from_be_bytes([bytes[0], bytes[1]]);
    if count < 0 {
        return Err("negative count in ParameterDescription".into());
    }
    let count = count as usize;
    if bytes.len() != 2 + count * 4 {
        return Err("malformed PostgreSQL ParameterDescription length".into());
    }
    let mut oids = Vec::with_capacity(count);
    for idx in 0..count {
        let off = 2 + idx * 4;
        oids.push(u32::from_be_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        ]));
    }
    Ok(oids)
}

pub fn parse_row_description(bytes: &[u8]) -> Result<Vec<PgFieldDesc>, String> {
    if bytes.len() < 2 {
        return Err("truncated PostgreSQL RowDescription".into());
    }
    let count = i16::from_be_bytes([bytes[0], bytes[1]]);
    if count < 0 {
        return Err(format!("negative column count {count} in RowDescription"));
    }
    let mut pos = 2usize;
    let mut fields = Vec::with_capacity((count as usize).min(bytes.len() / 19));
    for _ in 0..count {
        let Some(rel_nul) = bytes[pos..].iter().position(|&b| b == 0) else {
            return Err("unterminated column name in RowDescription".into());
        };
        let name = String::from_utf8_lossy(&bytes[pos..pos + rel_nul]).into_owned();
        pos += rel_nul + 1;
        if pos + 18 > bytes.len() {
            return Err("truncated field descriptor in RowDescription".into());
        }
        let type_oid = u32::from_be_bytes([
            bytes[pos + 6],
            bytes[pos + 7],
            bytes[pos + 8],
            bytes[pos + 9],
        ]);
        let format_code = i16::from_be_bytes([bytes[pos + 16], bytes[pos + 17]]);
        pos += 18;
        fields.push(PgFieldDesc {
            name,
            type_oid,
            format_code,
        });
    }
    if pos != bytes.len() {
        return Err("trailing bytes in PostgreSQL RowDescription".into());
    }
    Ok(fields)
}

pub fn parse_data_row(bytes: &[u8]) -> Result<Vec<Option<&[u8]>>, String> {
    if bytes.len() < 2 {
        return Err("truncated PostgreSQL DataRow".into());
    }
    let count = i16::from_be_bytes([bytes[0], bytes[1]]);
    if count < 0 {
        return Err(format!("negative field count {count} in DataRow"));
    }
    let mut pos = 2usize;
    let mut out = Vec::with_capacity((count as usize).min(bytes.len() / 4));
    for _ in 0..count {
        if pos + 4 > bytes.len() {
            return Err("truncated DataRow field length".into());
        }
        let len = i32::from_be_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]);
        pos += 4;
        if len == -1 {
            out.push(None);
        } else if len < 0 {
            return Err(format!("invalid DataRow field length {len}"));
        } else {
            let ulen = len as usize;
            let end = pos
                .checked_add(ulen)
                .ok_or_else(|| "DataRow field length overflow".to_owned())?;
            if end > bytes.len() {
                return Err("truncated DataRow field payload".into());
            }
            out.push(Some(&bytes[pos..end]));
            pos = end;
        }
    }
    if pos != bytes.len() {
        return Err("trailing bytes in PostgreSQL DataRow".into());
    }
    Ok(out)
}

pub fn parse_command_complete_rows(tag: &str) -> u64 {
    tag.split_whitespace()
        .last()
        .and_then(|tok| tok.parse::<u64>().ok())
        .unwrap_or(0)
}
