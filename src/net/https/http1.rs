#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::ffi::tls::{TlsClientConfig, TlsStream};
use crate::ffi::zlib::gzip_decompress_block;
use crate::host::is_valid_https_host;
use crate::net::https::ssrf::validate_bearer_token;
use crate::net::https::wire::{
    BodyFraming, ContentEncoding, parse_chunk_size_line, parse_response_headers,
    validate_trailer_line,
};
use crate::net::https::{HttpsLimits, HttpsTargetPin};
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::{Duration, Instant};

const MAX_REQUEST_TARGET_BYTES: usize = 8192;

#[derive(Debug)]
pub(super) struct HttpResponse {
    pub(super) body: Vec<u8>,
    pub(super) link_headers: Vec<String>,
}

enum IoFailure {
    Retryable(String),
    Fatal(String),
}

impl IoFailure {
    fn into_message(self) -> String {
        match self {
            Self::Retryable(m) | Self::Fatal(m) => m,
        }
    }

    fn is_retryable(&self) -> bool {
        matches!(self, Self::Retryable(_))
    }
}

struct BufferedTls {
    stream: TlsStream,
    buf: Vec<u8>,
    pos: usize,
    len: usize,
}

impl BufferedTls {
    fn new(stream: TlsStream) -> Self {
        Self {
            stream,
            buf: vec![0u8; 16 * 1024],
            pos: 0,
            len: 0,
        }
    }

    fn has_buffered_bytes(&self) -> bool {
        self.pos < self.len
    }

    fn read_byte(
        &mut self,
        deadline: Instant,
        io_timeout: Duration,
    ) -> Result<Option<u8>, IoFailure> {
        if self.pos < self.len {
            let b = self.buf[self.pos];
            self.pos += 1;
            return Ok(Some(b));
        }
        let n = self.refill(deadline, io_timeout)?;
        if n == 0 {
            return Ok(None);
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        Ok(Some(b))
    }

    fn read_chunk(
        &mut self,
        out: &mut [u8],
        deadline: Instant,
        io_timeout: Duration,
    ) -> Result<usize, IoFailure> {
        if self.pos < self.len {
            let avail = self.len - self.pos;
            let take = avail.min(out.len());
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            return Ok(take);
        }
        let rem = remaining_io_timeout(deadline, io_timeout).map_err(IoFailure::Fatal)?;
        self.stream
            .set_read_timeout(Some(rem))
            .map_err(|_| IoFailure::Fatal("failed to set HTTPS read timeout".to_owned()))?;
        self.stream
            .read(out)
            .map_err(|e| classify_io_err("HTTPS read failed", &e))
    }

    fn refill(&mut self, deadline: Instant, io_timeout: Duration) -> Result<usize, IoFailure> {
        let rem = remaining_io_timeout(deadline, io_timeout).map_err(IoFailure::Fatal)?;
        self.stream
            .set_read_timeout(Some(rem))
            .map_err(|_| IoFailure::Fatal("failed to set HTTPS read timeout".to_owned()))?;
        let n = self
            .stream
            .read(&mut self.buf)
            .map_err(|e| classify_io_err("HTTPS read failed", &e))?;
        self.pos = 0;
        self.len = n;
        Ok(n)
    }

    fn write_all(
        &mut self,
        buf: &[u8],
        deadline: Instant,
        io_timeout: Duration,
    ) -> Result<(), IoFailure> {
        let rem = remaining_io_timeout(deadline, io_timeout).map_err(IoFailure::Fatal)?;
        self.stream
            .set_write_timeout(Some(rem))
            .and_then(|()| self.stream.write_all(buf))
            .and_then(|()| self.stream.flush())
            .map_err(|e| classify_io_err("HTTPS write failed", &e))
    }
}

pub(super) struct Http1Client<'a> {
    host: &'a str,
    pin: HttpsTargetPin,
    limits: &'a HttpsLimits,
    bearer_secret: Option<&'a SecretBuf>,
    deadline: Instant,
    conn: Option<BufferedTls>,
    total_wire_bytes: usize,
    total_decoded_bytes: usize,
    connections_opened: usize,
}

impl<'a> Http1Client<'a> {
    pub(super) fn new(
        host: &'a str,
        pin: HttpsTargetPin,
        limits: &'a HttpsLimits,
        bearer_secret: Option<&'a SecretBuf>,
    ) -> Result<Self, String> {
        if !is_valid_https_host(host) {
            return Err("invalid or forbidden HTTPS host".into());
        }
        if let Some(sec) = bearer_secret {
            let _ = validate_bearer_token(sec.as_bytes())?;
        }
        let deadline = Instant::now()
            .checked_add(limits.wall_timeout)
            .ok_or_else(|| "invalid HTTPS wall-clock timeout".to_owned())?;
        Ok(Self {
            host,
            pin,
            limits,
            bearer_secret,
            deadline,
            conn: None,
            total_wire_bytes: 0,
            total_decoded_bytes: 0,
            connections_opened: 0,
        })
    }

    pub(super) fn connections_opened(&self) -> usize {
        self.connections_opened
    }

    pub(super) fn get(&mut self, request_target: &str) -> Result<HttpResponse, String> {
        if request_target.is_empty()
            || request_target.len() > MAX_REQUEST_TARGET_BYTES
            || !request_target.starts_with('/')
            || request_target
                .bytes()
                .any(|b| !(0x21..=0x7E).contains(&b) || b == b'#')
        {
            return Err("invalid HTTPS request target".into());
        }
        let mut reused = self.conn.is_some();
        loop {
            if self.conn.is_none() {
                let c = self.connect_pinned()?;
                self.conn = Some(c);
                reused = false;
            }
            let req_bytes = self.build_get_request(request_target)?;
            let write_res = match self.conn.as_mut() {
                Some(c) => c.write_all(req_bytes.as_bytes(), self.deadline, self.limits.io_timeout),
                None => Err(IoFailure::Fatal("HTTPS connection missing".into())),
            };
            drop(req_bytes);
            if let Err(err) = write_res {
                self.conn = None;
                if reused && err.is_retryable() {
                    reused = false;
                    continue;
                }
                return Err(err.into_message());
            }
            match self.read_response(reused) {
                Ok(resp) => return Ok(resp),
                Err(ReadAttemptErr::RetryFreshConnection) if reused => {
                    self.conn = None;
                    reused = false;
                }
                Err(ReadAttemptErr::RetryFreshConnection) => {
                    self.conn = None;
                    return Err("HTTPS server closed connection before response".into());
                }
                Err(ReadAttemptErr::Fatal(msg)) => {
                    self.conn = None;
                    return Err(msg);
                }
            }
        }
    }

    fn connect_pinned(&mut self) -> Result<BufferedTls, String> {
        let mut last_err: Option<String> = None;
        for &addr in &self.pin.addrs {
            match self.connect_single_addr(addr) {
                Ok(stream) => {
                    self.connections_opened = self.connections_opened.saturating_add(1);
                    return Ok(stream);
                }
                Err(e) => last_err = Some(e),
            }
        }
        Err(last_err.unwrap_or_else(|| "failed to connect to HTTPS host".to_owned()))
    }

    fn connect_single_addr(&self, addr: SocketAddr) -> Result<BufferedTls, String> {
        let rem = remaining_io_timeout(self.deadline, self.limits.connect_timeout)?;
        let tcp = TcpStream::connect_timeout(&addr, rem)
            .map_err(|e| classify_io_err("HTTPS TCP connect failed", &e).into_message())?;
        let _ = tcp.set_nodelay(true);
        let hs_cap = self.limits.connect_timeout.min(self.limits.io_timeout);
        let hs_rem = remaining_io_timeout(self.deadline, hs_cap)?;
        tcp.set_read_timeout(Some(hs_rem))
            .map_err(|_| "failed to configure HTTPS socket timeout".to_owned())?;
        tcp.set_write_timeout(Some(hs_rem))
            .map_err(|_| "failed to configure HTTPS socket timeout".to_owned())?;
        let tls_cfg = TlsClientConfig {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: self.pin.ca_cert_path.clone(),
        };
        let tls = TlsStream::connect(tcp, self.host, &tls_cfg)
            .map_err(|e| classify_io_err("HTTPS TLS handshake failed", &e).into_message())?;
        Ok(BufferedTls::new(tls))
    }

    fn build_get_request(&self, target: &str) -> Result<SecretBuf, String> {
        const FIXED_HEADERS: &[u8] = b"\r\nUser-Agent: dana/2.0\r\nAccept: application/json\r\nAccept-Encoding: gzip\r\nConnection: keep-alive\r\n";
        let token = match self.bearer_secret {
            Some(sec) => Some(validate_bearer_token(sec.as_bytes())?),
            None => None,
        };
        let auth_len = token.map_or(0, |t| "Authorization: Bearer ".len() + t.len() + 2);
        let exact_cap = "GET ".len()
            + target.len()
            + " HTTP/1.1\r\nHost: ".len()
            + self.host.len()
            + FIXED_HEADERS.len()
            + auth_len
            + 2;
        let mut req = Vec::with_capacity(exact_cap);
        req.extend_from_slice(b"GET ");
        req.extend_from_slice(target.as_bytes());
        req.extend_from_slice(b" HTTP/1.1\r\nHost: ");
        req.extend_from_slice(self.host.as_bytes());
        req.extend_from_slice(FIXED_HEADERS);
        if let Some(tok) = token {
            req.extend_from_slice(b"Authorization: Bearer ");
            req.extend_from_slice(tok.as_bytes());
            req.extend_from_slice(b"\r\n");
        }
        req.extend_from_slice(b"\r\n");
        Ok(SecretBuf::new(req))
    }

    fn charge_wire_bytes(&mut self, n: usize) -> Result<(), String> {
        let next = self
            .total_wire_bytes
            .checked_add(n)
            .ok_or_else(|| "HTTPS total byte budget exceeded".to_owned())?;
        if next > self.limits.max_total_bytes {
            return Err("HTTPS total byte budget exceeded".into());
        }
        self.total_wire_bytes = next;
        Ok(())
    }

    fn read_response(&mut self, reused: bool) -> Result<HttpResponse, ReadAttemptErr> {
        let header_bytes = self.read_header_block(reused)?;
        let meta = parse_response_headers(&header_bytes).map_err(ReadAttemptErr::Fatal)?;
        let raw_body = match meta.framing {
            BodyFraming::Chunked => self.read_chunked_body().map_err(ReadAttemptErr::Fatal)?,
            BodyFraming::ContentLength(len) => {
                self.read_fixed_body(len).map_err(ReadAttemptErr::Fatal)?
            }
            BodyFraming::CloseDelimited => self.read_eof_body().map_err(ReadAttemptErr::Fatal)?,
        };
        if self
            .conn
            .as_ref()
            .is_some_and(BufferedTls::has_buffered_bytes)
        {
            return Err(ReadAttemptErr::Fatal(
                "unexpected trailing bytes after HTTPS response body".into(),
            ));
        }
        if !meta.keep_alive {
            self.conn = None;
        }
        let body = match meta.encoding {
            ContentEncoding::Identity => {
                let next_dec = self
                    .total_decoded_bytes
                    .checked_add(raw_body.len())
                    .ok_or_else(|| {
                        ReadAttemptErr::Fatal("HTTPS total byte budget exceeded".into())
                    })?;
                if next_dec > self.limits.max_total_bytes {
                    return Err(ReadAttemptErr::Fatal(
                        "HTTPS total byte budget exceeded".into(),
                    ));
                }
                self.total_decoded_bytes = next_dec;
                raw_body
            }
            ContentEncoding::Gzip => {
                let rem_total = self
                    .limits
                    .max_total_bytes
                    .saturating_sub(self.total_decoded_bytes);
                let cap = self.limits.max_page_bytes.min(rem_total);
                let decoded = gzip_decompress_block(&raw_body, cap).map_err(|_| {
                    ReadAttemptErr::Fatal(
                        "HTTPS gzip decompression failed or exceeded byte budget".into(),
                    )
                })?;
                self.total_decoded_bytes = self.total_decoded_bytes.saturating_add(decoded.len());
                decoded
            }
        };
        Ok(HttpResponse {
            body,
            link_headers: meta.link_headers,
        })
    }

    fn read_header_block(&mut self, reused: bool) -> Result<Vec<u8>, ReadAttemptErr> {
        let mut out = Vec::with_capacity(512);
        let max_hdr = self.limits.max_header_bytes;
        let deadline = self.deadline;
        let io_timeout = self.limits.io_timeout;
        loop {
            let next_byte = {
                let Some(c) = self.conn.as_mut() else {
                    return Err(ReadAttemptErr::Fatal("HTTPS connection missing".into()));
                };
                c.read_byte(deadline, io_timeout)
            };
            let byte = match next_byte {
                Ok(Some(b)) => b,
                Ok(None) => {
                    if out.is_empty() && reused {
                        return Err(ReadAttemptErr::RetryFreshConnection);
                    }
                    return Err(ReadAttemptErr::Fatal(
                        "HTTPS server closed connection while reading headers".into(),
                    ));
                }
                Err(err) => {
                    if out.is_empty() && reused && err.is_retryable() {
                        return Err(ReadAttemptErr::RetryFreshConnection);
                    }
                    return Err(ReadAttemptErr::Fatal(err.into_message()));
                }
            };
            if out.len() >= max_hdr {
                return Err(ReadAttemptErr::Fatal(
                    "HTTPS response headers exceeded maximum size".into(),
                ));
            }
            self.charge_wire_bytes(1).map_err(ReadAttemptErr::Fatal)?;
            out.push(byte);
            if out.ends_with(b"\r\n\r\n") {
                return Ok(out);
            }
        }
    }

    fn read_crlf_line(&mut self, max_len: usize) -> Result<Vec<u8>, String> {
        let mut line = Vec::with_capacity(64);
        let deadline = self.deadline;
        let io_timeout = self.limits.io_timeout;
        loop {
            let b = {
                let Some(c) = self.conn.as_mut() else {
                    return Err("HTTPS connection missing".into());
                };
                c.read_byte(deadline, io_timeout)
                    .map_err(IoFailure::into_message)?
                    .ok_or_else(|| "unexpected EOF in HTTPS chunked response".to_owned())?
            };
            self.charge_wire_bytes(1)?;
            line.push(b);
            if line.ends_with(b"\r\n") {
                line.truncate(line.len() - 2);
                if line.contains(&b'\r') {
                    return Err("malformed bare CR in HTTPS chunked response".into());
                }
                return Ok(line);
            }
            if b == b'\n' {
                return Err("malformed bare LF in HTTPS chunked response".into());
            }
            if line.len() > max_len {
                return Err("HTTPS chunked line exceeded limit".into());
            }
        }
    }

    fn read_exact_body(&mut self, out: &mut Vec<u8>, len: usize) -> Result<(), String> {
        let mut rem = len;
        let mut tmp = [0u8; 16 * 1024];
        let deadline = self.deadline;
        let io_timeout = self.limits.io_timeout;
        while rem > 0 {
            let want = rem.min(tmp.len());
            let n = {
                let Some(c) = self.conn.as_mut() else {
                    return Err("HTTPS connection missing".into());
                };
                c.read_chunk(&mut tmp[..want], deadline, io_timeout)
                    .map_err(IoFailure::into_message)?
            };
            if n == 0 {
                return Err("unexpected EOF in HTTPS response body".into());
            }
            self.charge_wire_bytes(n)?;
            out.extend_from_slice(&tmp[..n]);
            rem -= n;
        }
        Ok(())
    }

    fn read_fixed_body(&mut self, len: usize) -> Result<Vec<u8>, String> {
        if len > self.limits.max_page_bytes {
            return Err("HTTPS response body exceeded per-page byte limit".into());
        }
        let next_wire = self
            .total_wire_bytes
            .checked_add(len)
            .ok_or_else(|| "HTTPS total byte budget exceeded".to_owned())?;
        if next_wire > self.limits.max_total_bytes {
            return Err("HTTPS total byte budget exceeded".into());
        }
        let mut body = Vec::with_capacity(len.min(64 * 1024));
        self.read_exact_body(&mut body, len)?;
        Ok(body)
    }

    fn read_eof_body(&mut self) -> Result<Vec<u8>, String> {
        let mut body = Vec::new();
        let mut tmp = [0u8; 16 * 1024];
        let deadline = self.deadline;
        let io_timeout = self.limits.io_timeout;
        loop {
            let n = {
                let Some(c) = self.conn.as_mut() else {
                    return Err("HTTPS connection missing".into());
                };
                c.read_chunk(&mut tmp, deadline, io_timeout)
                    .map_err(IoFailure::into_message)?
            };
            if n == 0 {
                break;
            }
            self.charge_wire_bytes(n)?;
            let next_len = body
                .len()
                .checked_add(n)
                .ok_or_else(|| "HTTPS response body exceeded per-page byte limit".to_owned())?;
            if next_len > self.limits.max_page_bytes {
                return Err("HTTPS response body exceeded per-page byte limit".into());
            }
            body.extend_from_slice(&tmp[..n]);
        }
        Ok(body)
    }

    fn read_chunked_body(&mut self) -> Result<Vec<u8>, String> {
        let mut body = Vec::new();
        loop {
            let size_line = self.read_crlf_line(1024)?;
            let chunk_size = parse_chunk_size_line(&size_line)?;
            if chunk_size == 0 {
                let mut trailer_bytes = 0usize;
                loop {
                    let line = self.read_crlf_line(self.limits.max_header_bytes)?;
                    if line.is_empty() {
                        break;
                    }
                    validate_trailer_line(&line)?;
                    trailer_bytes = trailer_bytes
                        .checked_add(line.len() + 2)
                        .ok_or_else(|| "HTTPS chunked trailers exceeded header limit".to_owned())?;
                    if trailer_bytes > self.limits.max_header_bytes {
                        return Err("HTTPS chunked trailers exceeded header limit".into());
                    }
                }
                return Ok(body);
            }
            let next_body_len = body
                .len()
                .checked_add(chunk_size)
                .ok_or_else(|| "HTTPS chunked body exceeded per-page byte limit".to_owned())?;
            if next_body_len > self.limits.max_page_bytes {
                return Err("HTTPS chunked body exceeded per-page byte limit".into());
            }
            let next_wire = self
                .total_wire_bytes
                .checked_add(chunk_size)
                .and_then(|n| n.checked_add(2))
                .ok_or_else(|| "HTTPS total byte budget exceeded".to_owned())?;
            if next_wire > self.limits.max_total_bytes {
                return Err("HTTPS total byte budget exceeded".into());
            }
            self.read_exact_body(&mut body, chunk_size)?;
            let mut crlf = Vec::with_capacity(2);
            self.read_exact_body(&mut crlf, 2)?;
            if crlf != b"\r\n" {
                return Err("missing CRLF after HTTPS chunk payload".into());
            }
        }
    }
}

enum ReadAttemptErr {
    RetryFreshConnection,
    Fatal(String),
}

fn remaining_io_timeout(deadline: Instant, cap: Duration) -> Result<Duration, String> {
    let now = Instant::now();
    if now >= deadline {
        return Err("HTTPS wall-clock budget exceeded".into());
    }
    let rem = deadline.saturating_duration_since(now);
    let bounded = rem.min(cap);
    if bounded.is_zero() {
        return Err("HTTPS wall-clock budget exceeded".into());
    }
    Ok(bounded)
}

fn classify_io_err(context: &str, err: &io::Error) -> IoFailure {
    if matches!(
        err.kind(),
        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
    ) {
        return IoFailure::Fatal("HTTPS timeout or wall-clock budget exceeded".into());
    }
    let msg = format!("{context}: {}", err.kind());
    if matches!(
        err.kind(),
        io::ErrorKind::ConnectionReset
            | io::ErrorKind::BrokenPipe
            | io::ErrorKind::ConnectionAborted
            | io::ErrorKind::UnexpectedEof
    ) {
        IoFailure::Retryable(msg)
    } else {
        IoFailure::Fatal(msg)
    }
}
