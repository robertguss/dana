#![forbid(unsafe_code)]

use crate::ffi::tls::{TlsClientConfig, TlsStream};
use crate::ffi::zlib::gzip_decompress_block;
use crate::ffi::{SecretBuf, cleanse};
use crate::net::https::ssrf::validate_bearer_token;
use crate::net::https::{HttpsLimits, HttpsTargetPin};
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::{Duration, Instant};

#[derive(Debug)]
pub(super) struct HttpResponse {
    pub(super) body: Vec<u8>,
    pub(super) link_headers: Vec<String>,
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

    fn set_io_timeouts(&self, dur: Duration) -> io::Result<()> {
        self.stream.set_read_timeout(Some(dur))?;
        self.stream.set_write_timeout(Some(dur))
    }

    fn read_byte(&mut self, deadline: Instant, io_timeout: Duration) -> Result<Option<u8>, String> {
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
    ) -> Result<usize, String> {
        if self.pos < self.len {
            let avail = self.len - self.pos;
            let take = avail.min(out.len());
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            return Ok(take);
        }
        let rem = remaining_io_timeout(deadline, io_timeout)?;
        self.stream
            .set_read_timeout(Some(rem))
            .map_err(|_| "failed to set HTTPS read timeout".to_owned())?;
        self.stream
            .read(out)
            .map_err(|e| map_io_err("HTTPS read failed", &e))
    }

    fn refill(&mut self, deadline: Instant, io_timeout: Duration) -> Result<usize, String> {
        let rem = remaining_io_timeout(deadline, io_timeout)?;
        self.stream
            .set_read_timeout(Some(rem))
            .map_err(|_| "failed to set HTTPS read timeout".to_owned())?;
        let n = self
            .stream
            .read(&mut self.buf)
            .map_err(|e| map_io_err("HTTPS read failed", &e))?;
        self.pos = 0;
        self.len = n;
        Ok(n)
    }

    fn write_all_clean(
        &mut self,
        buf: &mut [u8],
        deadline: Instant,
        io_timeout: Duration,
    ) -> Result<(), String> {
        let rem = remaining_io_timeout(deadline, io_timeout)?;
        let res = self
            .stream
            .set_write_timeout(Some(rem))
            .and_then(|()| self.stream.write_all(buf))
            .and_then(|()| self.stream.flush());
        cleanse(buf);
        res.map_err(|e| map_io_err("HTTPS write failed", &e))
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
    requests_sent: usize,
    connections_opened: usize,
}

impl<'a> Http1Client<'a> {
    pub(super) fn new(
        host: &'a str,
        pin: HttpsTargetPin,
        limits: &'a HttpsLimits,
        bearer_secret: Option<&'a SecretBuf>,
    ) -> Result<Self, String> {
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
            requests_sent: 0,
            connections_opened: 0,
        })
    }

    pub(super) fn connections_opened(&self) -> usize {
        self.connections_opened
    }

    pub(super) fn get(&mut self, request_target: &str) -> Result<HttpResponse, String> {
        if request_target.is_empty()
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
            let mut req_bytes = self.build_get_request(request_target)?;
            let write_res = match self.conn.as_mut() {
                Some(c) => c.write_all_clean(&mut req_bytes, self.deadline, self.limits.io_timeout),
                None => {
                    cleanse(&mut req_bytes);
                    Err("HTTPS connection missing".into())
                }
            };
            if let Err(err) = write_res {
                self.conn = None;
                if reused {
                    reused = false;
                    continue;
                }
                return Err(err);
            }
            self.requests_sent = self.requests_sent.saturating_add(1);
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
            .map_err(|e| map_io_err("HTTPS TCP connect failed", &e))?;
        let _ = tcp.set_nodelay(true);
        let io_rem = remaining_io_timeout(self.deadline, self.limits.io_timeout)?;
        tcp.set_read_timeout(Some(io_rem))
            .map_err(|_| "failed to configure HTTPS socket timeout".to_owned())?;
        tcp.set_write_timeout(Some(io_rem))
            .map_err(|_| "failed to configure HTTPS socket timeout".to_owned())?;
        let tls_cfg = TlsClientConfig {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: self.pin.ca_cert_path.clone(),
        };
        let tls = TlsStream::connect(tcp, self.host, &tls_cfg)
            .map_err(|e| map_io_err("HTTPS TLS handshake failed", &e))?;
        let buffered = BufferedTls::new(tls);
        buffered
            .set_io_timeouts(io_rem)
            .map_err(|_| "failed to configure HTTPS TLS timeouts".to_owned())?;
        Ok(buffered)
    }

    fn build_get_request(&self, target: &str) -> Result<Vec<u8>, String> {
        let mut req = Vec::with_capacity(256);
        req.extend_from_slice(b"GET ");
        req.extend_from_slice(target.as_bytes());
        req.extend_from_slice(b" HTTP/1.1\r\nHost: ");
        req.extend_from_slice(self.host.as_bytes());
        req.extend_from_slice(
            b"\r\nUser-Agent: dana/2.0\r\nAccept: application/json\r\nAccept-Encoding: gzip\r\nConnection: keep-alive\r\n",
        );
        if let Some(sec) = self.bearer_secret {
            let token = validate_bearer_token(sec.as_bytes())?;
            req.extend_from_slice(b"Authorization: Bearer ");
            req.extend_from_slice(token.as_bytes());
            req.extend_from_slice(b"\r\n");
        }
        req.extend_from_slice(b"\r\n");
        Ok(req)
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
                Err(msg) => {
                    if out.is_empty() && reused {
                        return Err(ReadAttemptErr::RetryFreshConnection);
                    }
                    return Err(ReadAttemptErr::Fatal(msg));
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
                c.read_byte(deadline, io_timeout)?
                    .ok_or_else(|| "unexpected EOF in HTTPS chunked response".to_owned())?
            };
            self.charge_wire_bytes(1)?;
            line.push(b);
            if line.ends_with(b"\r\n") {
                line.truncate(line.len() - 2);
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
                c.read_chunk(&mut tmp[..want], deadline, io_timeout)?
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
        if self.total_wire_bytes.saturating_add(len) > self.limits.max_total_bytes {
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
                c.read_chunk(&mut tmp, deadline, io_timeout)?
            };
            if n == 0 {
                break;
            }
            self.charge_wire_bytes(n)?;
            if body.len().saturating_add(n) > self.limits.max_page_bytes {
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
            let size_str = std::str::from_utf8(&size_line)
                .map_err(|_| "invalid UTF-8 in HTTPS chunk size".to_owned())?;
            let hex_part = match size_str.split_once(';') {
                Some((h, ext)) => {
                    if ext.bytes().any(|b| (b < 0x20 && b != b'\t') || b == 0x7F) {
                        return Err("invalid control byte in HTTPS chunk extension".into());
                    }
                    h
                }
                None => size_str,
            };
            let hex_trimmed = hex_part.trim_matches(|c| c == ' ' || c == '\t');
            if hex_trimmed.is_empty()
                || hex_trimmed.len() > 16
                || !hex_trimmed.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("malformed HTTPS chunk size".into());
            }
            let chunk_size = usize::from_str_radix(hex_trimmed, 16)
                .map_err(|_| "HTTPS chunk size overflow".to_owned())?;
            if chunk_size == 0 {
                let mut trailer_bytes = 0usize;
                loop {
                    let line = self.read_crlf_line(self.limits.max_header_bytes)?;
                    if line.is_empty() {
                        break;
                    }
                    trailer_bytes = trailer_bytes.saturating_add(line.len() + 2);
                    if trailer_bytes > self.limits.max_header_bytes {
                        return Err("HTTPS chunked trailers exceeded header limit".into());
                    }
                }
                return Ok(body);
            }
            if body.len().saturating_add(chunk_size) > self.limits.max_page_bytes {
                return Err("HTTPS chunked body exceeded per-page byte limit".into());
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

enum BodyFraming {
    Chunked,
    ContentLength(usize),
    CloseDelimited,
}

enum ContentEncoding {
    Identity,
    Gzip,
}

struct ParsedHeaders {
    framing: BodyFraming,
    encoding: ContentEncoding,
    keep_alive: bool,
    link_headers: Vec<String>,
}

fn parse_response_headers(raw: &[u8]) -> Result<ParsedHeaders, String> {
    let trimmed = raw
        .strip_suffix(b"\r\n\r\n")
        .ok_or_else(|| "incomplete HTTPS header block".to_owned())?;
    let text =
        std::str::from_utf8(trimmed).map_err(|_| "non-UTF-8 HTTPS response headers".to_owned())?;
    let mut lines = text.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| "missing HTTPS status line".to_owned())?;
    if status_line.contains('\r') || status_line.contains('\n') {
        return Err("malformed line ending in HTTPS status line".into());
    }
    let (http_ver, status_code) = parse_status_line(status_line)?;
    if (300..=399).contains(&status_code) {
        return Err(format!(
            "HTTPS redirects are forbidden (status {status_code})"
        ));
    }
    if status_code != 200 {
        return Err(format!(
            "HTTPS server returned non-200 status ({status_code})"
        ));
    }

    let mut content_length: Option<usize> = None;
    let mut is_chunked = false;
    let mut encoding = ContentEncoding::Identity;
    let mut saw_content_encoding = false;
    let mut connection_close = http_ver == HttpVer::Http10;
    let mut link_headers = Vec::new();

    for line in lines {
        if line.is_empty() || line.contains('\r') || line.contains('\n') {
            return Err("malformed HTTPS header line".into());
        }
        if line.starts_with(' ') || line.starts_with('\t') {
            return Err("obsolete header folding is forbidden in HTTPS response".into());
        }
        if line.bytes().any(|b| (b < 0x20 && b != b'\t') || b == 0x7F) {
            return Err("control character in HTTPS response header".into());
        }
        let Some((name_raw, val_raw)) = line.split_once(':') else {
            return Err("malformed HTTPS header without colon".into());
        };
        if name_raw.is_empty() || !name_raw.bytes().all(is_http_token_byte) {
            return Err("invalid HTTPS response header name".into());
        }
        let name = name_raw.to_ascii_lowercase();
        let val = val_raw.trim_matches(|c| c == ' ' || c == '\t');
        match name.as_str() {
            "content-length" => {
                if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid Content-Length header".into());
                }
                let parsed = val
                    .parse::<usize>()
                    .map_err(|_| "Content-Length overflow".to_owned())?;
                if let Some(prev) = content_length
                    && prev != parsed
                {
                    return Err("conflicting Content-Length headers".into());
                }
                content_length = Some(parsed);
            }
            "transfer-encoding" => {
                if is_chunked || !val.eq_ignore_ascii_case("chunked") {
                    return Err("unsupported Transfer-Encoding in HTTPS response".into());
                }
                is_chunked = true;
            }
            "content-encoding" => {
                if saw_content_encoding {
                    return Err("multiple Content-Encoding headers are unsupported".into());
                }
                saw_content_encoding = true;
                if val.eq_ignore_ascii_case("gzip") {
                    encoding = ContentEncoding::Gzip;
                } else if val.eq_ignore_ascii_case("identity") || val.is_empty() {
                    encoding = ContentEncoding::Identity;
                } else {
                    return Err("unsupported Content-Encoding in HTTPS response".into());
                }
            }
            "connection" => {
                for tok in val.split(',') {
                    let t = tok.trim();
                    if t.eq_ignore_ascii_case("close") {
                        connection_close = true;
                    }
                }
            }
            "link" => {
                link_headers.push(val.to_owned());
            }
            _ => {}
        }
    }

    if is_chunked && content_length.is_some() {
        return Err("conflicting Transfer-Encoding and Content-Length headers".into());
    }

    let (framing, keep_alive) = if is_chunked {
        (BodyFraming::Chunked, !connection_close)
    } else if let Some(len) = content_length {
        (BodyFraming::ContentLength(len), !connection_close)
    } else {
        (BodyFraming::CloseDelimited, false)
    };

    Ok(ParsedHeaders {
        framing,
        encoding,
        keep_alive,
        link_headers,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HttpVer {
    Http10,
    Http11,
}

fn parse_status_line(line: &str) -> Result<(HttpVer, u16), String> {
    let mut parts = line.splitn(3, ' ');
    let ver_str = parts
        .next()
        .ok_or_else(|| "missing HTTP version".to_owned())?;
    let code_str = parts
        .next()
        .ok_or_else(|| "missing HTTP status code".to_owned())?;
    let ver = match ver_str {
        "HTTP/1.1" => HttpVer::Http11,
        "HTTP/1.0" => HttpVer::Http10,
        _ => return Err("unsupported HTTP response version".into()),
    };
    if code_str.len() != 3 || !code_str.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid HTTP status code".into());
    }
    let code = code_str
        .parse::<u16>()
        .map_err(|_| "invalid HTTP status code".to_owned())?;
    Ok((ver, code))
}

fn is_http_token_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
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

fn map_io_err(context: &str, err: &io::Error) -> String {
    if matches!(
        err.kind(),
        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
    ) {
        return "HTTPS timeout or wall-clock budget exceeded".into();
    }
    format!("{context}: {}", err.kind())
}
