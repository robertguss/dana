//! Zero-crate S3 / Cloudflare R2 / MinIO SigV4 client (`src/net/s3.rs`).
//!
//! Uses Dana's FIPS 180-4 SHA-256 and RFC 2104 HMAC-SHA256 ([`crate::formats::crypto`]) for
//! AWS Signature Version 4 request signing, supporting `ListObjectsV2`, `HeadObject`,
//! `GetObject`, HTTP `Range` requests (including footer-only Parquet reads), and `PutObject`
//! over both HTTPS ([`crate::ffi::tls::TlsStream`]) and loopback HTTP for local testing/MinIO.

use std::fmt::Write as _;
use std::io::{BufReader, Read, Write};
use std::net::TcpStream;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::ffi::tls::{TlsClientConfig, TlsStream};
use crate::formats::crypto::{hmac_sha256, sha256, to_hex_lower};
use crate::formats::time::civil_from_days;
use crate::net::https::{HttpsClientConfig, parse_http_response_from_reader};

const DEFAULT_S3_TIMEOUT_SECS: u64 = 30;
const MAX_S3_BODY_BYTES: usize = 128 * 1024 * 1024;

#[derive(Clone)]
pub struct S3Config {
    pub endpoint_url: String,
    pub region: String,
    pub bucket: String,
    pub prefix: String,
    pub access_key_id: String,
    pub secret_access_key: String,
    pub session_token: Option<String>,
}

impl std::fmt::Debug for S3Config {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("S3Config")
            .field("endpoint_url", &self.endpoint_url)
            .field("region", &self.region)
            .field("bucket", &self.bucket)
            .field("prefix", &self.prefix)
            .field("access_key_id", &self.access_key_id)
            .field("secret_access_key", &"[REDACTED]")
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigV4Headers {
    pub amz_date: String,
    pub payload_sha256: String,
    pub authorization: String,
}

/// Sign an S3 HTTP request using AWS Signature Version 4 (`AWS4-HMAC-SHA256`).
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "SigV4 signing takes explicit canonical HTTP request components"
)]
pub fn sign_sigv4_request(
    method: &str,
    canonical_uri: &str,
    query_params: &[(&str, &str)],
    host: &str,
    region: &str,
    access_key: &str,
    secret_key: &str,
    amz_date: &str,
    payload: &[u8],
) -> SigV4Headers {
    let date_stamp = &amz_date[..amz_date.len().min(8)];
    let payload_sha256 = to_hex_lower(&sha256(payload));

    let mut sorted_q: Vec<(String, String)> = query_params
        .iter()
        .map(|(k, v)| (aws_uri_encode(k, true), aws_uri_encode(v, true)))
        .collect();
    sorted_q.sort();
    let canonical_query = sorted_q
        .iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join("&");

    let encoded_uri = aws_uri_encode(canonical_uri, false);
    let canonical_headers =
        format!("host:{host}\nx-amz-content-sha256:{payload_sha256}\nx-amz-date:{amz_date}\n");
    let signed_headers = "host;x-amz-content-sha256;x-amz-date";
    let canonical_request = format!(
        "{method}\n{encoded_uri}\n{canonical_query}\n{canonical_headers}\n{signed_headers}\n{payload_sha256}"
    );
    let canonical_hash = to_hex_lower(&sha256(canonical_request.as_bytes()));

    let scope = format!("{date_stamp}/{region}/s3/aws4_request");
    let string_to_sign = format!("AWS4-HMAC-SHA256\n{amz_date}\n{scope}\n{canonical_hash}");

    let k_date = hmac_sha256(
        format!("AWS4{secret_key}").as_bytes(),
        date_stamp.as_bytes(),
    );
    let k_region = hmac_sha256(&k_date, region.as_bytes());
    let k_service = hmac_sha256(&k_region, b"s3");
    let k_signing = hmac_sha256(&k_service, b"aws4_request");
    let sig_hex = to_hex_lower(&hmac_sha256(&k_signing, string_to_sign.as_bytes()));

    let authorization = format!(
        "AWS4-HMAC-SHA256 Credential={access_key}/{scope}, SignedHeaders={signed_headers}, Signature={sig_hex}"
    );
    SigV4Headers {
        amz_date: amz_date.to_string(),
        payload_sha256,
        authorization,
    }
}

/// Format the current UTC timestamp as `YYYYMMDDTHHMMSSZ` for `x-amz-date`.
#[must_use]
pub fn utc_amz_date_now() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;
    let sec = rem % 60;
    let (year, month, day) = civil_from_days(days);
    format!("{year:04}{month:02}{day:02}T{hour:02}{min:02}{sec:02}Z")
}

/// List object keys in `cfg.bucket` matching `prefix` using S3 `ListObjectsV2`.
///
/// # Errors
/// Returns an error string on network, TLS, or HTTP error status.
pub fn s3_list_objects(cfg: &S3Config, extra_prefix: &str) -> Result<Vec<String>, String> {
    let full_prefix = join_prefix(&cfg.prefix, extra_prefix);
    let uri = format!("/{}", cfg.bucket);
    let q = [("list-type", "2"), ("prefix", full_prefix.as_str())];
    let resp = send_s3_request(cfg, "GET", &uri, &q, None, &[])?;
    if resp.status >= 400 {
        return Err(format!("S3 ListObjectsV2 failed with HTTP {}", resp.status));
    }
    let body = String::from_utf8_lossy(&resp.body);
    Ok(extract_xml_tag_values(&body, "Key"))
}

/// Query an S3 object's byte length via `HEAD`.
///
/// # Errors
/// Returns an error string on network or HTTP failure.
pub fn s3_head_object(cfg: &S3Config, key: &str) -> Result<u64, String> {
    let full_key = join_prefix(&cfg.prefix, key);
    let uri = format!("/{}/{}", cfg.bucket, full_key);
    let resp = send_s3_request(cfg, "HEAD", &uri, &[], None, &[])?;
    if resp.status >= 400 {
        return Err(format!(
            "S3 HEAD `{full_key}` failed with HTTP {}",
            resp.status
        ));
    }
    resp.headers
        .iter()
        .find(|(k, _)| k.eq_ignore_ascii_case("content-length"))
        .and_then(|(_, v)| v.trim().parse::<u64>().ok())
        .ok_or_else(|| format!("S3 HEAD `{full_key}` missing Content-Length header"))
}

/// Download a full S3 object via `GET`.
///
/// # Errors
/// Returns an error string on network or HTTP failure.
pub fn s3_get_object(cfg: &S3Config, key: &str) -> Result<Vec<u8>, String> {
    let full_key = join_prefix(&cfg.prefix, key);
    let uri = format!("/{}/{}", cfg.bucket, full_key);
    let resp = send_s3_request(cfg, "GET", &uri, &[], None, &[])?;
    if resp.status >= 400 {
        return Err(format!(
            "S3 GET `{full_key}` failed with HTTP {}",
            resp.status
        ));
    }
    Ok(resp.body)
}

/// Download an inclusive byte range `[start, end]` of an S3 object using `Range: bytes=start-end`.
///
/// # Errors
/// Returns an error string on network or HTTP failure.
pub fn s3_get_object_range(
    cfg: &S3Config,
    key: &str,
    start: u64,
    end: u64,
) -> Result<Vec<u8>, String> {
    let full_key = join_prefix(&cfg.prefix, key);
    let uri = format!("/{}/{}", cfg.bucket, full_key);
    let range_hdr = format!("bytes={start}-{end}");
    let resp = send_s3_request(cfg, "GET", &uri, &[], Some(&range_hdr), &[])?;
    if resp.status >= 400 {
        return Err(format!(
            "S3 range GET `{full_key}` ({range_hdr}) failed with HTTP {}",
            resp.status
        ));
    }
    Ok(resp.body)
}

/// Read the tail bytes of a remote Parquet object via `HEAD` + single `Range` GET so metadata
/// and footer schemas can be inspected without downloading full row groups.
///
/// # Errors
/// Returns an error string on network, HTTP, or malformed Parquet magic.
pub fn s3_read_parquet_tail_range(
    cfg: &S3Config,
    key: &str,
    max_tail_bytes: u64,
) -> Result<Vec<u8>, String> {
    let total = s3_head_object(cfg, key)?;
    if total < 12 {
        return Err(format!(
            "remote object `{key}` too small for Parquet ({total} bytes)"
        ));
    }
    let start = total.saturating_sub(max_tail_bytes.max(12));
    s3_get_object_range(cfg, key, start, total - 1)
}

/// Upload bytes to an S3 object via SigV4-signed `PUT`.
///
/// # Errors
/// Returns an error string on network or HTTP failure.
pub fn s3_put_object(
    cfg: &S3Config,
    key: &str,
    body: &[u8],
    content_type: &str,
) -> Result<(), String> {
    let full_key = join_prefix(&cfg.prefix, key);
    let uri = format!("/{}/{}", cfg.bucket, full_key);
    let resp = send_s3_request_with_ct(cfg, "PUT", &uri, &[], None, Some(content_type), body)?;
    if resp.status >= 400 {
        return Err(format!(
            "S3 PUT `{full_key}` failed with HTTP {}",
            resp.status
        ));
    }
    Ok(())
}

struct S3RawResponse {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

fn send_s3_request(
    cfg: &S3Config,
    method: &str,
    uri: &str,
    query: &[(&str, &str)],
    range_hdr: Option<&str>,
    body: &[u8],
) -> Result<S3RawResponse, String> {
    send_s3_request_with_ct(cfg, method, uri, query, range_hdr, None, body)
}

fn send_s3_request_with_ct(
    cfg: &S3Config,
    method: &str,
    uri: &str,
    query: &[(&str, &str)],
    range_hdr: Option<&str>,
    content_type: Option<&str>,
    body: &[u8],
) -> Result<S3RawResponse, String> {
    let (is_tls, host, port, host_header) = parse_s3_endpoint(&cfg.endpoint_url)?;
    let amz_date = utc_amz_date_now();
    let sig = sign_sigv4_request(
        method,
        uri,
        query,
        &host_header,
        &cfg.region,
        &cfg.access_key_id,
        &cfg.secret_access_key,
        &amz_date,
        body,
    );

    let mut req_target = aws_uri_encode(uri, false);
    if !query.is_empty() {
        let mut sorted_q: Vec<(String, String)> = query
            .iter()
            .map(|(k, v)| (aws_uri_encode(k, true), aws_uri_encode(v, true)))
            .collect();
        sorted_q.sort();
        req_target.push('?');
        req_target.push_str(
            &sorted_q
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join("&"),
        );
    }

    let mut req = String::new();
    let _ = write!(req, "{method} {req_target} HTTP/1.1\r\n");
    let _ = write!(req, "Host: {host_header}\r\n");
    let _ = write!(req, "x-amz-date: {}\r\n", sig.amz_date);
    let _ = write!(req, "x-amz-content-sha256: {}\r\n", sig.payload_sha256);
    let _ = write!(req, "Authorization: {}\r\n", sig.authorization);
    if let Some(ref tok) = cfg.session_token {
        let _ = write!(req, "x-amz-security-token: {tok}\r\n");
    }
    if let Some(rng) = range_hdr {
        let _ = write!(req, "Range: {rng}\r\n");
    }
    if let Some(ct) = content_type {
        let _ = write!(req, "Content-Type: {ct}\r\n");
    }
    if !body.is_empty() || method == "PUT" {
        let _ = write!(req, "Content-Length: {}\r\n", body.len());
    }
    req.push_str("Connection: close\r\n\r\n");

    let tcp = TcpStream::connect((host.as_str(), port))
        .map_err(|e| format!("S3 TCP connect to {host}:{port} failed: {e}"))?;
    let _ = tcp.set_read_timeout(Some(Duration::from_secs(DEFAULT_S3_TIMEOUT_SECS)));
    let _ = tcp.set_write_timeout(Some(Duration::from_secs(DEFAULT_S3_TIMEOUT_SECS)));

    if is_tls {
        let mut tls = TlsStream::connect(tcp, &host, &TlsClientConfig::default())
            .map_err(|e| format!("S3 TLS handshake to {host} failed: {e}"))?;
        tls.write_all(req.as_bytes()).map_err(|e| e.to_string())?;
        if !body.is_empty() {
            tls.write_all(body).map_err(|e| e.to_string())?;
        }
        tls.flush().map_err(|e| e.to_string())?;
        read_s3_response(tls, method == "HEAD")
    } else {
        let mut s = tcp;
        s.write_all(req.as_bytes()).map_err(|e| e.to_string())?;
        if !body.is_empty() {
            s.write_all(body).map_err(|e| e.to_string())?;
        }
        s.flush().map_err(|e| e.to_string())?;
        read_s3_response(s, method == "HEAD")
    }
}

fn read_s3_response<R: Read>(stream: R, is_head: bool) -> Result<S3RawResponse, String> {
    let mut reader = BufReader::new(stream);
    if is_head {
        let mut status_line = String::new();
        use std::io::BufRead as _;
        reader
            .read_line(&mut status_line)
            .map_err(|e| e.to_string())?;
        let status = status_line
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse::<u16>().ok())
            .ok_or_else(|| format!("malformed S3 status line: `{status_line}`"))?;
        let mut headers = Vec::new();
        loop {
            let mut line = String::new();
            let n = reader.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 || line.trim().is_empty() {
                break;
            }
            if let Some((k, v)) = line.split_once(':') {
                headers.push((k.trim().to_string(), v.trim().to_string()));
            }
        }
        return Ok(S3RawResponse {
            status,
            headers,
            body: Vec::new(),
        });
    }
    let hcfg = HttpsClientConfig {
        max_response_bytes: MAX_S3_BODY_BYTES,
        ..HttpsClientConfig::default()
    };
    let resp = parse_http_response_from_reader(&mut reader, &hcfg).map_err(|e| e.to_string())?;
    Ok(S3RawResponse {
        status: resp.status,
        headers: resp.headers,
        body: resp.body,
    })
}

fn parse_s3_endpoint(raw: &str) -> Result<(bool, String, u16, String), String> {
    let trimmed = raw.trim().trim_end_matches('/');
    let (is_tls, rest, default_port) = if let Some(r) = trimmed.strip_prefix("https://") {
        (true, r, 443u16)
    } else if let Some(r) = trimmed.strip_prefix("http://") {
        (false, r, 80u16)
    } else {
        return Err(format!(
            "invalid S3 endpoint URL `{raw}` (expected https:// or http://)"
        ));
    };
    let authority = rest.split('/').next().unwrap_or(rest);
    if let Some((h, p_str)) = authority.rsplit_once(':') {
        let port = p_str
            .parse::<u16>()
            .map_err(|_| format!("invalid S3 endpoint port in `{raw}`"))?;
        Ok((is_tls, h.to_string(), port, authority.to_string()))
    } else {
        Ok((
            is_tls,
            authority.to_string(),
            default_port,
            authority.to_string(),
        ))
    }
}

fn join_prefix(prefix: &str, key: &str) -> String {
    let p = prefix.trim_matches('/');
    let k = key.trim_start_matches('/');
    if p.is_empty() {
        k.to_string()
    } else if k.is_empty() {
        p.to_string()
    } else {
        format!("{p}/{k}")
    }
}

fn aws_uri_encode(input: &str, encode_slash: bool) -> String {
    let mut out = String::with_capacity(input.len());
    for &b in input.as_bytes() {
        let safe = b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'_' | b'.' | b'~')
            || (!encode_slash && b == b'/');
        if safe {
            out.push(b as char);
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn extract_xml_tag_values(xml: &str, tag: &str) -> Vec<String> {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let mut out = Vec::new();
    let mut rest = xml;
    while let Some(start) = rest.find(&open) {
        let after = &rest[start + open.len()..];
        let Some(end) = after.find(&close) else {
            break;
        };
        out.push(after[..end].to_string());
        rest = &after[end + close.len()..];
    }
    out
}
