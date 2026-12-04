#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::env;
use std::fmt::Write as _;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::net::TcpStream;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::ffi::tls::{TlsClientConfig, TlsStream};
use crate::formats::crypto::{hmac_sha256, sha256, to_hex_lower};
use crate::formats::time::civil_from_days;
use crate::net::https::{
    HttpResponseKind, build_http_request_head, parse_http_response, write_http_request,
};
use crate::net::local_http::connect_loopback_tcp;
use crate::net::{
    HttpsClientConfig, HttpsError, HttpsResponse, ParsedHttpsUrl, parse_loopback_authority,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Addressing {
    Path,
    VirtualHosted,
}

#[derive(Clone)]
pub struct Credentials {
    pub access_key: String,
    pub secret_key: String,
    pub session_token: Option<String>,
}

impl std::fmt::Debug for Credentials {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Credentials([REDACTED])")
    }
}

#[derive(Clone, Debug)]
pub struct Client {
    pub endpoint: String,
    pub region: String,
    pub addressing: Addressing,
    pub credentials: Credentials,
}

#[derive(Clone, Copy, Debug)]
pub struct Scope<'a> {
    bucket: &'a str,
    prefix: &'a str,
}

impl<'a> Scope<'a> {
    pub fn parse(target: &'a str) -> Result<Self, HttpsError> {
        let (bucket, prefix) = target
            .split_once('/')
            .ok_or_else(|| HttpsError::new("S3 scope requires bucket/prefix/"))?;
        if !(3..=63).contains(&bucket.len())
            || !bucket.split('.').all(|label| {
                label
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_alphanumeric)
                    && label
                        .as_bytes()
                        .last()
                        .is_some_and(u8::is_ascii_alphanumeric)
                    && label
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
            })
            || !(prefix.is_empty() || prefix.ends_with('/'))
            || !valid_key(prefix)
        {
            return Err(HttpsError::new(
                "S3 scope requires a DNS bucket name and a clean slash-terminated prefix",
            ));
        }
        Ok(Self { bucket, prefix })
    }

    pub fn key(self, path: &str) -> Result<String, HttpsError> {
        let key = if let Some(raw) = path.strip_prefix("s3://") {
            let (bucket, key) = raw
                .split_once('/')
                .ok_or_else(|| HttpsError::new("S3 URI requires bucket and key"))?;
            if bucket != self.bucket || !key.starts_with(self.prefix) {
                return Err(HttpsError::new("S3 path is outside the capability prefix"));
            }
            key.to_owned()
        } else {
            if !valid_key(path) {
                return Err(HttpsError::new("invalid S3 key"));
            }
            format!("{}{path}", self.prefix)
        };
        if !valid_key(&key) {
            return Err(HttpsError::new("invalid S3 key"));
        }
        Ok(key)
    }

    pub fn uri(self, key: &str) -> String {
        format!("s3://{}/{key}", self.bucket)
    }
}

fn valid_key(key: &str) -> bool {
    !key.starts_with('/')
        && !key.chars().any(|c| c.is_control() || c == '\\')
        && !key.split('/').any(|part| matches!(part, "." | ".."))
        && !key.contains("://")
}

impl Client {
    pub fn from_env() -> Result<Self, HttpsError> {
        let region = env::var("AWS_REGION")
            .or_else(|_| env::var("AWS_DEFAULT_REGION"))
            .unwrap_or_else(|_| "us-east-1".to_owned());
        if region.is_empty()
            || !region
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return Err(HttpsError::new("invalid S3 region"));
        }
        let endpoint = env::var("DANA_S3_ENDPOINT")
            .unwrap_or_else(|_| format!("https://s3.{region}.amazonaws.com"));
        let addressing = match env::var("DANA_S3_ADDRESSING").as_deref() {
            Ok("path") => Addressing::Path,
            Ok("virtual") | Err(env::VarError::NotPresent) => Addressing::VirtualHosted,
            _ => {
                return Err(HttpsError::new(
                    "DANA_S3_ADDRESSING must be path or virtual",
                ));
            }
        };
        let credential =
            |name: &str| env::var(name).map_err(|_| HttpsError::new(format!("S3 requires {name}")));
        Ok(Self {
            endpoint,
            region,
            addressing,
            credentials: Credentials {
                access_key: credential("AWS_ACCESS_KEY_ID")?,
                secret_key: credential("AWS_SECRET_ACCESS_KEY")?,
                session_token: env::var("AWS_SESSION_TOKEN").ok(),
            },
        })
    }

    pub fn list(&self, scope: Scope<'_>, path: &str) -> Result<Vec<String>, HttpsError> {
        let prefix = scope.key(path)?;
        let mut next = None::<String>;
        let mut tokens = HashSet::new();
        let mut keys = Vec::new();
        loop {
            let mut query = vec![
                ("encoding-type", "url"),
                ("list-type", "2"),
                ("prefix", prefix.as_str()),
            ];
            if let Some(token) = next.as_deref() {
                query.push(("continuation-token", token));
            }
            let response = self.request(scope, "", &query, Request::List)?;
            let xml = std::str::from_utf8(&response.body)
                .map_err(|_| HttpsError::new("invalid S3 ListObjectsV2 XML"))?;
            let page = XmlPage::parse(xml)?;
            for key in page.keys {
                if !key.starts_with(&prefix) || !valid_key(&key) {
                    return Err(HttpsError::new(
                        "S3 list returned a key outside the requested prefix or key syntax",
                    ));
                }
                keys.push(scope.uri(&key));
            }
            if !page.truncated {
                return Ok(keys);
            }
            let token = page
                .next
                .filter(|token| !token.is_empty())
                .ok_or_else(|| HttpsError::new("S3 listing omitted its continuation token"))?;
            if !tokens.insert(token.clone()) {
                return Err(HttpsError::new(
                    "S3 listing repeated its continuation token",
                ));
            }
            next = Some(token);
        }
    }

    pub fn open<'a>(&'a self, scope: Scope<'a>, path: &str) -> Result<RangeReader<'a>, HttpsError> {
        let key = scope.key(path)?;
        if key.is_empty() {
            return Err(HttpsError::new("S3 read requires an object key"));
        }
        let response = self.request(scope, &key, &[], Request::Head)?;
        let size = header(&response, "content-length")
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| HttpsError::new("S3 HEAD requires a valid Content-Length"))?;
        let etag = header(&response, "etag")
            .filter(|s| s.starts_with('"') && s.ends_with('"') && s.len() > 2)
            .ok_or_else(|| HttpsError::new("S3 HEAD requires a strong ETag"))?
            .to_owned();
        Ok(RangeReader {
            client: self,
            scope,
            key,
            size,
            etag,
            pos: 0,
        })
    }

    fn request(
        &self,
        scope: Scope<'_>,
        key: &str,
        query: &[(&str, &str)],
        request: Request<'_>,
    ) -> Result<HttpsResponse, HttpsError> {
        let (scheme, endpoint) = self
            .endpoint
            .split_once("://")
            .ok_or_else(|| HttpsError::new("invalid S3 endpoint"))?;
        let endpoint = endpoint.strip_suffix('/').unwrap_or(endpoint);
        if endpoint.is_empty() || endpoint.contains(['/', '?', '#', '@', '\\']) {
            return Err(HttpsError::new(
                "S3 endpoint must be an HTTP or HTTPS origin",
            ));
        }
        let uri = match self.addressing {
            Addressing::Path => format!("/{}/{key}", scope.bucket),
            Addressing::VirtualHosted => format!("/{key}"),
        };
        let authority = match self.addressing {
            Addressing::Path => endpoint.to_owned(),
            Addressing::VirtualHosted => format!("{}.{endpoint}", scope.bucket),
        };
        let http_cfg = HttpsClientConfig {
            max_response_bytes: match request {
                Request::Range { len, .. } => len,
                Request::Head | Request::List => 32 * 1024 * 1024,
            },
            ..HttpsClientConfig::default()
        };
        let timeout = Duration::from_secs(http_cfg.timeout_secs);
        let (mut tcp, tls_host, host) = match scheme {
            "https" => {
                let parsed = ParsedHttpsUrl::parse(&format!("https://{authority}"))?;
                let host = parsed.host_header();
                let tcp = TcpStream::connect((parsed.host.as_str(), parsed.port))
                    .map_err(|e| HttpsError::new(format!("S3 TCP connection failed: {e}")))?;
                (tcp, Some(parsed.host), host)
            }
            "http" => {
                let parsed = parse_loopback_authority(endpoint)?;
                let tcp = connect_loopback_tcp(&parsed, Instant::now() + timeout)?;
                let base = parsed.host_header();
                let host = match self.addressing {
                    Addressing::Path => base,
                    Addressing::VirtualHosted => format!("{}.{base}", scope.bucket),
                };
                (tcp, None, host)
            }
            _ => {
                return Err(HttpsError::new(
                    "S3 requires HTTPS or a loopback HTTP endpoint",
                ));
            }
        };
        tcp.set_read_timeout(Some(timeout))
            .map_err(|e| HttpsError::new(e.to_string()))?;
        tcp.set_write_timeout(Some(timeout))
            .map_err(|e| HttpsError::new(e.to_string()))?;

        let mut target = encode(&uri, false);
        let mut params: Vec<_> = query
            .iter()
            .map(|(k, v)| (encode(k, true), encode(v, true)))
            .collect();
        params.sort();
        if !params.is_empty() {
            target.push('?');
        }
        for (i, (key, value)) in params.iter().enumerate() {
            if i != 0 {
                target.push('&');
            }
            let _ = write!(target, "{key}={value}");
        }
        let (method, kind, headers) = match request {
            Request::Head => ("HEAD", HttpResponseKind::Head, Vec::new()),
            Request::List => ("GET", HttpResponseKind::Success, Vec::new()),
            Request::Range {
                start, end, etag, ..
            } => (
                "GET",
                HttpResponseKind::Range,
                vec![
                    ("if-match".to_owned(), etag.to_owned()),
                    ("range".to_owned(), format!("bytes={start}-{end}")),
                ],
            ),
        };
        let headers = sign(
            method,
            &target,
            &host,
            &self.region,
            &self.credentials,
            &amz_date(),
            headers,
        )?;
        let head = build_http_request_head(method, &target, &host, &headers, None, "S3Allow")?
            .replace("Accept-Encoding: gzip\r\n", "Accept-Encoding: identity\r\n");
        let exchange = |stream: &mut dyn Connection| {
            write_http_request(stream, &head, None, "S3Allow")?;
            stream.flush().map_err(|e| HttpsError::new(e.to_string()))?;
            parse_http_response(stream, &http_cfg, kind)
        };
        if let Some(host) = tls_host {
            let config = TlsClientConfig {
                verify_peer: true,
                verify_hostname: true,
                ca_cert_path: None,
            };
            let mut tls = TlsStream::connect(tcp, &host, &config)
                .map_err(|e| HttpsError::new(e.to_string()))?;
            exchange(&mut tls)
        } else {
            exchange(&mut tcp)
        }
    }
}

trait Connection: Read + Write {}
impl<T: Read + Write> Connection for T {}

#[derive(Clone, Copy)]
enum Request<'a> {
    List,
    Head,
    Range {
        start: u64,
        end: u64,
        len: usize,
        etag: &'a str,
    },
}

#[derive(Debug)]
pub struct RangeReader<'a> {
    client: &'a Client,
    scope: Scope<'a>,
    key: String,
    size: u64,
    etag: String,
    pos: u64,
}

impl Read for RangeReader<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let count = self.size.saturating_sub(self.pos).min(buf.len() as u64) as usize;
        if count == 0 {
            return Ok(0);
        }
        let start = self.pos;
        let end = start + count as u64 - 1;
        let got = self
            .client
            .request(
                self.scope,
                &self.key,
                &[],
                Request::Range {
                    start,
                    end,
                    len: count,
                    etag: &self.etag,
                },
            )
            .map_err(io::Error::other)?;
        if header(&got, "content-range")
            != Some(format!("bytes {start}-{end}/{}", self.size).as_str())
            || header(&got, "etag") != Some(self.etag.as_str())
            || got.body.len() != count
        {
            return Err(io::Error::other(
                "S3 range response differs from the requested bytes or object version",
            ));
        }
        buf[..count].copy_from_slice(&got.body);
        self.pos += count as u64;
        Ok(count)
    }
}

impl Seek for RangeReader<'_> {
    fn seek(&mut self, how: SeekFrom) -> io::Result<u64> {
        self.pos = match how {
            SeekFrom::Start(start) => Some(start),
            SeekFrom::End(delta) => self.size.checked_add_signed(delta),
            SeekFrom::Current(delta) => self.pos.checked_add_signed(delta),
        }
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid S3 seek"))?;
        Ok(self.pos)
    }
}

fn header<'a>(response: &'a HttpsResponse, name: &str) -> Option<&'a str> {
    let mut matches = response.headers.iter().filter(|(key, _)| key == name);
    let value = matches.next()?.1.as_str();
    matches.next().is_none().then_some(value)
}

fn sign(
    method: &str,
    target: &str,
    host: &str,
    region: &str,
    credentials: &Credentials,
    date: &str,
    mut headers: Vec<(String, String)>,
) -> Result<Vec<(String, String)>, HttpsError> {
    let date_stamp = date
        .get(..8)
        .ok_or_else(|| HttpsError::new("invalid S3 signing date"))?;
    if credentials.access_key.is_empty()
        || !credentials
            .access_key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric())
        || credentials.secret_key.is_empty()
        || credentials
            .session_token
            .as_ref()
            .is_some_and(|s| s.is_empty() || !s.bytes().all(|b| b.is_ascii_graphic()))
    {
        return Err(HttpsError::new("invalid S3 signing credentials"));
    }
    let payload = to_hex_lower(&sha256(b""));
    headers.extend([
        ("host".to_owned(), host.to_owned()),
        ("x-amz-content-sha256".to_owned(), payload.clone()),
        ("x-amz-date".to_owned(), date.to_owned()),
    ]);
    if let Some(token) = &credentials.session_token {
        headers.push(("x-amz-security-token".to_owned(), token.clone()));
    }
    headers.sort_by(|a, b| a.0.cmp(&b.0));
    let mut canonical = String::new();
    for (key, value) in &headers {
        let normalized = value.split_ascii_whitespace().collect::<Vec<_>>().join(" ");
        let _ = writeln!(canonical, "{key}:{normalized}");
    }
    let signed = headers
        .iter()
        .map(|(key, _)| key.as_str())
        .collect::<Vec<_>>()
        .join(";");
    let (uri, query) = target.split_once('?').unwrap_or((target, ""));
    let canonical_request = format!("{method}\n{uri}\n{query}\n{canonical}\n{signed}\n{payload}");
    let scope = format!("{date_stamp}/{region}/s3/aws4_request");
    let digest = to_hex_lower(&sha256(canonical_request.as_bytes()));
    let to_sign = format!("AWS4-HMAC-SHA256\n{date}\n{scope}\n{digest}");
    let date_key = hmac_sha256(
        format!("AWS4{}", credentials.secret_key).as_bytes(),
        date_stamp.as_bytes(),
    );
    let region_key = hmac_sha256(&date_key, region.as_bytes());
    let service_key = hmac_sha256(&region_key, b"s3");
    let signing_key = hmac_sha256(&service_key, b"aws4_request");
    let signature = to_hex_lower(&hmac_sha256(&signing_key, to_sign.as_bytes()));
    let access = &credentials.access_key;
    headers.retain(|(key, _)| key != "host");
    headers.push(("authorization".to_owned(), format!(
        "AWS4-HMAC-SHA256 Credential={access}/{scope}, SignedHeaders={signed}, Signature={signature}"
    )));
    Ok(headers)
}

fn encode(raw: &str, encode_slash: bool) -> String {
    let mut out = String::new();
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'_' | b'.' | b'~')
            || (!encode_slash && b == b'/')
        {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn amz_date() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let (year, month, day) = civil_from_days((secs / 86_400) as i64);
    let (hour, minute, second) = (secs / 3600 % 24, secs / 60 % 60, secs % 60);
    format!("{year:04}{month:02}{day:02}T{hour:02}{minute:02}{second:02}Z")
}

#[derive(Default)]
struct XmlPage {
    keys: Vec<String>,
    truncated: bool,
    next: Option<String>,
}

impl XmlPage {
    fn parse(xml: &str) -> Result<Self, HttpsError> {
        fn parse_page(mut xml: &str) -> Option<XmlPage> {
            let mut stack = Vec::new();
            let mut page = XmlPage::default();
            let mut truncated = None;
            let mut url_encoded = false;
            let mut finished = false;
            while let Some((text, rest)) = xml.split_once('<') {
                let (element, after) = rest.split_once('>')?;
                xml = after;
                if element.starts_with("?xml ")
                    && stack.is_empty()
                    && !finished
                    && text.trim().is_empty()
                {
                    continue;
                }
                if let Some(close) = element.strip_prefix('/') {
                    match stack.as_slice() {
                        ["ListBucketResult", "Contents", "Key"] => page.keys.push(unescape(text)?),
                        ["ListBucketResult", "IsTruncated"] if truncated.is_none() => {
                            truncated = Some(match text.trim() {
                                "true" => true,
                                "false" => false,
                                _ => return None,
                            })
                        }
                        ["ListBucketResult", "NextContinuationToken"] if page.next.is_none() => {
                            page.next = Some(unescape(text)?)
                        }
                        ["ListBucketResult", "EncodingType"] => url_encoded = text.trim() == "url",
                        _ => {}
                    }
                    if stack.pop()? != close {
                        return None;
                    }
                    finished = stack.is_empty();
                } else {
                    let (name, _) = element
                        .split_once(char::is_whitespace)
                        .unwrap_or((element, ""));
                    let name = name.trim_end_matches('/');
                    if name.is_empty()
                        || !name.bytes().all(|b| b.is_ascii_alphanumeric())
                        || finished
                        || (stack.is_empty()
                            && (name != "ListBucketResult" || !text.trim().is_empty()))
                    {
                        return None;
                    }
                    if !element.ends_with('/') {
                        stack.push(name);
                    }
                }
            }
            if !finished || !xml.trim().is_empty() {
                return None;
            }
            page.truncated = truncated?;
            if url_encoded {
                page.keys = page
                    .keys
                    .iter()
                    .map(|s| decode_url(s))
                    .collect::<Option<_>>()?;
            }
            Some(page)
        }

        parse_page(xml).ok_or_else(|| HttpsError::new("invalid S3 ListObjectsV2 XML"))
    }
}

fn unescape(mut input: &str) -> Option<String> {
    let mut out = String::new();
    while let Some((raw, rest)) = input.split_once('&') {
        let (entity, after) = rest.split_once(';')?;
        out.push_str(raw);
        out.push(match entity {
            "amp" => '&',
            "lt" => '<',
            "gt" => '>',
            "apos" => '\'',
            "quot" => '"',
            hex if hex.starts_with("#x") => {
                char::from_u32(u32::from_str_radix(&hex[2..], 16).ok()?)?
            }
            dec if dec.starts_with('#') => char::from_u32(dec[1..].parse().ok()?)?,
            _ => return None,
        });
        input = after;
    }
    out.push_str(input);
    Some(out)
}

fn decode_url(raw: &str) -> Option<String> {
    let mut bytes = raw.bytes();
    let mut out = Vec::with_capacity(raw.len());
    while let Some(b) = bytes.next() {
        out.push(if b == b'%' {
            let hi = char::from(bytes.next()?).to_digit(16)?;
            let lo = char::from(bytes.next()?).to_digit(16)?;
            (hi * 16 + lo) as u8
        } else {
            b
        });
    }
    String::from_utf8(out).ok()
}
