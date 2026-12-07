#![forbid(unsafe_code)]

pub(super) enum BodyFraming {
    Chunked,
    ContentLength(usize),
    CloseDelimited,
}

pub(super) enum ContentEncoding {
    Identity,
    Gzip,
}

pub(super) struct ParsedHeaders {
    pub(super) framing: BodyFraming,
    pub(super) encoding: ContentEncoding,
    pub(super) keep_alive: bool,
    pub(super) link_headers: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HttpVer {
    Http10,
    Http11,
}

pub(super) fn parse_response_headers(raw: &[u8]) -> Result<ParsedHeaders, String> {
    let trimmed = raw
        .strip_suffix(b"\r\n\r\n")
        .ok_or_else(|| "incomplete HTTPS header block".to_owned())?;
    let text =
        std::str::from_utf8(trimmed).map_err(|_| "non-UTF-8 HTTPS response headers".to_owned())?;
    let mut lines = text.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| "missing HTTPS status line".to_owned())?;
    if status_line.contains('\r')
        || status_line.contains('\n')
        || has_header_control_byte(status_line.as_bytes())
    {
        return Err("malformed HTTPS status line".into());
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
        let (name, val) = parse_header_line(line)?;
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
                if http_ver == HttpVer::Http10 {
                    return Err("Transfer-Encoding is forbidden in HTTP/1.0 response".into());
                }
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

pub(super) fn parse_chunk_size_line(line: &[u8]) -> Result<usize, String> {
    let size_str =
        std::str::from_utf8(line).map_err(|_| "invalid UTF-8 in HTTPS chunk size".to_owned())?;
    let hex_part = match size_str.split_once(';') {
        Some((h, ext)) => {
            if has_header_control_byte(ext.as_bytes()) {
                return Err("invalid control byte in HTTPS chunk extension".into());
            }
            h.trim_end_matches([' ', '\t'])
        }
        None => size_str,
    };
    if hex_part.is_empty()
        || hex_part.len() > 16
        || !hex_part.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("malformed HTTPS chunk size".into());
    }
    usize::from_str_radix(hex_part, 16).map_err(|_| "HTTPS chunk size overflow".to_owned())
}

pub(super) fn validate_trailer_line(line: &[u8]) -> Result<(), String> {
    let text = std::str::from_utf8(line)
        .map_err(|_| "non-UTF-8 HTTPS chunked trailer header".to_owned())?;
    let (name, _) = parse_header_line(text)?;
    if matches!(
        name.as_str(),
        "transfer-encoding"
            | "content-length"
            | "content-encoding"
            | "host"
            | "authorization"
            | "link"
    ) {
        return Err("forbidden header in HTTPS chunked trailer".into());
    }
    Ok(())
}

fn parse_header_line(line: &str) -> Result<(String, &str), String> {
    if line.is_empty() || line.contains('\r') || line.contains('\n') {
        return Err("malformed HTTPS header line".into());
    }
    if line.starts_with(' ') || line.starts_with('\t') {
        return Err("obsolete header folding is forbidden in HTTPS response".into());
    }
    if has_header_control_byte(line.as_bytes()) {
        return Err("control character in HTTPS response header".into());
    }
    let Some((name_raw, val_raw)) = line.split_once(':') else {
        return Err("malformed HTTPS header without colon".into());
    };
    if name_raw.is_empty() || !name_raw.bytes().all(is_http_token_byte) {
        return Err("invalid HTTPS response header name".into());
    }
    let name = name_raw.to_ascii_lowercase();
    let val = val_raw.trim_matches([' ', '\t']);
    Ok((name, val))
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

fn has_header_control_byte(bytes: &[u8]) -> bool {
    bytes.iter().any(|&b| (b < 0x20 && b != b'\t') || b == 0x7F)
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
