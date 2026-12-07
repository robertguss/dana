#![forbid(unsafe_code)]

use crate::ir::{LinkTarget, PageMeta};
use std::fmt::Write as _;

pub fn parse_link_header(header: &str) -> PageMeta {
    parse_link_headers(&[header])
}

pub fn parse_link_headers(headers: &[&str]) -> PageMeta {
    if headers.is_empty() {
        return PageMeta::Link(None);
    }
    let mut next_urls: Vec<&str> = Vec::new();
    for &header in headers {
        if header
            .bytes()
            .any(|b| (b < 0x20 && b != b'\t') || b == 0x7F)
        {
            return PageMeta::MalformedMeta;
        }
        let Some(items) = split_unquoted_unangled(header, b',') else {
            return PageMeta::MalformedMeta;
        };
        if items.is_empty() || items.iter().all(|s| s.trim().is_empty()) {
            return PageMeta::MalformedMeta;
        }
        for raw_item in items {
            let item = raw_item.trim_matches(|c| c == ' ' || c == '\t');
            let Some(rest) = item.strip_prefix('<') else {
                return PageMeta::MalformedMeta;
            };
            let Some((url, after)) = rest.split_once('>') else {
                return PageMeta::MalformedMeta;
            };
            if url.is_empty()
                || url.contains('<')
                || !url.bytes().all(|b| (0x21..=0x7E).contains(&b))
            {
                return PageMeta::MalformedMeta;
            }
            let Some(params) = split_unquoted_unangled(after, b';') else {
                return PageMeta::MalformedMeta;
            };
            if params.len() < 2 || !params[0].trim_matches(|c| c == ' ' || c == '\t').is_empty() {
                return PageMeta::MalformedMeta;
            }
            let mut is_next = false;
            let mut saw_rel = false;
            for raw_param in &params[1..] {
                let p = raw_param.trim_matches(|c| c == ' ' || c == '\t');
                let Some((k_raw, v_raw)) = p.split_once('=') else {
                    return PageMeta::MalformedMeta;
                };
                let key = k_raw
                    .trim_matches(|c| c == ' ' || c == '\t')
                    .to_ascii_lowercase();
                if key.is_empty()
                    || !key.bytes().all(|b| {
                        b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'*')
                    })
                {
                    return PageMeta::MalformedMeta;
                }
                let val_trimmed = v_raw.trim_matches(|c| c == ' ' || c == '\t');
                let val = if let Some(inner) = val_trimmed.strip_prefix("\"") {
                    let Some(unq) = unquote_header_param(inner) else {
                        return PageMeta::MalformedMeta;
                    };
                    unq
                } else {
                    if val_trimmed.is_empty()
                        || val_trimmed.contains("\"")
                        || val_trimmed.chars().any(char::is_whitespace)
                    {
                        return PageMeta::MalformedMeta;
                    }
                    val_trimmed.to_owned()
                };
                if key == "rel" && !saw_rel {
                    saw_rel = true;
                    if val
                        .split_ascii_whitespace()
                        .any(|r| r.eq_ignore_ascii_case("next"))
                    {
                        is_next = true;
                    }
                }
            }
            if is_next {
                next_urls.push(url);
            }
        }
    }

    match next_urls.as_slice() {
        [] => PageMeta::Link(None),
        [url] => parse_link_url(url),
        _ => PageMeta::MalformedMeta,
    }
}

pub fn percent_encode_query_component(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

pub fn build_request_target(path: &str, query: &[(String, String)]) -> String {
    if query.is_empty() {
        return path.to_owned();
    }
    let mut out = String::with_capacity(path.len() + 32);
    out.push_str(path);
    out.push('?');
    for (i, (k, v)) in query.iter().enumerate() {
        if i > 0 {
            out.push('&');
        }
        out.push_str(&percent_encode_query_component(k));
        out.push('=');
        out.push_str(&percent_encode_query_component(v));
    }
    out
}

fn split_unquoted_unangled(s: &str, sep: u8) -> Option<Vec<&str>> {
    let sep_ch = sep as char;
    let mut out = Vec::new();
    let mut start = 0;
    let mut in_angle = false;
    let mut in_quote = false;
    let mut chars = s.char_indices();
    while let Some((i, ch)) = chars.next() {
        if in_quote {
            if ch == '\\' {
                chars.next()?;
                continue;
            }
            if ch == '"' {
                in_quote = false;
            }
        } else if in_angle {
            if ch == '>' {
                in_angle = false;
            } else if ch == '<' {
                return None;
            }
        } else if ch == '<' {
            in_angle = true;
        } else if ch == '"' {
            in_quote = true;
        } else if ch == sep_ch {
            out.push(&s[start..i]);
            start = i + 1;
        }
    }
    if in_angle || in_quote {
        return None;
    }
    out.push(&s[start..]);
    Some(out)
}

fn unquote_header_param(inner: &str) -> Option<String> {
    let b = inner.as_bytes();
    let mut out = String::new();
    let mut chars = inner.char_indices();
    while let Some((idx, ch)) = chars.next() {
        if ch == '\x22' {
            return (idx + 1 == b.len()).then_some(out);
        }
        if ch == '\\' {
            let (_, esc) = chars.next()?;
            out.push(esc);
        } else {
            out.push(ch);
        }
    }
    None
}

fn parse_link_url(url: &str) -> PageMeta {
    if url.contains('#') || has_bad_percent(url) {
        return PageMeta::MalformedMeta;
    }
    let Some((scheme_raw, after_scheme)) = url.split_once("://") else {
        return PageMeta::MalformedMeta;
    };
    let scheme = scheme_raw.to_ascii_lowercase();
    if scheme.is_empty() {
        return PageMeta::MalformedMeta;
    }
    let (auth_and_path, query_opt) = match after_scheme.split_once('?') {
        Some((_, "")) => return PageMeta::MalformedMeta,
        Some((ap, q)) => (ap, Some(q)),
        None => (after_scheme, None),
    };
    let (authority, path) = match auth_and_path.find('/') {
        Some(idx) => (&auth_and_path[..idx], &auth_and_path[idx..]),
        None => (auth_and_path, ""),
    };
    if authority.is_empty() || authority.contains('@') {
        return PageMeta::MalformedMeta;
    }
    let (host_raw, port) = match authority.rsplit_once(':') {
        Some((h, p_str)) => {
            if p_str.is_empty()
                || !p_str.bytes().all(|b| b.is_ascii_digit())
                || (p_str.len() > 1 && p_str.starts_with('0'))
            {
                return PageMeta::MalformedMeta;
            }
            let Ok(p) = p_str.parse::<u16>() else {
                return PageMeta::MalformedMeta;
            };
            if p == 0 {
                return PageMeta::MalformedMeta;
            }
            (h, u64::from(p))
        }
        None => (
            authority,
            match scheme.as_str() {
                "https" => 443,
                "http" => 80,
                _ => 0,
            },
        ),
    };
    let host = host_raw.to_ascii_lowercase();
    if host.is_empty() {
        return PageMeta::MalformedMeta;
    }
    let query = match query_opt {
        None => Vec::new(),
        Some(q) => {
            let Ok(pairs) = parse_query_strict(q) else {
                return PageMeta::MalformedMeta;
            };
            pairs
        }
    };
    PageMeta::Link(Some(LinkTarget(scheme, host, port, path.to_owned(), query)))
}

fn has_bad_percent(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' {
            if i + 2 >= b.len() || !b[i + 1].is_ascii_hexdigit() || !b[i + 2].is_ascii_hexdigit() {
                return true;
            }
            i += 3;
        } else {
            i += 1;
        }
    }
    false
}

fn parse_query_strict(q: &str) -> Result<Vec<(String, String)>, ()> {
    let mut out = Vec::new();
    for seg in q.split('&') {
        if seg.is_empty() {
            return Err(());
        }
        let (k_raw, v_raw) = seg.split_once('=').ok_or(())?;
        if k_raw.is_empty() {
            return Err(());
        }
        out.push((percent_decode(k_raw)?, percent_decode(v_raw)?));
    }
    Ok(out)
}

fn percent_decode(s: &str) -> Result<String, ()> {
    let b = s.as_bytes();
    let mut bytes = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'%' => {
                if i + 2 >= b.len() {
                    return Err(());
                }
                let hex = std::str::from_utf8(&b[i + 1..i + 3]).map_err(|_| ())?;
                let byte = u8::from_str_radix(hex, 16).map_err(|_| ())?;
                bytes.push(byte);
                i += 3;
            }
            c => {
                bytes.push(c);
                i += 1;
            }
        }
    }
    String::from_utf8(bytes).map_err(|_| ())
}
