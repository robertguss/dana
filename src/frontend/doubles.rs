#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    ast::Program as AstProgram,
    json::{self, Json},
};
use crate::{
    ir::{
        Adapter, Bag, Context, Environment, Fake, Input, LinkTarget, MacEntry, Op, Page, PageMeta,
        Pages, Permutation, Program, Record, RequestEvent, Source, Value, check::https_keys,
        fixtures, quote, sha256::hmac_sha256,
    },
    oracle::{admission::admit, pagination, plan, scalar::eval_expr},
};
use std::collections::{BTreeMap, BTreeSet};

pub fn build_test_envs(
    ast: &AstProgram,
    p: &Program,
    ctx: &Context,
) -> Result<Vec<Environment>, Diagnostic> {
    let mut envs = Vec::with_capacity(p.4.len());
    for (t_idx, test) in p.4.iter().enumerate() {
        let test_span = ast
            .decls
            .iter()
            .filter_map(|d| match d {
                super::ast::Decl::Test(t) => Some(t.span),
                _ => None,
            })
            .nth(t_idx);
        let needed = fixtures::reachable(p, test);
        let mut secret_map = BTreeMap::new();
        for f in &test.1 {
            if let Fake::Secret(k, v) = f {
                secret_map.insert(k.clone(), v.clone());
            }
        }
        for &plan_idx in &needed {
            match &p.2[plan_idx].1 {
                Op::Pseudonymize(_, _, key, _) => {
                    let Some(val) = secret_map.get(key) else {
                        return Err(Diagnostic::new(
                            "E0301",
                            test_span,
                            format!("missing fake_secret for pseudonymize key '{key}'"),
                        ));
                    };
                    if val.len() < 32 {
                        return Err(Diagnostic::new(
                            "E0301",
                            test_span,
                            format!(
                                "fake_secret for pseudonymize key '{key}' must be at least 32 bytes"
                            ),
                        ));
                    }
                }
                Op::Read(j, _) => {
                    if let Adapter::Https(_, _, Some(cred), _, _) = &p.1[*j].1.0 {
                        let Some(val) = secret_map.get(cred) else {
                            return Err(Diagnostic::new(
                                "E0301",
                                test_span,
                                format!("missing fake_secret for https credential '{cred}'"),
                            ));
                        };
                        if !crate::host::has_no_controls(val) {
                            return Err(Diagnostic::new(
                                "E0301",
                                test_span,
                                format!(
                                    "fake_secret for https bearer credential '{cred}' cannot be empty or contain control characters"
                                ),
                            ));
                        }
                    }
                }
                _ => {}
            }
        }

        let mut inputs = Vec::new();
        let mut admitted_inputs: Vec<[Vec<Vec<Value>>; 2]> =
            vec![[Vec::new(), Vec::new()]; p.1.len()];
        let mut runtime_ok = true;

        for (s_idx, s) in p.1.iter().enumerate() {
            let Some(fake) = test
                .1
                .iter()
                .find(|f| matches!(f, Fake::Rows(j, _) | Fake::Pages(j, _) if *j == s_idx))
            else {
                continue;
            };
            match fake {
                Fake::Rows(_, expr_rows) => {
                    let mut recs = Vec::with_capacity(expr_rows.len());
                    let mut eval_failed = false;
                    for r in expr_rows {
                        let mut vals = Vec::with_capacity(r.len());
                        for (e, f) in r.iter().zip(&s.1.1.0) {
                            match eval_expr(e, &[], &[]) {
                                Ok(val) => vals.push(Value(f.1, val.1)),
                                Err(_) => {
                                    eval_failed = true;
                                    break;
                                }
                            }
                        }
                        if eval_failed {
                            break;
                        }
                        recs.push(Record::Row(vals));
                    }
                    if eval_failed {
                        runtime_ok = false;
                        inputs.push(Input::RowsInput(s_idx, Vec::new()));
                    } else {
                        if let Ok(adm) = admit(s, recs.clone().into_iter()) {
                            admitted_inputs[s_idx] = adm;
                        } else {
                            runtime_ok = false;
                        }
                        inputs.push(Input::RowsInput(s_idx, recs));
                    }
                }
                Fake::Pages(_, raw_pages) => {
                    let mut pages = Vec::with_capacity(raw_pages.len());
                    for raw in raw_pages {
                        pages.push(frame_https_page(s, raw, test_span)?);
                    }
                    if runtime_ok {
                        let Adapter::Https(h, path, _, mode, _) = &s.1.0 else {
                            return Err(Diagnostic::new(
                                "E0301",
                                test_span,
                                "expected https source",
                            ));
                        };
                        let keys = https_keys(ctx, &s.1.0, &s.1.1.4).unwrap_or(&[]);
                        let mut ev: Vec<RequestEvent> = Vec::new();
                        if pagination::paginate(
                            s_idx,
                            h,
                            path,
                            mode,
                            keys,
                            pages.iter().map(|pg| &pg.1),
                            &mut ev,
                        )
                        .is_ok()
                        {
                            let flat = pages.iter().flat_map(|pg| pg.0.iter().cloned());
                            if let Ok(adm) = admit(s, flat) {
                                admitted_inputs[s_idx] = adm;
                            } else {
                                runtime_ok = false;
                            }
                        } else {
                            runtime_ok = false;
                        }
                    }
                    inputs.push(Input::PagesInput(s_idx, pages));
                }
                Fake::Secret(..) => (),
            }
        }

        let mut perms: Vec<Permutation> = Vec::new();
        let mut macs: Vec<MacEntry> = Vec::new();
        if runtime_ok {
            let needs_aux = needed
                .iter()
                .any(|&i| matches!(p.2[i].1, Op::Shuffle(_) | Op::Pseudonymize(..)));
            if needs_aux {
                precompute_aux(
                    p,
                    &needed,
                    &admitted_inputs,
                    &secret_map,
                    &mut perms,
                    &mut macs,
                );
            }
        }
        perms.sort_by_cached_key(crate::ir::Wire::render);
        macs.sort_by_cached_key(crate::ir::Wire::render);
        envs.push(Environment(inputs, perms, macs));
    }
    Ok(envs)
}

fn precompute_aux(
    p: &Program,
    needed: &BTreeSet<usize>,
    inputs: &[[Vec<Vec<Value>>; 2]],
    secrets: &BTreeMap<String, String>,
    perms: &mut Vec<Permutation>,
    macs: &mut Vec<MacEntry>,
) {
    let mut bags: Vec<Bag> = Vec::with_capacity(p.2.len());
    for (i, q) in p.2.iter().enumerate() {
        if !needed.contains(&i) {
            bags.push((i, Vec::new()));
            continue;
        }
        match &q.1 {
            Op::Shuffle(j) => {
                let len = bags[*j].1.len();
                if !perms.iter().any(|x| x.0 == i && x.1 == len) {
                    perms.push((i, len, (0..len).collect()));
                }
                bags.push((i, bags[*j].1.clone()));
            }
            Op::Pseudonymize(j, field_name, key_name, version) => {
                let Some(col_idx) = p.2[*j].0.0.iter().position(|f| f.0 == *field_name) else {
                    return;
                };
                let Some(secret_val) = secrets.get(key_name) else {
                    return;
                };
                for r in &bags[*j].1 {
                    let v = &r[col_idx];
                    let exists = macs.iter().any(|m| {
                        m.0 == *key_name && m.1 == *version && m.2 == *field_name && m.3 == *v
                    });
                    if !exists {
                        let preimage = format!(
                            "(pseudonym {} {} {})\n",
                            version,
                            quote(field_name),
                            crate::ir::Wire::render(v)
                        );
                        let digest = hmac_sha256(secret_val.as_bytes(), preimage.as_bytes());
                        macs.push(MacEntry(
                            key_name.clone(),
                            *version,
                            field_name.clone(),
                            v.clone(),
                            digest,
                        ));
                    }
                }
                match plan::evaluate(p, i, inputs, &bags, perms, macs) {
                    Ok(rows) => bags.push((i, rows)),
                    Err(_) => return,
                }
            }
            _ => match plan::evaluate(p, i, inputs, &bags, perms, macs) {
                Ok(rows) => bags.push((i, rows)),
                Err(_) => return,
            },
        }
    }
}

pub fn frame_https_page(
    s: &Source,
    raw: &str,
    span: Option<super::Span>,
) -> Result<Page, Diagnostic> {
    let Adapter::Https(_, _, _, mode, _) = &s.1.0 else {
        return Err(Diagnostic::new("E0301", span, "expected https source"));
    };
    let page_json = json::parse(raw).map_err(|msg| {
        Diagnostic::new(
            "E0301",
            span,
            format!("invalid fake_https JSON page: {msg}"),
        )
    })?;
    let body = match mode {
        Pages::LinkHeader(..) => page_json.obj_get("body").ok_or_else(|| {
            Diagnostic::new(
                "E0301",
                span,
                "link_header fake_https page requires 'body' object",
            )
        })?,
        _ => &page_json,
    };
    if !matches!(body, Json::Object(_)) {
        return Err(Diagnostic::new(
            "E0301",
            span,
            "fake_https page body must be a JSON object",
        ));
    }
    let items_key = match mode {
        Pages::Single(k)
        | Pages::PageNumber(_, _, k, _, _)
        | Pages::Cursor(_, k, _, _)
        | Pages::LinkHeader(k, _) => k.as_str(),
    };
    let Some(Json::Array(items)) = body.obj_get(items_key) else {
        return Err(Diagnostic::new(
            "E0301",
            span,
            format!("fake_https page is missing array field '{items_key}'"),
        ));
    };

    let expected_raw: BTreeSet<&str> = s.2.iter().map(|c| c.1.as_str()).collect();
    let mut records = Vec::with_capacity(items.len());
    for item in items {
        let Json::Object(pairs) = item else {
            records.push(Record::Invalid(String::new(), "shape".into()));
            continue;
        };
        let actual_keys: BTreeSet<&str> = pairs.iter().map(|(k, _)| k.as_str()).collect();
        if actual_keys != expected_raw {
            records.push(Record::Invalid(String::new(), "shape".into()));
            continue;
        }
        let mut vals = Vec::with_capacity(s.2.len());
        let mut failed_col = None;
        for c in &s.2 {
            let Some((_, v)) = pairs.iter().find(|(k, _)| *k == c.1) else {
                failed_col = Some(c.0.clone());
                break;
            };
            match json::decode_scalar(v, c.2) {
                Ok(val) => vals.push(val),
                Err(_) => {
                    failed_col = Some(c.0.clone());
                    break;
                }
            }
        }
        if let Some(col) = failed_col {
            records.push(Record::Invalid(col, "decode".into()));
        } else {
            records.push(Record::Row(vals));
        }
    }

    let meta = match mode {
        Pages::Single(_) => PageMeta::Stop,
        Pages::PageNumber(_, _, _, has_more_key, _) => match body.obj_get(has_more_key) {
            Some(Json::Bool(b)) => PageMeta::HasMore(*b),
            _ => PageMeta::MalformedMeta,
        },
        Pages::Cursor(_, _, next_key, _) => match body.obj_get(next_key) {
            Some(Json::Null) => PageMeta::Cursor(None),
            Some(Json::String(tok)) => PageMeta::Cursor(Some(tok.clone())),
            _ => PageMeta::MalformedMeta,
        },
        Pages::LinkHeader(..) => match page_json.obj_get("link") {
            Some(Json::Null) => PageMeta::Link(None),
            Some(Json::String(hdr)) => parse_link_header(hdr),
            _ => PageMeta::MalformedMeta,
        },
    };

    Ok(Page(records, meta))
}

pub fn parse_link_header(header: &str) -> PageMeta {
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
    let mut next_urls: Vec<&str> = Vec::new();
    for raw_item in items {
        let item = raw_item.trim_matches(|c| c == ' ' || c == '\t');
        let Some(rest) = item.strip_prefix('<') else {
            return PageMeta::MalformedMeta;
        };
        let Some((url, after)) = rest.split_once('>') else {
            return PageMeta::MalformedMeta;
        };
        if url.is_empty() || url.contains('<') || url.chars().any(char::is_whitespace) {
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
                || !key
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'*'))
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

    match next_urls.as_slice() {
        [] => PageMeta::Link(None),
        [url] => parse_link_url(url),
        _ => PageMeta::MalformedMeta,
    }
}

fn split_unquoted_unangled(s: &str, sep: u8) -> Option<Vec<&str>> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut start = 0;
    let mut in_angle = false;
    let mut in_quote = false;
    let mut i = 0;
    while i < b.len() {
        let ch = b[i];
        if in_quote {
            if ch == b'\\' {
                i += 2;
                continue;
            }
            if ch == 0x22 {
                in_quote = false;
            }
        } else if in_angle {
            if ch == b'>' {
                in_angle = false;
            } else if ch == b'<' {
                return None;
            }
        } else if ch == b'<' {
            in_angle = true;
        } else if ch == 0x22 {
            in_quote = true;
        } else if ch == sep {
            out.push(&s[start..i]);
            start = i + 1;
        }
        i += 1;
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
            let Ok(p) = p_str.parse::<u64>() else {
                return PageMeta::MalformedMeta;
            };
            (h, p)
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
