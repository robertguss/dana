#![forbid(unsafe_code)]

use crate::ffi::SecretBuf;
use crate::formats::{AdmissionState, StreamSinks};
use crate::frontend::json::{self, Json};
use crate::ir::{Adapter, PageMeta, Pages, Payload, RequestEvent, Source};
use crate::net::https::http1::Http1Client;
use crate::net::https::link::{build_request_target, parse_link_headers};
use crate::net::https::ssrf::{resolve_and_pin, validate_target_host_path};
use crate::net::https::{HttpsEndpointOverride, HttpsLimits, HttpsTargetPin};
use crate::vm::batch::ColumnBatch;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HttpsFetchStats {
    pub pages_fetched: usize,
    pub connections_opened: usize,
    pub events: Vec<RequestEvent>,
}

fn numbered_query(param: &str, size: usize, page: usize) -> Vec<(String, String)> {
    vec![
        (param.to_owned(), page.to_string()),
        ("per_page".to_owned(), size.to_string()),
    ]
}

pub struct HttpsFetchContext<'a> {
    pub source_idx: usize,
    pub query_keys: &'a [String],
    pub bearer_secret: Option<&'a SecretBuf>,
    pub limits: &'a HttpsLimits,
    pub endpoint_override: Option<&'a HttpsEndpointOverride>,
    pub batch_size: usize,
}

pub fn stream_https_source<FOk, FBad>(
    source: &Source,
    ctx: &HttpsFetchContext<'_>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<HttpsFetchStats, String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let Adapter::Https(host, path, cred, mode, _) = &source.1.0 else {
        return Err("expected HTTPS source adapter".into());
    };
    validate_target_host_path(host, path)?;
    match (cred.is_some(), ctx.bearer_secret.is_some()) {
        (true, false) => return Err("missing bearer credential for HTTPS source".into()),
        (false, true) => {
            return Err("unexpected bearer credential for unauthenticated HTTPS source".into());
        }
        _ => {}
    }

    let pin = match ctx.endpoint_override {
        Some(ov) => HttpsTargetPin {
            addrs: vec![ov.connect_addr],
            ca_cert_path: ov.ca_cert_path.clone(),
        },
        None => HttpsTargetPin {
            addrs: resolve_and_pin(host, 443)?,
            ca_cert_path: None,
        },
    };

    let (cap, mut query, items_key) = match mode {
        Pages::Single(items) => (1usize, Vec::new(), items.as_str()),
        Pages::PageNumber(param, size, items, _, cap) => {
            (*cap, numbered_query(param, *size, 1), items.as_str())
        }
        Pages::Cursor(_, items, _, cap) | Pages::LinkHeader(items, cap) => {
            (*cap, Vec::new(), items.as_str())
        }
    };
    if cap == 0 {
        return Err("invalid zero pagination cap".into());
    }

    let mut client = Http1Client::new(host, pin, ctx.limits, ctx.bearer_secret)?;
    let mut admit =
        AdmissionState::new(source, sinks.collect_ok, sinks.collect_bad, ctx.batch_size);
    let expected_raw: BTreeSet<&str> = source.2.iter().map(|c| c.1.as_str()).collect();
    let mut payloads = vec![Payload::None; source.2.len()];
    let mut seen_queries: BTreeSet<Vec<(String, String)>> = BTreeSet::new();
    let mut events: Vec<RequestEvent> = Vec::new();
    let mut rec_line = 0usize;

    for page_num in 1..=cap {
        if !seen_queries.insert(query.clone()) {
            return Err("HTTPS pagination cycle detected".into());
        }
        let target = build_request_target(path, &query);
        events.push(RequestEvent(
            ctx.source_idx,
            host.clone(),
            path.clone(),
            query,
        ));
        let resp = client.get(&target)?;

        let body_str = std::str::from_utf8(&resp.body)
            .map_err(|_| "HTTPS response body is not valid UTF-8".to_owned())?;
        let page_json = json::parse(body_str)
            .map_err(|_| "HTTPS response body is not valid JSON".to_owned())?;
        if !matches!(page_json, Json::Object(_)) {
            return Err("HTTPS response body must be a JSON object".into());
        }
        let Some(Json::Array(items)) = page_json.obj_get(items_key) else {
            return Err("HTTPS response body missing expected items array".into());
        };

        for item in items {
            rec_line += 1;
            process_https_item(
                rec_line,
                item,
                source,
                &expected_raw,
                &mut payloads,
                &mut admit,
                sinks,
            )?;
        }

        let meta = extract_page_meta(mode, &page_json, &resp.link_headers);
        query = match (mode, meta) {
            (Pages::Single(_), PageMeta::Stop)
            | (Pages::PageNumber(..), PageMeta::HasMore(false))
            | (Pages::Cursor(..), PageMeta::Cursor(None))
            | (Pages::LinkHeader(..), PageMeta::Link(None)) => {
                admit.finish(sinks.on_ok, sinks.on_bad)?;
                return Ok(HttpsFetchStats {
                    pages_fetched: page_num,
                    connections_opened: client.connections_opened(),
                    events,
                });
            }
            (Pages::PageNumber(param, size, ..), PageMeta::HasMore(true)) if page_num < cap => {
                numbered_query(param, *size, page_num + 1)
            }
            (Pages::Cursor(param, ..), PageMeta::Cursor(Some(token)))
                if page_num < cap && !token.chars().any(char::is_control) =>
            {
                vec![(param.clone(), token)]
            }
            (Pages::LinkHeader(..), PageMeta::Link(Some(link)))
                if page_num < cap
                    && link.0 == "https"
                    && link.1 == *host
                    && link.2 == 443
                    && link.3 == *path
                    && link.4.iter().all(|(k, v)| {
                        ctx.query_keys.contains(k) && !v.chars().any(char::is_control)
                    }) =>
            {
                link.4
            }
            _ => return Err("HTTPS pagination metadata invalid or page cap exceeded".into()),
        };
    }

    Err("HTTPS pagination cap exceeded".into())
}

fn extract_page_meta(mode: &Pages, body: &Json, link_headers: &[String]) -> PageMeta {
    match mode {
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
        Pages::LinkHeader(..) => {
            let refs: Vec<&str> = link_headers.iter().map(String::as_str).collect();
            parse_link_headers(&refs)
        }
    }
}

fn process_https_item<FOk, FBad>(
    rec_line: usize,
    item: &Json,
    source: &Source,
    expected_raw: &BTreeSet<&str>,
    payloads: &mut [Payload],
    admit: &mut AdmissionState<'_>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let Json::Object(pairs) = item else {
        admit.push_shape_error(rec_line, sinks.on_bad)?;
        return Ok(());
    };
    let actual_keys: BTreeSet<&str> = pairs.iter().map(|(k, _)| k.as_str()).collect();
    if &actual_keys != expected_raw {
        admit.push_shape_error(rec_line, sinks.on_bad)?;
        return Ok(());
    }
    for (ci, col) in source.2.iter().enumerate() {
        let Some((_, jv)) = pairs.iter().find(|(k, _)| *k == col.1) else {
            admit.push_decode_error(rec_line, &col.0, sinks.on_bad)?;
            return Ok(());
        };
        match json::decode_scalar(jv, col.2) {
            Ok(v) => payloads[ci] = v.1,
            Err(_) => {
                admit.push_decode_error(rec_line, &col.0, sinks.on_bad)?;
                return Ok(());
            }
        }
    }
    let _ = admit.admit_decoded_row(rec_line, payloads, sinks.on_ok, sinks.on_bad)?;
    Ok(())
}
