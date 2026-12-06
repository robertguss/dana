#![forbid(unsafe_code)]

use crate::ir::{Code, PageMeta, Pages, Query, RequestEvent};
use std::collections::BTreeSet;

fn numbered(param: &str, size: usize, n: usize) -> Query {
    vec![
        (param.into(), n.to_string()),
        ("per_page".into(), size.to_string()),
    ]
}

pub fn paginate<'a>(
    source: usize,
    host: &str,
    path: &str,
    mode: &Pages,
    keys: &[String],
    pages: impl IntoIterator<Item = &'a PageMeta>,
    events: &mut Vec<RequestEvent>,
) -> Result<(), Code> {
    let (cap, mut query) = match mode {
        Pages::Single(_) => (1, vec![]),
        Pages::PageNumber(param, size, _, _, cap) => (*cap, numbered(param, *size, 1)),
        Pages::Cursor(_, _, _, cap) | Pages::LinkHeader(_, cap) => (*cap, vec![]),
    };
    let mut seen = BTreeSet::new();
    let mut pages = pages.into_iter();
    for n in 1..=cap {
        if !seen.insert(query.clone()) {
            return Err(Code::Pagination);
        }
        events.push(RequestEvent(source, host.into(), path.into(), query));
        query = match (mode, pages.next().ok_or(Code::Pagination)?) {
            (Pages::Single(_), PageMeta::Stop)
            | (Pages::PageNumber(..), PageMeta::HasMore(false))
            | (Pages::Cursor(..), PageMeta::Cursor(None))
            | (Pages::LinkHeader(..), PageMeta::Link(None)) => {
                return if pages.next().is_none() {
                    Ok(())
                } else {
                    Err(Code::Pagination)
                };
            }
            (Pages::PageNumber(param, size, ..), PageMeta::HasMore(true)) if n < cap => {
                numbered(param, *size, n + 1)
            }
            (Pages::Cursor(param, ..), PageMeta::Cursor(Some(token)))
                if !token.chars().any(char::is_control) =>
            {
                vec![(param.clone(), token.clone())]
            }
            (Pages::LinkHeader(..), PageMeta::Link(Some(link)))
                if link.0 == "https"
                    && link.1 == host
                    && link.2 == 443
                    && link.3 == path
                    && link
                        .4
                        .iter()
                        .all(|(k, v)| keys.contains(k) && !v.chars().any(char::is_control)) =>
            {
                link.4.clone()
            }
            _ => return Err(Code::Pagination),
        };
    }
    Err(Code::Pagination)
}
