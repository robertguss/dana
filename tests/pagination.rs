#![forbid(unsafe_code)]

use dana::ir::{Code, LinkTarget, PageMeta::*, Pages, RequestEvent};
use dana::oracle::pagination::paginate;

#[test]
fn numbered_requests_survive_rejection() {
    let mode = Pages::PageNumber("p".into(), 10, "items".into(), "more".into(), 2);
    let request = |n: &str| {
        RequestEvent(
            0,
            "example.org".into(),
            "/items".into(),
            vec![("p".into(), n.into()), ("per_page".into(), "10".into())],
        )
    };
    for (pages, events, result) in [
        (vec![HasMore(false)], vec![request("1")], Ok(())),
        (
            vec![HasMore(true), HasMore(false)],
            vec![request("1"), request("2")],
            Ok(()),
        ),
        (
            vec![HasMore(true), HasMore(true)],
            vec![request("1"), request("2")],
            Err(Code::Pagination),
        ),
        (
            vec![HasMore(true)],
            vec![request("1"), request("2")],
            Err(Code::Pagination),
        ),
        (vec![], vec![request("1")], Err(Code::Pagination)),
    ] {
        let mut actual = vec![];
        assert_eq!(
            paginate(0, "example.org", "/items", &mode, &[], &pages, &mut actual),
            result
        );
        assert_eq!(actual, events);
    }
}

#[test]
fn single_cursor_and_link_transitions() {
    let single = Pages::Single("items".into());
    let cursor = Pages::Cursor("after".into(), "items".into(), "token".into(), 3);
    let links = Pages::LinkHeader("items".into(), 2);
    let target = |host: &str, key: &str| {
        Link(Some(LinkTarget(
            "https".into(),
            host.into(),
            443,
            "/items".into(),
            vec![(key.into(), "2".into())],
        )))
    };
    for (mode, pages, expected, requests) in [
        (&single, vec![Stop], true, 1),
        (&single, vec![Stop, Stop], false, 1),
        (&single, vec![MalformedMeta], false, 1),
        (
            &cursor,
            vec![Cursor(Some("a&b".into())), Cursor(None)],
            true,
            2,
        ),
        (
            &cursor,
            vec![Cursor(Some("a".into())), Cursor(Some("a".into()))],
            false,
            2,
        ),
        (&cursor, vec![Cursor(Some("\n".into()))], false, 1),
        (
            &links,
            vec![target("example.org", "next"), Link(None)],
            true,
            2,
        ),
        (&links, vec![target("other.org", "next")], false, 1),
        (&links, vec![target("example.org", "other")], false, 1),
    ] {
        let mut actual = vec![];
        assert_eq!(
            paginate(
                0,
                "example.org",
                "/items",
                mode,
                &["next".into()],
                &pages,
                &mut actual
            ),
            if expected {
                Ok(())
            } else {
                Err(Code::Pagination)
            }
        );
        assert_eq!(actual.len(), requests);
    }
}
