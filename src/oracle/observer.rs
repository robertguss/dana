#![forbid(unsafe_code)]
use super::plan::Rows;
use crate::ir::{sha256::sha256, *};

#[must_use]
pub fn untrusted_handle(bytes: &[u8]) -> String {
    format!(
        "[UNTRUSTED_TEXT:sha256:{}:len={}]",
        hex(&sha256(bytes)),
        bytes.len()
    )
}

#[must_use]
pub fn redacted_tags(tags: &[String]) -> String {
    let mut sorted: Vec<String> = tags.to_vec();
    sorted.sort();
    sorted.dedup();
    format!("[REDACTED:{}]", sorted.join(","))
}

pub fn render(t: &TableTy, rows: &Rows, clearance: &TagSet, agent: bool) -> Option<Vec<String>> {
    if !t.1.within(clearance) || !t.4.within(clearance) {
        return None;
    }
    let mut visible = rows
        .iter()
        .map(|row| {
            list(
                t.0.iter()
                    .zip(row)
                    .map(|(f, v)| {
                        if !f.2.within(clearance) {
                            return quote(&redacted_tags(&f.2.0));
                        }
                        if agent && f.2.1 == Trust::Untrusted {
                            match &v.1 {
                                Payload::Text(s) => return quote(&untrusted_handle(s.as_bytes())),
                                Payload::Bytes(b) => return quote(&untrusted_handle(b)),
                                _ => (),
                            }
                        }
                        v.render()
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    if !t.2.within(clearance) {
        visible.sort()
    }
    Some(visible)
}
pub fn requests(p: &Program, events: &[RequestEvent], clearance: &TagSet) -> Vec<RequestEvent> {
    if clearance.is_empty() {
        return vec![];
    }
    events
        .iter()
        .filter(|e| p.1.get(e.0).is_some_and(|s| s.1.1.axes().within(clearance)))
        .cloned()
        .collect()
}

#[derive(Debug, PartialEq, Eq)]
pub enum Transcript {
    Withheld,
    Failure(Code),
    Success(Vec<(usize, Vec<String>)>, Vec<bool>),
}

pub fn observe(p: &Program, result: &Result, clearance: &TagSet, agent: bool) -> Transcript {
    if !integrity::job_outcome(p).within(clearance) {
        return Transcript::Withheld;
    }
    match result {
        Result::Error(code, l) if l.within(clearance) => Transcript::Failure(*code),
        Result::Error(..) => Transcript::Withheld,
        Result::Ok(_, _, intents, tests) => {
            let mut outputs = vec![];
            for Intent(i, rows) in intents {
                let Some(s) = p.3.get(*i) else {
                    return Transcript::Withheld;
                };
                if let Some(values) = render(&s.1.1, rows, clearance, agent) {
                    outputs.push((*i, values));
                }
            }
            Transcript::Success(outputs, tests.clone())
        }
    }
}
