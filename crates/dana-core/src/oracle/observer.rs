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

pub fn render_bag(
    t: &TableTy,
    rows: &Rows,
    clearance: &TagSet,
    agent: bool,
) -> Option<Vec<String>> {
    if !t.membership.within(clearance) {
        return None;
    }
    let mut visible = rows
        .iter()
        .map(|row| {
            list(
                t.fields
                    .iter()
                    .zip(row)
                    .map(|(f, v)| {
                        if !f.label.within(clearance) {
                            return quote(&redacted_tags(&f.label.tags));
                        }
                        if agent && f.label.trust == Trust::Untrusted {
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
    if !t.order.within(clearance) {
        visible.sort()
    }
    Some(visible)
}

pub fn render(t: &TableTy, rows: &Rows, clearance: &TagSet, agent: bool) -> Option<Vec<String>> {
    if !t.outcome.within(clearance) {
        return None;
    }
    render_bag(t, rows, clearance, agent)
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
        Result::Ok(_, intents, tests) => {
            let mut outputs = vec![];
            for Intent(i, rows) in intents {
                let Some(s) = p.sinks.get(*i) else {
                    return Transcript::Withheld;
                };
                if let Some(values) = render(&s.ty.1, rows, clearance, agent) {
                    outputs.push((*i, values));
                }
            }
            Transcript::Success(outputs, tests.clone())
        }
    }
}

pub fn observe_released(
    p: &Program,
    ctx: &Context,
    result: &Result,
    clearance: &TagSet,
    agent: bool,
) -> Transcript {
    if integrity::job_outcome(p).within(clearance) {
        return observe(p, result, clearance, agent);
    }
    if !ctx.export_enabled
        || !p
            .sinks
            .iter()
            .any(|s| integrity::sink_residual_outcome(p, Some(ctx), s.plan).within(clearance))
    {
        return Transcript::Withheld;
    }
    match result {
        Result::Error(..) => Transcript::Withheld,
        Result::Ok(_, intents, tests) => {
            let mut outputs = vec![];
            for Intent(i, rows) in intents {
                let Some(s) = p.sinks.get(*i) else {
                    return Transcript::Withheld;
                };
                if integrity::sink_residual_outcome(p, Some(ctx), s.plan).within(clearance)
                    && let Some(values) = render_bag(&s.ty.1, rows, clearance, agent)
                {
                    outputs.push((*i, values));
                }
            }
            Transcript::Success(outputs, tests.clone())
        }
    }
}
