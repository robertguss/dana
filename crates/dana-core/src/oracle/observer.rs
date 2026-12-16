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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableVisibility {
    Withhold,
    CanonicalSort,
    Ordered,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructurePolicy {
    EnforceUntrusted,
    ConfidentialityOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObservedCell {
    Redacted(String),
    UntrustedHandle(String),
    Visible,
}

#[must_use]
pub fn table_visibility(
    t: &TableTy,
    clearance: &TagSet,
    structure: StructurePolicy,
) -> TableVisibility {
    let untrusted_membership =
        structure == StructurePolicy::EnforceUntrusted && t.membership.trust == Trust::Untrusted;
    if !t.membership.within(clearance) || untrusted_membership {
        return TableVisibility::Withhold;
    }
    let untrusted_order =
        structure == StructurePolicy::EnforceUntrusted && t.order.trust == Trust::Untrusted;
    if !t.order.within(clearance) || untrusted_order {
        TableVisibility::CanonicalSort
    } else {
        TableVisibility::Ordered
    }
}

#[must_use]
pub fn observe_cell_bytes(
    field: &Field,
    bytes: Option<&[u8]>,
    clearance: &TagSet,
    hash_untrusted: bool,
) -> ObservedCell {
    if !field.label.within(clearance) {
        return ObservedCell::Redacted(redacted_tags(&field.label.tags));
    }
    if hash_untrusted
        && field.label.trust == Trust::Untrusted
        && matches!(field.ty.base, Base::Text | Base::Bytes)
        && let Some(raw) = bytes
    {
        return ObservedCell::UntrustedHandle(untrusted_handle(raw));
    }
    ObservedCell::Visible
}

#[must_use]
pub fn observe_cell(
    field: &Field,
    payload: &Payload,
    clearance: &TagSet,
    hash_untrusted: bool,
) -> ObservedCell {
    let raw = match payload {
        Payload::Text(s) => Some(s.as_bytes()),
        Payload::Bytes(b) => Some(b.as_slice()),
        _ => None,
    };
    observe_cell_bytes(field, raw, clearance, hash_untrusted)
}

pub fn render_bag(
    t: &TableTy,
    rows: &Rows,
    clearance: &TagSet,
    agent: bool,
) -> Option<Vec<String>> {
    let policy = if agent {
        StructurePolicy::EnforceUntrusted
    } else {
        StructurePolicy::ConfidentialityOnly
    };
    let visibility = table_visibility(t, clearance, policy);
    if visibility == TableVisibility::Withhold {
        return None;
    }
    let mut visible = rows
        .iter()
        .map(|row| {
            list(
                t.fields
                    .iter()
                    .zip(row)
                    .map(|(f, v)| match observe_cell(f, &v.1, clearance, agent) {
                        ObservedCell::Redacted(tag) => quote(&tag),
                        ObservedCell::UntrustedHandle(handle) => quote(&handle),
                        ObservedCell::Visible => v.render(),
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    if visibility == TableVisibility::CanonicalSort {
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
