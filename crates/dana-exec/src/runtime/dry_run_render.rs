#![forbid(unsafe_code)]

use crate::db::DbBinding;
use crate::formats::{ExactKeySet, encode_payload_key};
use crate::runtime::db_session::DbReadSessions;
use crate::runtime::dry_run::DryRunUpsertDiff;
use crate::vm::budget::{MemoryReservation, VmMemoryBudget, payload_bytes, value_row_bytes};
use crate::vm::fixtures::format_bounded_payload;
use crate::vm::stream::VmError;
use dana_core::host::lock::{ColLock, EntryLock};
use dana_core::host::sanitize_display;
use dana_core::ir::{Destination, Field, Payload, Sink, TagSet, Trust, Value};
use dana_core::oracle::observer::{
    StructurePolicy, TableVisibility, redacted_tags, render_row, table_visibility, untrusted_handle,
};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::fmt::Write as _;

pub(super) const MAX_PREVIEW_ROWS: usize = 50;

const _: () = {
    assert!(MAX_PREVIEW_ROWS > 0);
    assert!(MAX_PREVIEW_ROWS <= 1000);
};
pub(super) const MAX_DIFF_SAMPLES: usize = 10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum UpsertSample {
    Insert(Vec<Value>),
    Update {
        before: Vec<Payload>,
        after: Vec<Value>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct HumanUpsertDiff {
    pub(super) summary: DryRunUpsertDiff,
    pub(super) samples: Vec<UpsertSample>,
    pub(super) before_trust: Vec<Trust>,
}

pub(super) struct UpsertDiffTarget<'a> {
    pub(super) db_sessions: &'a DbReadSessions,
    pub(super) binding: &'a DbBinding,
    pub(super) lock: &'a EntryLock,
    pub(super) conn: &'a str,
    pub(super) table: &'a str,
    pub(super) sink: &'a Sink,
    pub(super) keys: &'a [String],
    pub(super) budget: &'a VmMemoryBudget,
}

pub(super) fn compute_readonly_upsert_diff(
    target: &UpsertDiffTarget<'_>,
    incoming: &[Vec<Value>],
    collect_samples: bool,
) -> Result<HumanUpsertDiff, String> {
    let fields = &target.sink.ty.1.fields;
    let key_indices: Vec<usize> = target
        .keys
        .iter()
        .map(|k| {
            fields
                .iter()
                .position(|f| f.name == *k)
                .ok_or_else(|| format!("db_upsert key '{k}' missing from sink"))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut mem = target.budget.reservation();
    validate_unique_incoming_keys(incoming, &key_indices, &mut mem)?;
    let existing_by_key = load_existing_rows_by_key(target, fields, &key_indices, &mut mem)?;

    let mut inserts = 0usize;
    let mut updates = 0usize;
    let mut unchanged = 0usize;
    let mut samples = Vec::new();
    let mut kbuf = Vec::new();
    for r in incoming {
        kbuf.clear();
        for &ki in &key_indices {
            encode_payload_key(&r[ki].1, &mut kbuf);
        }
        match existing_by_key.get(&kbuf) {
            None => {
                inserts += 1;
                if collect_samples && samples.len() < MAX_DIFF_SAMPLES {
                    mem.reserve(value_row_bytes(r))
                        .map_err(VmError::into_message)?;
                    samples.push(UpsertSample::Insert(r.clone()));
                }
            }
            Some(prev) => {
                let same = prev.len() == r.len() && prev.iter().zip(r).all(|(a, b)| a == &b.1);
                if same {
                    unchanged += 1;
                } else {
                    updates += 1;
                    if collect_samples && samples.len() < MAX_DIFF_SAMPLES {
                        let sample_bytes =
                            value_row_bytes(r).saturating_add(prev.iter().map(payload_bytes).sum());
                        mem.reserve(sample_bytes).map_err(VmError::into_message)?;
                        samples.push(UpsertSample::Update {
                            before: prev.clone(),
                            after: r.clone(),
                        });
                    }
                }
            }
        }
    }

    let before_trust: Vec<Trust> = fields
        .iter()
        .map(|f| {
            target
                .lock
                .col(&f.name)
                .map_or(Trust::Untrusted, ColLock::effective_trust)
                .max(f.label.trust)
        })
        .collect();

    Ok(HumanUpsertDiff {
        summary: DryRunUpsertDiff {
            inserts,
            updates,
            unchanged,
        },
        samples,
        before_trust,
    })
}

fn validate_unique_incoming_keys(
    incoming: &[Vec<Value>],
    key_indices: &[usize],
    mem: &mut MemoryReservation,
) -> Result<(), String> {
    let mut seen_incoming = ExactKeySet::new();
    let mut kbuf = Vec::new();
    for r in incoming {
        kbuf.clear();
        for &ki in key_indices {
            encode_payload_key(&r[ki].1, &mut kbuf);
        }
        if !seen_incoming.insert_payloads(key_indices.iter().map(|&ci| &r[ci].1)) {
            return Err("duplicate key in db_upsert input".into());
        }
        mem.reserve(kbuf.len() + 64)
            .map_err(VmError::into_message)?;
    }
    Ok(())
}

fn load_existing_rows_by_key(
    target: &UpsertDiffTarget<'_>,
    fields: &[Field],
    key_indices: &[usize],
    mem: &mut MemoryReservation,
) -> Result<HashMap<Vec<u8>, Vec<Payload>>, String> {
    let mut existing_by_key: HashMap<Vec<u8>, Vec<Payload>> = HashMap::new();
    target.db_sessions.stream_table_rows_readonly(
        target.conn,
        target.binding,
        target.table,
        target.lock,
        fields,
        &mut |er| {
            let mut key = Vec::new();
            for &ki in key_indices {
                encode_payload_key(&er[ki], &mut key);
            }
            let bytes = key.len() + er.iter().map(payload_bytes).sum::<usize>() + 64;
            mem.reserve(bytes).map_err(VmError::into_message)?;
            if existing_by_key.insert(key, er).is_some() {
                return Err(format!(
                    "duplicate key in target database table '{}.{}'",
                    target.conn, target.table
                ));
            }
            Ok(())
        },
    )?;
    Ok(existing_by_key)
}

fn select_canonical_preview_lines(
    rows: &[Vec<Value>],
    budget: &VmMemoryBudget,
    mut format_line: impl FnMut(&[Value]) -> String,
) -> Result<(Vec<String>, MemoryReservation), String> {
    let cap = MAX_PREVIEW_ROWS.min(rows.len());
    let mut largest: BinaryHeap<Reverse<usize>> = BinaryHeap::with_capacity(cap);
    for row in rows {
        let line_bytes = format_line(row)
            .len()
            .saturating_add(std::mem::size_of::<String>());
        if largest.len() < MAX_PREVIEW_ROWS {
            largest.push(Reverse(line_bytes));
        } else if let Some(&Reverse(smallest_top)) = largest.peek()
            && line_bytes > smallest_top
        {
            let _ = largest.pop();
            largest.push(Reverse(line_bytes));
        }
    }
    let mut allowance = 0usize;
    for Reverse(sz) in largest {
        allowance = allowance
            .checked_add(sz)
            .ok_or_else(|| "memory limit exceeded (canonical preview size overflow)".to_owned())?;
    }
    let mut mem = budget.reservation();
    mem.reserve(allowance).map_err(VmError::into_message)?;

    let mut heap: BinaryHeap<String> = BinaryHeap::with_capacity(cap);
    for row in rows {
        let line = format_line(row);
        if heap.len() < MAX_PREVIEW_ROWS {
            heap.push(line);
        } else if let Some(top) = heap.peek()
            && line < *top
        {
            let _ = heap.pop();
            heap.push(line);
        }
    }
    Ok((heap.into_sorted_vec(), mem))
}

pub(super) fn render_sink_preview_bounded(
    sink: &Sink,
    rows: &[Vec<Value>],
    total_rows: usize,
    clearance: &TagSet,
    diff: Option<&DryRunUpsertDiff>,
    budget: &VmMemoryBudget,
) -> Result<String, String> {
    let mut out = String::new();
    let _ = writeln!(out, "== {} ==", sanitize_display(&sink.name));
    if !sink.ty.1.outcome.within(clearance) {
        out.push_str("[WITHHELD]\n");
        return Ok(out);
    }
    let visibility = table_visibility(&sink.ty.1, clearance, StructurePolicy::EnforceUntrusted);
    if visibility == TableVisibility::Withhold {
        out.push_str("[WITHHELD]\n");
        return Ok(out);
    }
    let diff_allowed = sink.ty.1.fields.iter().all(|f| f.label.within(clearance))
        && sink.ty.1.membership.within(clearance)
        && sink.ty.1.membership.trust == Trust::Trusted
        && sink.ty.1.order.within(clearance)
        && sink.ty.1.outcome.within(clearance);
    if diff_allowed && let Some(d) = diff {
        let _ = writeln!(
            out,
            "diff: inserts={} updates={} unchanged={}",
            d.inserts, d.updates, d.unchanged
        );
    } else if matches!(sink.ty.0, Destination::DbUpsert(..)) {
        out.push_str("diff: [WITHHELD]\n");
    }
    let display_total = total_rows.max(rows.len());
    let _ = writeln!(out, "rows: {display_total}");
    let (lines, _render_mem) = if visibility == TableVisibility::CanonicalSort {
        select_canonical_preview_lines(rows, budget, |row| {
            render_row(&sink.ty.1, row, clearance, true)
        })?
    } else {
        let mut render_mem = budget.reservation();
        let mut out_lines = Vec::with_capacity(MAX_PREVIEW_ROWS.min(rows.len()));
        for row in rows.iter().take(MAX_PREVIEW_ROWS) {
            let line = render_row(&sink.ty.1, row, clearance, true);
            render_mem
                .reserve(line.len().saturating_add(std::mem::size_of::<String>()))
                .map_err(VmError::into_message)?;
            out_lines.push(line);
        }
        (out_lines, render_mem)
    };
    for line in &lines {
        let _ = writeln!(out, "{}", sanitize_display(line));
    }
    if display_total > MAX_PREVIEW_ROWS {
        let _ = writeln!(
            out,
            "... ({} more rows omitted)",
            display_total - MAX_PREVIEW_ROWS
        );
    }
    Ok(out)
}

pub(super) fn render_human_sink_preview(
    sink: &Sink,
    rows: &[Vec<Value>],
    total_rows: usize,
    diff: Option<&HumanUpsertDiff>,
    budget: &VmMemoryBudget,
) -> Result<String, String> {
    let mut out = String::new();
    let _ = writeln!(out, "== {} ==", sanitize_display(&sink.name));
    let has_secret_membership = sink.ty.1.membership.tags.iter().any(|t| t == "secret");
    if has_secret_membership {
        out.push_str("[WITHHELD]\n");
        return Ok(out);
    }
    let fields = &sink.ty.1.fields;

    if let Some(d) = diff {
        write_human_upsert_diff(&mut out, fields, d);
    } else if matches!(sink.ty.0, Destination::DbUpsert(..)) {
        out.push_str("diff: [WITHHELD]\n");
    }

    let display_total = total_rows.max(rows.len());
    let _ = writeln!(out, "rows: {display_total}");
    if !fields.is_empty() {
        write_human_table_rows(&mut out, sink, rows, display_total, budget)?;
    }
    Ok(out)
}

fn write_human_upsert_diff(out: &mut String, fields: &[Field], d: &HumanUpsertDiff) {
    let _ = writeln!(
        out,
        "diff: inserts={} updates={} unchanged={}",
        d.summary.inserts, d.summary.updates, d.summary.unchanged
    );
    for sample in &d.samples {
        match sample {
            UpsertSample::Insert(vals) => {
                let cells: Vec<String> = fields
                    .iter()
                    .zip(vals.iter())
                    .map(|(f, v)| format_human_cell(f, &v.1))
                    .collect();
                let _ = writeln!(out, "  + insert: | {} |", cells.join(" | "));
            }
            UpsertSample::Update { before, after } => {
                let cells: Vec<String> = fields
                    .iter()
                    .enumerate()
                    .map(|(ci, f)| {
                        let new_cell = format_human_cell(f, &after[ci].1);
                        let old_trust = d
                            .before_trust
                            .get(ci)
                            .copied()
                            .unwrap_or(Trust::Untrusted)
                            .max(f.label.trust);
                        let old_cell = before.get(ci).map_or_else(
                            || "none".to_owned(),
                            |p| format_human_cell_with_trust(f, old_trust, p),
                        );
                        if old_cell == new_cell {
                            new_cell
                        } else {
                            format!("{old_cell} -> {new_cell}")
                        }
                    })
                    .collect();
                let _ = writeln!(out, "  ~ update: | {} |", cells.join(" | "));
            }
        }
    }
    let changed = d.summary.inserts.saturating_add(d.summary.updates);
    if changed > d.samples.len() {
        let _ = writeln!(
            out,
            "  ... ({} more change(s) omitted)",
            changed - d.samples.len()
        );
    }
}

fn write_human_table_rows(
    out: &mut String,
    sink: &Sink,
    rows: &[Vec<Value>],
    display_total: usize,
    budget: &VmMemoryBudget,
) -> Result<(), String> {
    let fields = &sink.ty.1.fields;
    let headers: Vec<String> = fields.iter().map(|f| sanitize_display(&f.name)).collect();
    let dashes: Vec<&str> = fields.iter().map(|_| "---").collect();
    let _ = writeln!(out, "| {} |", headers.join(" | "));
    let _ = writeln!(out, "| {} |", dashes.join(" | "));
    let order_secret = sink.ty.1.order.tags.iter().any(|t| t == "secret");
    if order_secret {
        let (lines, _render_mem) = select_canonical_preview_lines(rows, budget, |row| {
            let cells: Vec<String> = fields
                .iter()
                .zip(row.iter())
                .map(|(f, v)| format_human_cell(f, &v.1))
                .collect();
            format!("| {} |", cells.join(" | "))
        })?;
        for line in lines {
            let _ = writeln!(out, "{line}");
        }
    } else {
        let mut render_mem = budget.reservation();
        for row in rows.iter().take(MAX_PREVIEW_ROWS) {
            let cells: Vec<String> = fields
                .iter()
                .zip(row.iter())
                .map(|(f, v)| format_human_cell(f, &v.1))
                .collect();
            let line = format!("| {} |", cells.join(" | "));
            render_mem
                .reserve(line.len().saturating_add(std::mem::size_of::<String>()))
                .map_err(VmError::into_message)?;
            let _ = writeln!(out, "{line}");
        }
    }
    if display_total > MAX_PREVIEW_ROWS {
        let _ = writeln!(
            out,
            "... ({} more rows omitted)",
            display_total - MAX_PREVIEW_ROWS
        );
    }
    Ok(())
}

fn format_human_cell(field: &Field, payload: &Payload) -> String {
    format_human_cell_with_trust(field, field.label.trust, payload)
}

fn format_human_cell_with_trust(field: &Field, trust: Trust, payload: &Payload) -> String {
    if field.label.tags.iter().any(|t| t == "secret") {
        return redacted_tags(&["secret".to_owned()]);
    }
    if trust == Trust::Untrusted {
        match payload {
            Payload::Text(s) => return untrusted_handle(s.as_bytes()),
            Payload::Bytes(b) => return untrusted_handle(b),
            _ => {}
        }
    }
    format_bounded_payload(payload)
}
