#![forbid(unsafe_code)]

use crate::host::is_ident;
use crate::host::lock::{ColLock, DbEngine, DbSection, EntryLock, NativeType, SchemaLock};
use crate::ir::{Trust, Wire, quote};
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[must_use]
pub fn format_lock(lock: &SchemaLock) -> String {
    let mut out = String::new();
    let mut first_section = true;

    let mut dbs: Vec<(&String, &DbSection)> = lock.databases.iter().collect();
    dbs.sort_by_key(|(name, _)| quote(name));
    for (db_name, sec) in dbs {
        if sec.tables.is_empty() {
            continue;
        }
        if !first_section {
            out.push('\n');
        }
        first_section = false;
        let engine_str = match sec.engine {
            DbEngine::Postgres => "postgres",
            DbEngine::Sqlite => "sqlite",
        };
        let _ = writeln!(out, "database {db_name} {engine_str}");
        let mut tables: Vec<(&String, &EntryLock)> = sec.tables.iter().collect();
        tables.sort_by_key(|(tname, _)| quote(tname));
        for (tname, entry) in tables {
            let _ = write!(out, "table {} ", format_dana_string(tname));
            write_entry_block(&mut out, entry);
        }
    }

    let mut files: Vec<(&String, &EntryLock)> = lock.files.iter().collect();
    files.sort_by_key(|(path, _)| quote(path));
    for (path, entry) in files {
        if !first_section {
            out.push('\n');
        }
        first_section = false;
        let _ = write!(out, "file {} ", format_dana_string(path));
        write_entry_block(&mut out, entry);
    }

    out
}

#[must_use]
pub fn merge_entry_preserving_floors(
    existing: Option<&EntryLock>,
    mut proposed: EntryLock,
) -> EntryLock {
    let Some(prev) = existing else {
        return normalize_entry(proposed);
    };
    proposed.row = union_sorted_tags(&prev.row, &proposed.row);
    proposed.row_trust = prev.row_trust.max(proposed.row_trust);
    proposed.order = union_sorted_tags(&prev.order, &proposed.order);
    proposed.order_trust = prev.order_trust.max(proposed.order_trust);

    for col in &mut proposed.columns {
        if let Some(old_col) = prev.col(&col.name) {
            col.tags = union_sorted_tags(&old_col.tags, &col.tags);
            col.non_additive |= old_col.non_additive;
            if old_col.person_id && !col.nullable {
                col.person_id = true;
            }
            col.trust_override = merge_trust_override(old_col, col);
        }
    }
    normalize_entry(proposed)
}

fn merge_trust_override(old_col: &ColLock, proposed: &ColLock) -> Option<Trust> {
    if old_col.trust_override == Some(Trust::Untrusted)
        || proposed.trust_override == Some(Trust::Untrusted)
    {
        return Some(Trust::Untrusted);
    }
    if old_col.effective_trust() == Trust::Untrusted {
        if proposed.trust_override == Some(Trust::Trusted)
            || proposed.effective_trust() == Trust::Trusted
        {
            return Some(Trust::Untrusted);
        }
        return proposed.trust_override;
    }
    match (old_col.trust_override, proposed.trust_override) {
        (Some(Trust::Trusted), None) if old_col.base == proposed.base => Some(Trust::Trusted),
        (_, prop) => prop,
    }
}

#[must_use]
pub fn normalize_entry(mut entry: EntryLock) -> EntryLock {
    entry.row = sort_dedup_tags(&entry.row);
    entry.order = sort_dedup_tags(&entry.order);
    for col in &mut entry.columns {
        col.tags = sort_dedup_tags(&col.tags);
        if col.nullable {
            col.person_id = false;
        }
    }
    let mut keys: Vec<Vec<String>> = entry
        .keys
        .into_iter()
        .filter_map(|mut k| {
            k.sort_by_key(|c| quote(c));
            k.dedup();
            let valid = !k.is_empty()
                && k.iter().all(|cn| {
                    entry
                        .columns
                        .iter()
                        .find(|c| c.name == *cn)
                        .is_some_and(|c| !c.nullable)
                });
            valid.then_some(k)
        })
        .collect();
    keys.sort_by_key(|k| k.render());
    keys.dedup();
    entry.keys = keys;
    entry
}

fn union_sorted_tags(a: &[String], b: &[String]) -> Vec<String> {
    let mut all = a.to_vec();
    all.extend(b.iter().cloned());
    sort_dedup_tags(&all)
}

fn sort_dedup_tags(tags: &[String]) -> Vec<String> {
    let mut out = tags.to_vec();
    out.sort_by_key(|t| quote(t));
    out.dedup();
    out
}

fn format_axis_floor(tags: &[String], trust: Trust) -> String {
    let mut items = tags.to_vec();
    if trust == Trust::Untrusted {
        items.push("untrusted".to_owned());
    }
    items.join(", ")
}

fn write_entry_block(out: &mut String, entry: &EntryLock) {
    let norm = normalize_entry(entry.clone());
    out.push_str("{\n");
    let _ = writeln!(
        out,
        "  row [{}]",
        format_axis_floor(&norm.row, norm.row_trust)
    );
    let _ = writeln!(
        out,
        "  order [{}]",
        format_axis_floor(&norm.order, norm.order_trust)
    );
    for col in &norm.columns {
        write_col_line(out, col);
    }
    for key in &norm.keys {
        let parts: Vec<String> = key
            .iter()
            .map(|c| {
                if is_ident(c) {
                    format!(".{c}")
                } else {
                    format!(".{}", format_dana_string(c))
                }
            })
            .collect();
        let _ = writeln!(out, "  key({})", parts.join(", "));
    }
    out.push_str("}\n");
}

fn write_col_line(out: &mut String, col: &ColLock) {
    let col_name = if is_ident(&col.name) {
        col.name.clone()
    } else {
        format_dana_string(&col.name)
    };
    let nt_str = native_type_spelling(col.native_type);
    let modifier = match col.native_type {
        NativeType::NumericSized { precision, scale } => format!("({precision},{scale})"),
        NativeType::TimestamptzSized(precision) | NativeType::TimestampSized(precision) => {
            format!("({precision})")
        }
        NativeType::TextSized(max_len) | NativeType::BpcharSized(max_len) => format!("({max_len})"),
        _ => String::new(),
    };
    let qmark = if col.nullable { "?" } else { "" };
    let mut items = sort_dedup_tags(&col.tags);
    let mut attrs: BTreeSet<&'static str> = BTreeSet::new();
    if col.non_additive {
        attrs.insert("non_additive");
    }
    if col.person_id && !col.nullable {
        attrs.insert("person_id");
    }
    match col.trust_override {
        Some(Trust::Trusted) => {
            attrs.insert("trusted");
        }
        Some(Trust::Untrusted) => {
            attrs.insert("untrusted");
        }
        None => {}
    }
    let mut sorted_attrs: Vec<&'static str> = attrs.into_iter().collect();
    sorted_attrs.sort_by_key(|a| quote(a));
    for a in sorted_attrs {
        items.push(a.to_owned());
    }
    let _ = writeln!(
        out,
        "  {col_name}: {nt_str}{modifier}{qmark} [{}]",
        items.join(", ")
    );
}

#[must_use]
pub fn native_type_spelling(nt: NativeType) -> &'static str {
    match nt {
        NativeType::Bigint => "bigint",
        NativeType::Integer => "integer",
        NativeType::Smallint => "smallint",
        NativeType::Numeric | NativeType::NumericSized { .. } => "numeric",
        NativeType::Double => "double",
        NativeType::Real => "real",
        NativeType::Boolean => "boolean",
        NativeType::Text | NativeType::TextSized(_) => "text",
        NativeType::Bpchar | NativeType::BpcharSized(_) => "bpchar",
        NativeType::Uuid => "uuid",
        NativeType::Blob => "blob",
        NativeType::Bytea => "bytea",
        NativeType::Date => "date",
        NativeType::Timestamptz | NativeType::TimestamptzSized(_) => "timestamptz",
        NativeType::Timestamp | NativeType::TimestampSized(_) => "timestamp",
        NativeType::DurationUs => "duration_us",
    }
}

#[must_use]
pub fn format_dana_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '$' => out.push_str("\\$"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
