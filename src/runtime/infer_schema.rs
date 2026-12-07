#![forbid(unsafe_code)]

use crate::frontend::format_source;
use crate::frontend::lexer::{TokenKind, lex};
use crate::frontend::resolve::BUILTIN_TAGS;
use crate::host::lock::{EntryLock, SchemaLock};
use crate::host::lock_fmt::format_dana_string;
use crate::host::policy::Policy;
use crate::host::{is_ident, sanitize_display};
use crate::ir::{Base, Target, Trust, quote};
use crate::runtime::args::load_host_policy_and_lock;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, Write};
use std::path::PathBuf;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InferTarget {
    Db { conn: String, table: String },
    File(String),
    Https { host: String, path: String },
}

#[derive(Clone, Debug)]
pub struct InferSchemaConfig {
    pub lock: SchemaLock,
    pub policy: Policy,
    pub target: InferTarget,
    pub schema_name: Option<String>,
}

pub fn infer_schema_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_infer_schema_args(rest)?;
    let out = run_infer_schema(&cfg)?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn parse_infer_schema_args(rest: &[String]) -> Result<InferSchemaConfig, String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut schema_name: Option<String> = None;
    let mut positionals: Vec<String> = Vec::new();

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --lock".to_owned())?;
                if lock_path.is_some() {
                    return Err("duplicate --lock flag".into());
                }
                lock_path = Some(PathBuf::from(val));
            }
            "--name" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing schema name after --name".to_owned())?;
                if schema_name.is_some() {
                    return Err("duplicate --name flag".into());
                }
                if !is_valid_schema_ident(val) {
                    return Err(format!("invalid schema name '{}'", sanitize_display(val)));
                }
                schema_name = Some(val.clone());
            }
            arg if arg.starts_with('-') => {
                return Err(format!(
                    "unknown flag '{}' for dana infer-schema",
                    sanitize_display(arg)
                ));
            }
            arg => positionals.push(arg.to_owned()),
        }
        i += 1;
    }

    let target = match positionals.as_slice() {
        [kind, conn, table] if kind == "db" => {
            if !is_ident(conn) {
                return Err(format!(
                    "invalid database identifier '{}'",
                    sanitize_display(conn)
                ));
            }
            InferTarget::Db {
                conn: conn.clone(),
                table: table.clone(),
            }
        }
        [kind, path] if kind == "file" => InferTarget::File(path.clone()),
        [kind, host, path] if kind == "https" => InferTarget::Https {
            host: host.clone(),
            path: path.clone(),
        },
        _ => {
            return Err(
                "usage: dana infer-schema --lock PATH --policy PATH [--name SchemaName] (db CONN TABLE | file PATH | https HOST PATH)"
                    .into(),
            );
        }
    };

    let (maybe_policy, maybe_lock) = load_host_policy_and_lock(&policy_paths, lock_path)?;
    let lock = maybe_lock
        .ok_or_else(|| "dana infer-schema requires --lock PATH or DANA_LOCK".to_owned())?;
    let policy = maybe_policy
        .ok_or_else(|| "dana infer-schema requires --policy PATH or DANA_POLICY".to_owned())?;

    Ok(InferSchemaConfig {
        lock,
        policy,
        target,
        schema_name,
    })
}

pub fn run_infer_schema(cfg: &InferSchemaConfig) -> Result<String, String> {
    let (entry, default_name) = match &cfg.target {
        InferTarget::Db { conn, table } => {
            let target = Target::Db(conn.clone(), table.clone());
            let grant = cfg.policy.read.get(&target).ok_or_else(|| {
                format!(
                    "denied: policy lacks read grant for db {} \"{}\"",
                    sanitize_display(conn),
                    sanitize_display(table)
                )
            })?;
            let entry = cfg.lock.lookup_db(conn, table).ok_or_else(|| {
                format!(
                    "denied: schema.lock missing entry for db {} \"{}\"",
                    sanitize_display(conn),
                    sanitize_display(table)
                )
            })?;
            if !entry_tags_within_grant(entry, grant) {
                return Err(
                    "denied: locked confidentiality floor exceeds policy read grant".into(),
                );
            }
            (entry, derive_schema_name(table))
        }
        InferTarget::File(path) => {
            let target = Target::File(path.clone());
            let grant = cfg.policy.read.get(&target).ok_or_else(|| {
                format!(
                    "denied: policy lacks read grant for file \"{}\"",
                    sanitize_display(path)
                )
            })?;
            let entry = cfg.lock.lookup_file(path).ok_or_else(|| {
                format!(
                    "denied: schema.lock missing entry for file \"{}\"",
                    sanitize_display(path)
                )
            })?;
            if !entry_tags_within_grant(entry, grant) {
                return Err(
                    "denied: locked confidentiality floor exceeds policy read grant".into(),
                );
            }
            (entry, derive_schema_name(path))
        }
        InferTarget::Https { host, path } => {
            let matching_grants: Vec<&BTreeSet<String>> = cfg
                .policy
                .https
                .iter()
                .filter_map(|((gh, gp, _), hg)| (gh == host && gp == path).then_some(&hg.tags))
                .collect();
            if matching_grants.is_empty() {
                return Err(format!(
                    "denied: policy lacks https grant for \"{}\" \"{}\"",
                    sanitize_display(host),
                    sanitize_display(path)
                ));
            }
            let entry = cfg.lock.lookup_https(host, path).ok_or_else(|| {
                format!(
                    "denied: schema.lock missing entry for https \"{}\" \"{}\"",
                    sanitize_display(host),
                    sanitize_display(path)
                )
            })?;
            let authorized = matching_grants
                .iter()
                .any(|tags| entry_tags_within_grant(entry, tags));
            if !authorized {
                return Err(
                    "denied: locked confidentiality floor exceeds policy https grant".into(),
                );
            }
            (entry, derive_schema_name(path))
        }
    };

    let custom_tags = collect_custom_tags(entry);
    let name = match &cfg.schema_name {
        Some(explicit) => {
            if !is_valid_schema_ident(explicit) {
                return Err(format!(
                    "invalid schema name '{}'",
                    sanitize_display(explicit)
                ));
            }
            if custom_tags.iter().any(|t| t == explicit) {
                return Err(format!(
                    "schema name '{}' collides with custom tag declaration",
                    sanitize_display(explicit)
                ));
            }
            explicit.clone()
        }
        None => {
            let mut cand = default_name;
            while custom_tags.iter().any(|t| t == &cand) {
                cand = format!("Schema{cand}");
            }
            cand
        }
    };

    let raw_schema = render_schema_from_entry(&name, &custom_tags, entry);
    format_source(raw_schema.as_bytes()).map_err(|d| d.render(Some(&raw_schema)))
}

fn entry_tags_within_grant(entry: &EntryLock, allowed: &BTreeSet<String>) -> bool {
    entry.row.iter().all(|t| allowed.contains(t))
        && entry.order.iter().all(|t| allowed.contains(t))
        && entry
            .columns
            .iter()
            .all(|c| c.tags.iter().all(|t| allowed.contains(t)))
}

fn collect_custom_tags(entry: &EntryLock) -> Vec<String> {
    let mut tags: Vec<String> = Vec::new();
    for t in entry
        .row
        .iter()
        .chain(entry.order.iter())
        .chain(entry.columns.iter().flat_map(|c| c.tags.iter()))
    {
        if !BUILTIN_TAGS.contains(&t.as_str()) {
            tags.push(t.clone());
        }
    }
    tags.sort_by_key(|t| quote(t));
    tags.dedup();
    tags
}

fn render_schema_from_entry(
    schema_name: &str,
    custom_tags: &[String],
    entry: &EntryLock,
) -> String {
    let mut out = String::new();
    for tag in custom_tags {
        let _ = writeln!(out, "tag {tag}");
    }
    if !custom_tags.is_empty() {
        out.push('\n');
    }
    let _ = writeln!(out, "schema {schema_name} {{");

    let mut used_logical: BTreeSet<String> = BTreeSet::new();
    let mut raw_to_logical: BTreeMap<String, String> = BTreeMap::new();

    for col in &entry.columns {
        let logical = make_logical_ident(&col.name, &mut used_logical);
        raw_to_logical.insert(col.name.clone(), logical.clone());
        let ty_str = base_type_name(col.base);
        let qmark = if col.nullable { "?" } else { "" };
        let from_clause = if logical != col.name {
            format!(" from {}", format_dana_string(&col.name))
        } else {
            String::new()
        };
        let mut annots: Vec<String> = col.tags.clone();
        annots.sort_by_key(|t| quote(t));
        annots.dedup();
        if col.effective_trust() == Trust::Untrusted {
            annots.push("untrusted".to_owned());
        }
        let annot_clause = if annots.is_empty() {
            String::new()
        } else {
            format!(" [{}]", annots.join(", "))
        };
        let _ = writeln!(
            out,
            "  {logical}: {ty_str}{qmark}{from_clause}{annot_clause}"
        );
    }

    for key in &entry.keys {
        let parts: Vec<String> = key
            .iter()
            .filter_map(|raw| raw_to_logical.get(raw).map(|l| format!(".{l}")))
            .collect();
        if parts.len() == key.len() && !parts.is_empty() {
            let _ = writeln!(out, "  key({})", parts.join(", "));
        }
    }

    out.push_str("}\n");
    out
}

fn base_type_name(base: Base) -> &'static str {
    match base {
        Base::Int => "Int",
        Base::Decimal => "Decimal",
        Base::Float => "Float",
        Base::Bool => "Bool",
        Base::Text => "Text",
        Base::Bytes => "Bytes",
        Base::Date => "Date",
        Base::Timestamp => "Timestamp",
        Base::Duration => "Duration",
    }
}

fn is_valid_schema_ident(s: &str) -> bool {
    if !is_ident(s) {
        return false;
    }
    let Ok(tokens) = lex(s) else {
        return false;
    };
    matches!(
        tokens.as_slice(),
        [tok, eof] if matches!(tok.kind, TokenKind::Id(_)) && eof.kind == TokenKind::Eof
    )
}

fn is_valid_field_ident(s: &str) -> bool {
    if !is_ident(s) {
        return false;
    }
    let Ok(tokens) = lex(s) else {
        return false;
    };
    matches!(
        tokens.as_slice(),
        [tok, eof] if tok.kind.is_name() && eof.kind == TokenKind::Eof
    )
}

fn make_logical_ident(raw: &str, used: &mut BTreeSet<String>) -> String {
    let base = if is_valid_field_ident(raw) {
        raw.to_owned()
    } else {
        let mut s = String::new();
        for ch in raw.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                s.push(ch.to_ascii_lowercase());
            } else if !s.ends_with('_') {
                s.push('_');
            }
        }
        let trimmed = s.trim_matches('_');
        let mut cand = if trimmed.is_empty() {
            "col".to_owned()
        } else if trimmed.as_bytes()[0].is_ascii_digit() {
            format!("c_{trimmed}")
        } else {
            trimmed.to_owned()
        };
        if !is_valid_field_ident(&cand) {
            cand.push_str("_col");
        }
        cand
    };

    if used.insert(base.clone()) {
        return base;
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{base}_{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

fn derive_schema_name(raw: &str) -> String {
    let leaf = raw
        .rsplit(['/', '.'])
        .find(|seg| {
            !seg.is_empty()
                && !matches!(
                    seg.to_ascii_lowercase().as_str(),
                    "csv" | "tsv" | "json" | "jsonl" | "parquet" | "gz" | "zst"
                )
        })
        .unwrap_or("Record");
    let mut out = String::new();
    let mut cap_next = true;
    for ch in leaf.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                out.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                out.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if !is_valid_schema_ident(&out) {
        format!("Schema{out}")
    } else {
        out
    }
}
