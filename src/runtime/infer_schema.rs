#![forbid(unsafe_code)]

use crate::frontend::format_source;
use crate::host::is_ident;
use crate::host::lock::{EntryLock, SchemaLock, parse_lock};
use crate::host::lock_fmt::format_dana_string;
use crate::host::policy::{Policy, intersect_policies, parse_policy};
use crate::ir::{Base, Target, Trust, quote};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::Write as _;
use std::fs;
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
                if !is_ident(val) || is_reserved_keyword(val) {
                    return Err(format!("invalid schema name '{val}'"));
                }
                schema_name = Some(val.clone());
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{arg}' for dana infer-schema"));
            }
            arg => positionals.push(arg.to_owned()),
        }
        i += 1;
    }

    let target = match positionals.as_slice() {
        [kind, conn, table] if kind == "db" => InferTarget::Db {
            conn: conn.clone(),
            table: table.clone(),
        },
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

    let mut all_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        all_policy_paths.extend(env::split_paths(&env_pol));
    }
    all_policy_paths.extend(policy_paths);

    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => lock_path = Some(env_lp),
            _ => {}
        }
    }

    let lp = lock_path
        .ok_or_else(|| "dana infer-schema requires --lock PATH or DANA_LOCK".to_owned())?;
    if all_policy_paths.is_empty() {
        return Err("dana infer-schema requires --policy PATH or DANA_POLICY".into());
    }

    let lock_bytes =
        fs::read(&lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
    let lock =
        parse_lock(&lock_bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?;

    let mut parsed_policies = Vec::with_capacity(all_policy_paths.len());
    for p in all_policy_paths {
        let bytes =
            fs::read(&p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
        parsed_policies.push(
            parse_policy(&bytes).map_err(|e| format!("policy error in {}: {e}", p.display()))?,
        );
    }
    let policy = intersect_policies(&parsed_policies);

    Ok(InferSchemaConfig {
        lock,
        policy,
        target,
        schema_name,
    })
}

pub fn run_infer_schema(cfg: &InferSchemaConfig) -> Result<String, String> {
    let (entry, allowed_tags, default_name) =
        match &cfg.target {
            InferTarget::Db { conn, table } => {
                let target = Target::Db(conn.clone(), table.clone());
                let grant = cfg.policy.read.get(&target).ok_or_else(|| {
                    format!("denied: policy lacks read grant for db {conn} \"{table}\"")
                })?;
                let entry = cfg.lock.lookup_db(conn, table).ok_or_else(|| {
                    format!("denied: schema.lock missing entry for db {conn} \"{table}\"")
                })?;
                (entry, grant.clone(), derive_schema_name(table))
            }
            InferTarget::File(path) => {
                let target = Target::File(path.clone());
                let grant = cfg.policy.read.get(&target).ok_or_else(|| {
                    format!("denied: policy lacks read grant for file \"{path}\"")
                })?;
                let entry = cfg.lock.lookup_file(path).ok_or_else(|| {
                    format!("denied: schema.lock missing entry for file \"{path}\"")
                })?;
                (entry, grant.clone(), derive_schema_name(path))
            }
            InferTarget::Https { host, path } => {
                let mut grant_tags: Option<BTreeSet<String>> = None;
                for ((gh, gp, _), hg) in &cfg.policy.https {
                    if gh == host && gp == path {
                        match &mut grant_tags {
                            None => grant_tags = Some(hg.tags.clone()),
                            Some(acc) => {
                                for t in &hg.tags {
                                    acc.insert(t.clone());
                                }
                            }
                        }
                    }
                }
                let grant = grant_tags.ok_or_else(|| {
                    format!("denied: policy lacks https grant for \"{host}\" \"{path}\"")
                })?;
                let entry = cfg.lock.lookup_https(host, path).ok_or_else(|| {
                    format!("denied: schema.lock missing entry for https \"{host}\" \"{path}\"")
                })?;
                (entry, grant, derive_schema_name(path))
            }
        };

    verify_entry_tags_within_grant(entry, &allowed_tags)?;

    let name = cfg.schema_name.clone().unwrap_or(default_name);
    let raw_schema = render_schema_from_entry(&name, entry);
    format_source(raw_schema.as_bytes()).map_err(|d| d.render(Some(&raw_schema)))
}

fn verify_entry_tags_within_grant(
    entry: &EntryLock,
    allowed: &BTreeSet<String>,
) -> Result<(), String> {
    let mut union: BTreeSet<&str> = BTreeSet::new();
    for t in &entry.row {
        union.insert(t.as_str());
    }
    for t in &entry.order {
        union.insert(t.as_str());
    }
    for c in &entry.columns {
        for t in &c.tags {
            union.insert(t.as_str());
        }
    }
    for t in union {
        if !allowed.contains(t) {
            return Err(format!(
                "denied: locked confidentiality tag '{t}' exceeds policy read grant"
            ));
        }
    }
    Ok(())
}

fn render_schema_from_entry(schema_name: &str, entry: &EntryLock) -> String {
    let mut out = String::new();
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

fn make_logical_ident(raw: &str, used: &mut BTreeSet<String>) -> String {
    let base = if is_ident(raw) && !is_reserved_keyword(raw) {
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
        if is_reserved_keyword(&cand) {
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
                    *seg,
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
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() || is_reserved_keyword(&out) {
        format!("Schema{out}")
    } else {
        out
    }
}

fn is_reserved_keyword(s: &str) -> bool {
    matches!(
        s,
        "tag"
            | "schema"
            | "source"
            | "pipeline"
            | "fn"
            | "sink"
            | "test"
            | "if"
            | "else"
            | "and"
            | "or"
            | "not"
            | "true"
            | "false"
            | "none"
            | "as"
            | "from"
            | "where"
            | "assert"
            | "table"
            | "Int"
            | "Decimal"
            | "Float"
            | "Bool"
            | "Text"
            | "Bytes"
            | "Date"
            | "Timestamp"
            | "Duration"
            | "Table"
    )
}
