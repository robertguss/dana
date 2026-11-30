//! Multi-file column-level lineage, sensitivity-flow graph (`dana lineage`),
//! and zero-LLM codebase symbol/schema/policy index (`dana index --json`).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::base::FileId;
use crate::formats::json::{JsonValue, to_json_compact};
use crate::syntax::{SchemaRelKind, TopItem, TypeArg, TypeKind, parse_module};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineageFormat {
    Mermaid,
    Html,
    Json,
    OpenLineage,
}

impl LineageFormat {
    /// Parse `"mermaid"`, `"html"`, `"json"`, or `"openlineage"`.
    ///
    /// # Errors
    /// Returns an error string on unsupported format names.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "mermaid" | "mmd" => Ok(Self::Mermaid),
            "html" => Ok(Self::Html),
            "json" => Ok(Self::Json),
            "openlineage" | "ol" => Ok(Self::OpenLineage),
            other => Err(format!(
                "unsupported lineage format `{other}` (expected mermaid, html, json, or openlineage)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SchemaIndexEntry {
    pub file: String,
    pub module: String,
    pub name: String,
    pub fields: Vec<(String, Vec<String>)>,
    pub keys: Vec<Vec<String>>,
    pub relations: Vec<(String, String, String, String)>,
}

#[derive(Clone, Debug)]
pub struct FnIndexEntry {
    pub file: String,
    pub module: String,
    pub name: String,
    pub params: Vec<String>,
    pub sinks: Vec<(String, Vec<String>)>,
}

#[derive(Clone, Debug)]
pub struct CodebaseIndex {
    pub files: Vec<String>,
    pub schemas: Vec<SchemaIndexEntry>,
    pub functions: Vec<FnIndexEntry>,
    pub edges: Vec<(String, String, String)>,
}

/// Build a multi-file lineage and symbol index across `.dana` files.
///
/// # Errors
/// Returns an error string if a file cannot be read.
pub fn build_codebase_index(paths: &[PathBuf]) -> Result<CodebaseIndex, String> {
    let mut files = Vec::new();
    let mut schemas = Vec::new();
    let mut functions = Vec::new();
    let mut edges = Vec::new();

    for path in paths {
        let src = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let path_str = path.display().to_string();
        files.push(path_str.clone());
        let Ok(parsed) = parse_module(FileId(0), &src) else {
            continue;
        };
        let mod_name = parsed
            .header
            .path
            .iter()
            .map(|seg| seg.name.as_str())
            .collect::<Vec<_>>()
            .join(".");

        for item in &parsed.items {
            match item {
                TopItem::Schema(s) => {
                    let fields: Vec<(String, Vec<String>)> = s
                        .fields
                        .iter()
                        .map(|f| {
                            (
                                f.name.name.clone(),
                                f.tags.iter().map(|t| t.name.clone()).collect(),
                            )
                        })
                        .collect();
                    let keys: Vec<Vec<String>> = s
                        .keys
                        .iter()
                        .map(|k| k.cols.iter().map(|c| c.name.clone()).collect())
                        .collect();
                    let mut rels = Vec::new();
                    for r in &s.relations {
                        let kind = match r.kind {
                            SchemaRelKind::HasMany => "has_many",
                            SchemaRelKind::BelongsTo => "belongs_to",
                        };
                        rels.push((
                            kind.to_string(),
                            r.name.name.clone(),
                            r.target_schema.name.clone(),
                            r.on_col.name.clone(),
                        ));
                        edges.push((
                            s.name.name.clone(),
                            r.target_schema.name.clone(),
                            format!("{kind} .{}", r.on_col.name),
                        ));
                    }
                    schemas.push(SchemaIndexEntry {
                        file: path_str.clone(),
                        module: mod_name.clone(),
                        name: s.name.name.clone(),
                        fields,
                        keys,
                        relations: rels,
                    });
                }
                TopItem::Fn(f) => {
                    let mut params = Vec::new();
                    let mut sinks = Vec::new();
                    for p in &f.params {
                        params.push(p.name.name.clone());
                        if let TypeKind::Named { name, args } = &p.ty.kind {
                            if matches!(
                                name.name.as_str(),
                                "WriteFiles" | "WriteTable" | "Console" | "HttpsAllow"
                            ) {
                                let target = args
                                    .iter()
                                    .find_map(|a| match a {
                                        TypeArg::Text { value, .. } => Some(value.clone()),
                                        _ => None,
                                    })
                                    .unwrap_or_default();
                                let mut allows = Vec::new();
                                for a in args {
                                    if let TypeArg::NamedTags { name: an, tags, .. } = a
                                        && an.name == "allows"
                                    {
                                        allows.extend(tags.iter().map(|t| t.name.clone()));
                                    }
                                }
                                let sink_label = if target.is_empty() {
                                    name.name.clone()
                                } else {
                                    format!("{}({target})", name.name)
                                };
                                edges.push((
                                    format!("{mod_name}.{}", f.name.name),
                                    sink_label.clone(),
                                    if allows.is_empty() {
                                        "public".to_string()
                                    } else {
                                        format!("allows:[{}]", allows.join(","))
                                    },
                                ));
                                sinks.push((sink_label, allows));
                            } else if name.name == "Table"
                                && let Some(TypeArg::Type(inner)) = args.first()
                                && let TypeKind::Named { name: sname, .. } = &inner.kind
                            {
                                edges.push((
                                    sname.name.clone(),
                                    format!("{mod_name}.{}", f.name.name),
                                    "table_input".to_string(),
                                ));
                            }
                        }
                    }
                    functions.push(FnIndexEntry {
                        file: path_str.clone(),
                        module: mod_name.clone(),
                        name: f.name.name.clone(),
                        params,
                        sinks,
                    });
                }
                _ => {}
            }
        }
    }

    Ok(CodebaseIndex {
        files,
        schemas,
        functions,
        edges,
    })
}

/// Render [`CodebaseIndex`] as Mermaid, HTML, JSON, or OpenLineage 1.0 JSON.
#[must_use]
pub fn render_lineage(index: &CodebaseIndex, fmt: LineageFormat) -> String {
    match fmt {
        LineageFormat::Mermaid => {
            let mut out = String::from("graph LR\n");
            for s in &index.schemas {
                let sens: Vec<String> = s
                    .fields
                    .iter()
                    .filter(|(_, tags)| !tags.is_empty())
                    .map(|(f, tags)| format!("{f}[{}]", tags.join(",")))
                    .collect();
                let label = if sens.is_empty() {
                    format!("schema {}", s.name)
                } else {
                    format!("schema {} ({})", s.name, sens.join(", "))
                };
                let _ = writeln!(out, "  {}[\"{}\"]", mermaid_id(&s.name), label);
            }
            for (src, dst, label) in &index.edges {
                let _ = writeln!(
                    out,
                    "  {} -->|\"{}\"| {}",
                    mermaid_id(src),
                    label,
                    mermaid_id(dst)
                );
            }
            out
        }
        LineageFormat::Html => {
            let mmd = render_lineage(index, LineageFormat::Mermaid);
            format!(
                "<!doctype html><html><head><meta charset=\"utf-8\"><title>Dana Lineage</title></head><body><h1>Dana Column &amp; Sensitivity Lineage</h1><pre>{}</pre></body></html>\n",
                crate::viz::xml_escape(&mmd)
            )
        }
        LineageFormat::Json => render_index_json(index),
        LineageFormat::OpenLineage => {
            let inputs: Vec<JsonValue> = index
                .schemas
                .iter()
                .map(|s| {
                    let fields: Vec<JsonValue> = s
                        .fields
                        .iter()
                        .map(|(fname, tags)| {
                            JsonValue::Object(vec![
                                ("name".to_string(), JsonValue::Str(fname.clone())),
                                (
                                    "tags".to_string(),
                                    JsonValue::Array(
                                        tags.iter().cloned().map(JsonValue::Str).collect(),
                                    ),
                                ),
                            ])
                        })
                        .collect();
                    JsonValue::Object(vec![
                        ("namespace".to_string(), JsonValue::Str("dana".to_string())),
                        ("name".to_string(), JsonValue::Str(s.name.clone())),
                        (
                            "facets".to_string(),
                            JsonValue::Object(vec![(
                                "schema".to_string(),
                                JsonValue::Object(vec![(
                                    "fields".to_string(),
                                    JsonValue::Array(fields),
                                )]),
                            )]),
                        ),
                    ])
                })
                .collect();
            let obj = JsonValue::Object(vec![
                (
                    "eventType".to_string(),
                    JsonValue::Str("COMPLETE".to_string()),
                ),
                (
                    "schemaURL".to_string(),
                    JsonValue::Str(
                        "https://openlineage.io/spec/1-0-5/OpenLineage.json".to_string(),
                    ),
                ),
                ("inputs".to_string(), JsonValue::Array(inputs)),
            ]);
            format!("{}\n", to_json_compact(&obj))
        }
    }
}

/// Render [`CodebaseIndex`] as a zero-LLM structured JSON symbol/schema/relation index.
#[must_use]
pub fn render_index_json(index: &CodebaseIndex) -> String {
    let schemas: Vec<JsonValue> = index
        .schemas
        .iter()
        .map(|s| {
            let fields: Vec<JsonValue> = s
                .fields
                .iter()
                .map(|(n, tags)| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::Str(n.clone())),
                        (
                            "tags".to_string(),
                            JsonValue::Array(tags.iter().cloned().map(JsonValue::Str).collect()),
                        ),
                    ])
                })
                .collect();
            let keys: Vec<JsonValue> = s
                .keys
                .iter()
                .map(|k| JsonValue::Array(k.iter().cloned().map(JsonValue::Str).collect()))
                .collect();
            let relations: Vec<JsonValue> = s
                .relations
                .iter()
                .map(|(kind, name, target, on_col)| {
                    JsonValue::Object(vec![
                        ("kind".to_string(), JsonValue::Str(kind.clone())),
                        ("name".to_string(), JsonValue::Str(name.clone())),
                        ("target".to_string(), JsonValue::Str(target.clone())),
                        ("on".to_string(), JsonValue::Str(on_col.clone())),
                    ])
                })
                .collect();
            JsonValue::Object(vec![
                ("file".to_string(), JsonValue::Str(s.file.clone())),
                ("module".to_string(), JsonValue::Str(s.module.clone())),
                ("name".to_string(), JsonValue::Str(s.name.clone())),
                ("fields".to_string(), JsonValue::Array(fields)),
                ("keys".to_string(), JsonValue::Array(keys)),
                ("relations".to_string(), JsonValue::Array(relations)),
            ])
        })
        .collect();
    let functions: Vec<JsonValue> = index
        .functions
        .iter()
        .map(|f| {
            JsonValue::Object(vec![
                ("file".to_string(), JsonValue::Str(f.file.clone())),
                ("module".to_string(), JsonValue::Str(f.module.clone())),
                ("name".to_string(), JsonValue::Str(f.name.clone())),
                (
                    "params".to_string(),
                    JsonValue::Array(f.params.iter().cloned().map(JsonValue::Str).collect()),
                ),
            ])
        })
        .collect();
    let edges: Vec<JsonValue> = index
        .edges
        .iter()
        .map(|(from, to, label)| {
            JsonValue::Object(vec![
                ("from".to_string(), JsonValue::Str(from.clone())),
                ("to".to_string(), JsonValue::Str(to.clone())),
                ("label".to_string(), JsonValue::Str(label.clone())),
            ])
        })
        .collect();
    let obj = JsonValue::Object(vec![
        (
            "files".to_string(),
            JsonValue::Array(index.files.iter().cloned().map(JsonValue::Str).collect()),
        ),
        ("schemas".to_string(), JsonValue::Array(schemas)),
        ("functions".to_string(), JsonValue::Array(functions)),
        ("edges".to_string(), JsonValue::Array(edges)),
    ]);
    format!("{}\n", to_json_compact(&obj))
}

fn mermaid_id(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// Sync a MoDB `/describe` HTTP endpoint into a [`crate::db::schema_lock::LockedDb`] snapshot,
/// preserving sensitivity tags reported by MoDB.
///
/// # Errors
/// Returns an error string on HTTP fetch or JSON parse failure.
pub fn fetch_modb_locked_db(
    db_name: &str,
    base_url: &str,
) -> Result<crate::db::schema_lock::LockedDb, String> {
    let trimmed = base_url.trim_end_matches('/');
    let url = if trimmed.ends_with("/describe") {
        trimmed.to_string()
    } else {
        format!("{trimmed}/describe")
    };
    let rest = url.strip_prefix("http://").ok_or_else(|| {
        "dana schema-sync --modb expects `http://<host>:<port>[/describe]`".to_string()
    })?;
    let (host_port, req_path) = match rest.split_once('/') {
        Some((hp, p)) => (hp, format!("/{p}")),
        None => (rest, "/describe".to_string()),
    };
    let mut stream = std::net::TcpStream::connect(host_port)
        .map_err(|e| format!("cannot connect to MoDB `{host_port}`: {e}"))?;
    use std::io::{Read as _, Write as _};
    write!(
        stream,
        "GET {req_path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n\r\n"
    )
    .map_err(|e| e.to_string())?;
    stream.flush().map_err(|e| e.to_string())?;
    let mut raw = String::new();
    stream.read_to_string(&mut raw).map_err(|e| e.to_string())?;
    let body = raw
        .split_once("\r\n\r\n")
        .map_or(raw.as_str(), |(_, b)| b)
        .trim();
    let parsed = crate::formats::json::parse_json(body)
        .map_err(|e| format!("invalid MoDB /describe JSON: {e}"))?;
    let mut tables = Vec::new();
    let tbl_arr = parsed
        .get("tables")
        .and_then(|v| match v {
            JsonValue::Array(a) => Some(a.as_slice()),
            _ => None,
        })
        .unwrap_or(&[]);
    for t in tbl_arr {
        let Some(tname) = t.get("name").and_then(JsonValue::as_str) else {
            continue;
        };
        let mut cols = Vec::new();
        if let Some(JsonValue::Array(carr)) = t.get("columns") {
            for c in carr {
                let Some(cname) = c.get("name").and_then(JsonValue::as_str) else {
                    continue;
                };
                let cty = c
                    .get("type")
                    .and_then(JsonValue::as_str)
                    .map_or(crate::core::syntax::ScalarTy::Text, map_modb_ty);
                let nullable = matches!(c.get("nullable"), Some(JsonValue::Bool(true)));
                let mut tags = crate::core::syntax::TagSet::empty();
                if let Some(JsonValue::Array(tarr)) = c.get("tags") {
                    for tv in tarr {
                        if let Some(ts) = tv.as_str() {
                            tags = tags.union(&crate::core::syntax::TagSet::singleton(ts));
                        }
                    }
                }
                let pk = matches!(c.get("primary_key"), Some(JsonValue::Bool(true)));
                cols.push(crate::db::schema_lock::LockedCol {
                    name: cname.to_string(),
                    ty: cty,
                    nullable,
                    pk,
                    tags,
                });
            }
        }
        tables.push(crate::db::schema_lock::LockedTable {
            name: tname.to_string(),
            cols,
        });
    }
    let _ = Path::new(base_url);
    Ok(crate::db::schema_lock::LockedDb {
        name: db_name.to_string(),
        dialect: crate::db::SqlDialect::Sqlite,
        tables,
    })
}

fn map_modb_ty(raw: &str) -> crate::core::syntax::ScalarTy {
    match raw.to_ascii_lowercase().as_str() {
        "int" | "integer" | "bigint" => crate::core::syntax::ScalarTy::Int,
        "float" | "double" | "real" => crate::core::syntax::ScalarTy::Float,
        "decimal" | "numeric" => crate::core::syntax::ScalarTy::Decimal,
        "bool" | "boolean" => crate::core::syntax::ScalarTy::Bool,
        "date" => crate::core::syntax::ScalarTy::Date,
        "timestamp" | "datetime" => crate::core::syntax::ScalarTy::Timestamp,
        "bytes" | "blob" => crate::core::syntax::ScalarTy::Bytes,
        _ => crate::core::syntax::ScalarTy::Text,
    }
}
