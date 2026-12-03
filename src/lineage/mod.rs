//! Multi-file typed column-level lineage, sensitivity-flow graph (`dana lineage`),
//! loopback-confined MoDB schema sync, and zero-LLM codebase symbol/schema/policy index
//! (`dana index --json`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::base::{FileId, SourceMap};
use crate::check::{CheckedProgram, check_resolved_with_lock, parse_policy, resolve_module_in_dir};
use crate::core::syntax::{Policy, ScalarTy, TagSet};
use crate::db::schema_lock::{SchemaLockFile, discover_schema_lock, load_schema_lock};
use crate::formats::crypto::{sha256, to_hex_lower};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::time::format_iso_timestamp;
use crate::net::https::HttpsClientConfig;
use crate::net::local_http::{local_http_request_bytes, parse_loopback_authority};
use crate::syntax::{Module, SchemaRelKind, TopItem, TypeArg, TypeKind, parse_module};

mod walk;

const MODB_TIMEOUT_SECS: u64 = 5;
const MAX_MODB_RESPONSE_BYTES: usize = 4 * 1024 * 1024;
const PRODUCER_URI: &str = "https://github.com/robertguss/dana";
const OL_SCHEMA_URL: &str = "https://openlineage.io/spec/1-0-5/OpenLineage.json";
const OL_SCHEMA_FACET_URL: &str =
    "https://openlineage.io/spec/facets/1-0-0/SchemaDatasetFacet.json";
const OL_COL_LINEAGE_FACET_URL: &str =
    "https://openlineage.io/spec/facets/1-2-0/ColumnLineageDatasetFacet.json";
const OL_JOB_DOC_FACET_URL: &str =
    "https://openlineage.io/spec/facets/1-1-0/DocumentationJobFacet.json";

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

/// One column-level dependency reconstructed from compiler-checked IR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnLineageEdge {
    pub from_dataset: String,
    pub from_col: String,
    pub to_dataset: String,
    pub to_col: String,
    pub source_tags: Vec<String>,
    pub sink_tags: Vec<String>,
    pub transform: String,
    pub masked: bool,
}

#[derive(Clone, Debug)]
pub struct CodebaseIndex {
    pub files: Vec<String>,
    pub schemas: Vec<SchemaIndexEntry>,
    pub functions: Vec<FnIndexEntry>,
    pub edges: Vec<(String, String, String)>,
    pub column_lineage: Vec<ColumnLineageEdge>,
    /// Files or checked functions whose full lineage could not be established.
    pub incomplete: BTreeSet<String>,
    inputs: DatasetFields,
    outputs: DatasetFields,
}

/// Build a multi-file symbol index and walk compiler-checked IR for column-level provenance.
/// Files or functions that could not be fully analyzed are listed in [`CodebaseIndex::incomplete`].
///
/// # Errors
/// Returns an error string if a file cannot be read.
pub fn build_codebase_index(paths: &[PathBuf]) -> Result<CodebaseIndex, String> {
    let mut files = Vec::new();
    let mut schemas = Vec::new();
    let mut functions = Vec::new();
    let mut edges = Vec::new();
    let mut column_lineage = Vec::new();
    let mut incomplete = BTreeSet::new();
    let mut inputs = DatasetFields::new();
    let mut outputs = DatasetFields::new();

    for path in paths {
        let src = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let path_str = path.display().to_string();
        files.push(path_str.clone());
        let mut sm = SourceMap::new();
        let fid = sm.add_file(path_str.clone(), src.clone());
        let Ok(parsed) = parse_module(fid, &src) else {
            incomplete.insert(format!("{path_str}: parsing failed"));
            continue;
        };
        let mod_name = parsed
            .header
            .path
            .iter()
            .map(|seg| seg.name.as_str())
            .collect::<Vec<_>>()
            .join(".");

        let mut root_functions = Vec::new();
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
                            schema_id(&mod_name, &s.name.name),
                            schema_id(&mod_name, &r.target_schema.name),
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
                    root_functions.push(f.name.name.clone());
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
                                    schema_id(&mod_name, &sname.name),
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

        match try_check_for_lineage(path, fid, parsed, &mut sm) {
            Ok((checked, symbol_names)) => walk::extract(
                &root_functions,
                &checked,
                &symbol_names,
                &mut walk::Graph {
                    edges: &mut edges,
                    columns: &mut column_lineage,
                    inputs: &mut inputs,
                    outputs: &mut outputs,
                    incomplete: &mut incomplete,
                },
            ),
            Err(reason) => {
                incomplete.insert(format!("{path_str}: {reason}"));
            }
        }
    }

    Ok(CodebaseIndex {
        files,
        schemas,
        functions,
        edges,
        column_lineage,
        incomplete,
        inputs,
        outputs,
    })
}

type DatasetFields = BTreeMap<String, BTreeMap<String, Vec<String>>>;

fn try_check_for_lineage(
    path: &Path,
    fid: FileId,
    parsed: Module,
    sm: &mut SourceMap,
) -> Result<(CheckedProgram, HashMap<String, String>), &'static str> {
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    // Resolve a bare filename the same way as `./filename.dana`, including ancestor policy/lock.
    let dir = fs::canonicalize(dir).map_err(|_| "cannot resolve source directory")?;
    let (policy, lock) = discover_policy_and_lock(&dir)?;
    let resolved = resolve_module_in_dir(fid, parsed, Some(&dir), policy, sm)
        .map_err(|_| "module resolution failed")?;
    let checked = check_resolved_with_lock(&resolved, sm, lock.as_ref())
        .map_err(|_| "type checking failed")?;
    let mut symbols = HashMap::new();
    for (index, module) in resolved.modules.iter().enumerate() {
        for item in &module.module.items {
            if let TopItem::Fn(fun) = item {
                let name = &fun.name.name;
                let lowered = if index == 0 {
                    name.clone()
                } else {
                    format!("{}__{name}", module.full_name.replace('.', "__"))
                };
                symbols.insert(lowered, format!("{}.{name}", module.full_name));
            }
        }
    }
    Ok((checked, symbols))
}

fn discover_policy_and_lock(
    dir: &Path,
) -> Result<(Option<Policy>, Option<SchemaLockFile>), &'static str> {
    let lock = discover_schema_lock(dir)
        .map_err(|_| "schema.lock discovery failed")?
        .map(|path| load_schema_lock(&path))
        .transpose()
        .map_err(|_| "schema.lock loading failed")?;
    let mut sm = SourceMap::new();
    for parent in dir.ancestors() {
        let path = parent.join("dana.policy");
        match fs::read_to_string(&path) {
            Ok(src) => {
                let fid = sm.add_file(path.display().to_string(), src.clone());
                let policy = parse_policy(fid, &src).map_err(|_| "policy parsing failed")?;
                return Ok((Some(policy), lock));
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(_) => return Err("policy loading failed"),
        }
        if parent.join(".git").exists() {
            break;
        }
    }
    Ok((None, lock))
}

fn merge_tag_vecs(a: &[String], b: &[String]) -> Vec<String> {
    let mut set: BTreeSet<String> = a.iter().cloned().collect();
    set.extend(b.iter().cloned());
    set.into_iter().collect()
}

fn push_unique_edge(
    edges: &mut Vec<(String, String, String)>,
    src: String,
    dst: String,
    lbl: String,
) {
    let tuple = (src, dst, lbl);
    if !edges.contains(&tuple) {
        edges.push(tuple);
    }
}

/// Render [`CodebaseIndex`] as Mermaid, standalone HTML5 + inline SVG DAG, JSON, or OpenLineage 1.0 JSON.
#[must_use]
pub fn render_lineage(index: &CodebaseIndex, fmt: LineageFormat) -> String {
    match fmt {
        LineageFormat::Mermaid => {
            let mut out = String::from("graph LR\n");
            let mut nodes = BTreeMap::new();
            for (src, dst, _) in &index.edges {
                nodes.entry(src.clone()).or_insert_with(|| src.clone());
                nodes.entry(dst.clone()).or_insert_with(|| dst.clone());
            }
            for ds in index.inputs.keys().chain(index.outputs.keys()) {
                nodes.entry(ds.clone()).or_insert_with(|| ds.clone());
            }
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
                nodes.insert(schema_id(&s.module, &s.name), label);
            }
            for (node, label) in nodes {
                let _ = writeln!(
                    out,
                    "  {}[\"{}\"]",
                    mermaid_id(&node),
                    mermaid_label(&label)
                );
            }
            for ((src, dst), label) in combined_edges(index) {
                let _ = writeln!(
                    out,
                    "  {} -->|\"{}\"| {}",
                    mermaid_id(src),
                    mermaid_label(&label),
                    mermaid_id(dst)
                );
            }
            for gap in &index.incomplete {
                let _ = writeln!(out, "  %% Incomplete: {}", gap.replace(['\n', '\r'], " "));
            }
            out
        }
        LineageFormat::Html => render_lineage_html_svg(index),
        LineageFormat::Json => render_index_json(index),
        LineageFormat::OpenLineage => render_openlineage_json(index),
    }
}

fn render_lineage_html_svg(index: &CodebaseIndex) -> String {
    let mut sensitive = HashSet::<&str>::new();
    for (dataset, fields) in index.inputs.iter().chain(&index.outputs) {
        if fields.values().any(|tags| !tags.is_empty()) {
            sensitive.insert(dataset.as_str());
        }
    }
    for edge in &index.column_lineage {
        if !edge.source_tags.is_empty() {
            sensitive.insert(&edge.from_dataset);
        }
        if !edge.sink_tags.is_empty() {
            sensitive.insert(&edge.to_dataset);
        }
    }
    for (_, dst, label) in &index.edges {
        if label.starts_with("allows:[") {
            sensitive.insert(dst);
        }
    }
    let mut left_nodes = Vec::new();
    let mut mid_nodes = Vec::new();
    let mut right_nodes = Vec::new();
    let mut seen_nodes = HashSet::new();
    for s in &index.schemas {
        let name = schema_id(&s.module, &s.name);
        if seen_nodes.insert(name.clone()) {
            left_nodes.push((
                name,
                s.fields.iter().any(|(_, tags)| !tags.is_empty()),
                format!("schema ({} cols)", s.fields.len()),
            ));
        }
    }
    for f in &index.functions {
        let fq = if f.module.is_empty() {
            f.name.clone()
        } else {
            format!("{}.{}", f.module, f.name)
        };
        if seen_nodes.insert(fq.clone()) {
            mid_nodes.push((
                fq.clone(),
                sensitive.contains(fq.as_str()),
                "function".to_string(),
            ));
        }
    }
    for ds in index
        .inputs
        .keys()
        .chain(index.column_lineage.iter().map(|e| &e.from_dataset))
    {
        if seen_nodes.insert(ds.clone()) {
            left_nodes.push((
                ds.clone(),
                sensitive.contains(ds.as_str()),
                "source".to_string(),
            ));
        }
    }
    for ds in index
        .outputs
        .keys()
        .chain(index.edges.iter().map(|(_, dst, _)| dst))
    {
        if seen_nodes.insert(ds.clone()) {
            let sens = sensitive.contains(ds.as_str());
            let sub = if sens { "sensitive sink" } else { "sink" };
            right_nodes.push((ds.clone(), sens, sub.to_string()));
        }
    }
    for (src, _, _) in &index.edges {
        if seen_nodes.insert(src.clone()) {
            left_nodes.push((
                src.clone(),
                sensitive.contains(src.as_str()),
                "source".to_string(),
            ));
        }
    }

    let max_rows = left_nodes
        .len()
        .max(mid_nodes.len())
        .max(right_nodes.len())
        .max(1);
    let svg_h = (max_rows * 76 + 64).max(180);
    let svg_w = 900usize;
    let mut coords: HashMap<String, (usize, usize)> = HashMap::new();
    let mut svg = format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {svg_w} {svg_h}\" width=\"100%\" style=\"max-width:920px;background:#0f172a;border-radius:10px;border:1px solid #334155\">\n\
         <defs><marker id=\"dana-arrow\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"#94a3b8\"/></marker></defs>\n"
    );

    let columns = [
        (24usize, &left_nodes),
        (330usize, &mid_nodes),
        (636usize, &right_nodes),
    ];
    for (x, nodes) in columns {
        for (idx, (label, is_sens, sub)) in nodes.iter().enumerate() {
            let y = 32 + idx * 72;
            coords.insert(label.clone(), (x, y));
            let fill = if *is_sens { "#451a03" } else { "#1e293b" };
            let stroke = if *is_sens { "#f59e0b" } else { "#38bdf8" };
            let badge = if *is_sens { "#fbbf24" } else { "#cbd5e1" };
            let short = crate::viz::xml_escape(label);
            let sub_esc = crate::viz::xml_escape(sub);
            let _ = writeln!(
                svg,
                "<rect x=\"{x}\" y=\"{y}\" width=\"236\" height=\"50\" rx=\"8\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"1.5\"/>\n\
                 <text x=\"{}\" y=\"{}\" fill=\"{badge}\" font-family=\"monospace\" font-size=\"12\" font-weight=\"600\">{short}</text>\n\
                 <text x=\"{}\" y=\"{}\" fill=\"#94a3b8\" font-family=\"sans-serif\" font-size=\"11\">{sub_esc}</text>",
                x + 12,
                y + 21,
                x + 12,
                y + 39
            );
        }
    }

    for ((src, dst), label) in combined_edges(index) {
        if let (Some(&(sx, sy)), Some(&(dx, dy))) = (coords.get(src), coords.get(dst)) {
            let y1 = sy + 25;
            let y2 = dy + 25;
            let (path, label_x, label_y) = if src == dst {
                let x = sx + 236;
                (format!("M {x} {y1} c 45 0, 45 -44, 0 -15"), x + 33, sy)
            } else {
                let (x1, x2) = if sx <= dx {
                    (sx + 236, dx)
                } else {
                    (sx, dx + 236)
                };
                let mid = (x1 + x2) / 2;
                (
                    format!("M {x1} {y1} C {mid} {y1}, {mid} {y2}, {x2} {y2}"),
                    mid,
                    (y1 + y2) / 2 - 4,
                )
            };
            let escaped = crate::viz::xml_escape(&label);
            let _ = writeln!(
                svg,
                "<path d=\"{path}\" fill=\"none\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#dana-arrow)\"/>\n\
                 <text x=\"{label_x}\" y=\"{label_y}\" fill=\"#cbd5e1\" font-family=\"monospace\" font-size=\"10\" text-anchor=\"middle\">{escaped}</text>"
            );
        }
    }
    svg.push_str("</svg>");

    let mut rows_html = String::new();
    for c in &index.column_lineage {
        let src_tags = if c.source_tags.is_empty() {
            "public".to_string()
        } else {
            c.source_tags.join(", ")
        };
        let sink_tags = if c.sink_tags.is_empty() {
            "public".to_string()
        } else {
            c.sink_tags.join(", ")
        };
        let _ = writeln!(
            rows_html,
            "<tr><td><code>{}.{}</code></td><td>{}</td><td>{}</td><td><code>{}.{}</code></td><td>{}</td></tr>",
            crate::viz::xml_escape(&c.from_dataset),
            crate::viz::xml_escape(&c.from_col),
            crate::viz::xml_escape(&src_tags),
            crate::viz::xml_escape(&c.transform),
            crate::viz::xml_escape(&c.to_dataset),
            crate::viz::xml_escape(&c.to_col),
            crate::viz::xml_escape(&sink_tags),
        );
    }

    let incomplete = if index.incomplete.is_empty() {
        String::new()
    } else {
        let mut summary = String::from("<p>Incomplete checked lineage:</p><ul>");
        for gap in &index.incomplete {
            let _ = write!(summary, "<li>{}</li>", crate::viz::xml_escape(gap));
        }
        summary.push_str("</ul>");
        summary
    };
    format!(
        "<!doctype html><html><head><meta charset=\"utf-8\"><title>Dana Column &amp; Sensitivity Lineage</title>\
         <style>body{{font-family:system-ui,sans-serif;background:#020617;color:#e2e8f0;margin:24px}}\
         table{{border-collapse:collapse;margin-top:18px;width:100%;max-width:920px;font-size:13px}}\
         th,td{{border:1px solid #334155;padding:6px 10px;text-align:left}}th{{background:#0f172a}}</style>\
         </head><body><h1>Dana Column &amp; Sensitivity Lineage</h1>{incomplete}{svg}\
         <table><thead><tr><th>Source Column</th><th>Source Tags</th><th>Transform</th><th>Sink Column</th><th>Sink Tags</th></tr></thead>\
         <tbody>{rows_html}</tbody></table></body></html>\n"
    )
}

fn obj(fields: impl IntoIterator<Item = (&'static str, JsonValue)>) -> JsonValue {
    JsonValue::Object(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

fn string(value: &str) -> JsonValue {
    JsonValue::Str(value.to_string())
}

fn facet(schema: &str, fields: JsonValue) -> JsonValue {
    obj([
        ("_producer", string(PRODUCER_URI)),
        ("_schemaURL", string(schema)),
        ("fields", fields),
    ])
}

fn schema_facet(fields: &BTreeMap<String, Vec<String>>) -> JsonValue {
    // Do not invent field types when the provenance schema has no type metadata.
    facet(
        OL_SCHEMA_FACET_URL,
        JsonValue::Array(
            fields
                .keys()
                .map(|name| obj([("name", string(name))]))
                .collect(),
        ),
    )
}

fn ol_dataset(name: &str, facets: JsonValue) -> JsonValue {
    obj([
        ("namespace", string("dana")),
        ("name", string(name)),
        ("facets", facets),
    ])
}

fn ol_transformation(edge: &ColumnLineageEdge) -> JsonValue {
    let (ty, subtype) = match edge.transform.as_str() {
        "DIRECT" => ("DIRECT", "IDENTITY"),
        "AGGREGATION" => ("DIRECT", "AGGREGATION"),
        "FILTER" | "SORT" | "GROUP_BY" | "JOIN" | "WINDOW" | "CONDITIONAL" => {
            ("INDIRECT", edge.transform.as_str())
        }
        _ => ("DIRECT", "TRANSFORMATION"),
    };
    obj([
        ("type", string(ty)),
        ("subtype", string(subtype)),
        ("description", string(&format!("Dana {}", edge.transform))),
        ("masking", JsonValue::Bool(edge.masked)),
    ])
}

fn ol_run_id(now: i64) -> String {
    static SEQUENCE: AtomicU64 = AtomicU64::new(0);
    let mut bytes = [0u8; 16];
    if crate::ffi::crypto::os_random_bytes(&mut bytes).is_err() {
        let count = SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let seed = format!("{}:{now}:{count}", std::process::id());
        bytes.copy_from_slice(&sha256(seed.as_bytes())[..16]);
    }
    bytes[6] = 0x40 | (bytes[6] & 0x0f);
    bytes[8] = 0x80 | (bytes[8] & 0x3f);
    let hex = to_hex_lower(&bytes);
    format!(
        "{}-{}-{}-{}-{}",
        &hex[..8],
        &hex[8..12],
        &hex[12..16],
        &hex[16..20],
        &hex[20..]
    )
}

fn render_openlineage_json(index: &CodebaseIndex) -> String {
    let mut inputs = index.inputs.clone();
    let mut by_sink = BTreeMap::<_, BTreeMap<_, BTreeMap<_, Vec<_>>>>::new();
    for edge in &index.column_lineage {
        let tags = inputs
            .entry(edge.from_dataset.clone())
            .or_default()
            .entry(edge.from_col.clone())
            .or_default();
        *tags = merge_tag_vecs(tags, &edge.source_tags);
        by_sink
            .entry(edge.to_dataset.as_str())
            .or_default()
            .entry(edge.to_col.as_str())
            .or_default()
            .entry((edge.from_dataset.as_str(), edge.from_col.as_str()))
            .or_default()
            .push(edge);
    }
    let inputs = inputs
        .iter()
        .map(|(ds, fields)| ol_dataset(ds, obj([("schema", schema_facet(fields))])))
        .collect();

    let outputs = index
        .outputs
        .iter()
        .map(|(ds, fields)| {
            let col_fields = fields
                .keys()
                .map(|field| {
                    let input_fields = by_sink
                        .get(ds.as_str())
                        .and_then(|cols| cols.get(field.as_str()))
                        .into_iter()
                        .flatten()
                        .map(|((ds, col), edges)| {
                            let mut transformations = Vec::new();
                            for edge in edges {
                                let step = ol_transformation(edge);
                                if !transformations.contains(&step) {
                                    transformations.push(step);
                                }
                            }
                            obj([
                                ("namespace", string("dana")),
                                ("name", string(ds)),
                                ("field", string(col)),
                                ("transformations", JsonValue::Array(transformations)),
                            ])
                        })
                        .collect();
                    (
                        field.clone(),
                        obj([("inputFields", JsonValue::Array(input_fields))]),
                    )
                })
                .collect();
            ol_dataset(
                ds,
                obj([
                    ("schema", schema_facet(fields)),
                    (
                        "columnLineage",
                        facet(OL_COL_LINEAGE_FACET_URL, JsonValue::Object(col_fields)),
                    ),
                ]),
            )
        })
        .collect();

    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| i64::try_from(d.as_micros()).unwrap_or(i64::MAX));
    let description = if index.incomplete.is_empty() {
        "Static Dana lineage analysis, not a data pipeline execution.".to_string()
    } else {
        format!(
            "Partial static Dana lineage analysis: {} unresolved entries. See the local JSON lineage report for details.",
            index.incomplete.len()
        )
    };
    let event = obj([
        ("eventType", string("COMPLETE")),
        ("eventTime", string(&format_iso_timestamp(now))),
        ("producer", string(PRODUCER_URI)),
        ("schemaURL", string(OL_SCHEMA_URL)),
        ("run", obj([("runId", string(&ol_run_id(now)))])),
        (
            "job",
            obj([
                ("namespace", string("dana")),
                ("name", string("codebase-index")),
                (
                    "facets",
                    obj([(
                        "documentation",
                        obj([
                            ("_producer", string(PRODUCER_URI)),
                            ("_schemaURL", string(OL_JOB_DOC_FACET_URL)),
                            ("description", string(&description)),
                        ]),
                    )]),
                ),
            ]),
        ),
        ("inputs", JsonValue::Array(inputs)),
        ("outputs", JsonValue::Array(outputs)),
    ]);
    format!("{}\n", to_json_compact(&event))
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
    let column_lineage: Vec<JsonValue> = index
        .column_lineage
        .iter()
        .map(|c| {
            JsonValue::Object(vec![
                (
                    "from_dataset".to_string(),
                    JsonValue::Str(c.from_dataset.clone()),
                ),
                ("from_col".to_string(), JsonValue::Str(c.from_col.clone())),
                (
                    "to_dataset".to_string(),
                    JsonValue::Str(c.to_dataset.clone()),
                ),
                ("to_col".to_string(), JsonValue::Str(c.to_col.clone())),
                (
                    "source_tags".to_string(),
                    JsonValue::Array(c.source_tags.iter().cloned().map(JsonValue::Str).collect()),
                ),
                (
                    "sink_tags".to_string(),
                    JsonValue::Array(c.sink_tags.iter().cloned().map(JsonValue::Str).collect()),
                ),
                ("transform".to_string(), JsonValue::Str(c.transform.clone())),
                ("masked".to_string(), JsonValue::Bool(c.masked)),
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
        (
            "lineage_complete".to_string(),
            JsonValue::Bool(index.incomplete.is_empty()),
        ),
        (
            "lineage_gaps".to_string(),
            JsonValue::Array(
                index
                    .incomplete
                    .iter()
                    .cloned()
                    .map(JsonValue::Str)
                    .collect(),
            ),
        ),
        (
            "column_lineage".to_string(),
            JsonValue::Array(column_lineage),
        ),
    ]);
    format!("{}\n", to_json_compact(&obj))
}

fn combined_edges(index: &CodebaseIndex) -> BTreeMap<(&str, &str), String> {
    let mut grouped = BTreeMap::<_, BTreeSet<_>>::new();
    for (src, dst, label) in &index.edges {
        grouped
            .entry((src.as_str(), dst.as_str()))
            .or_default()
            .insert(label.as_str());
    }
    grouped
        .into_iter()
        .map(|(pair, labels)| (pair, labels.into_iter().collect::<Vec<_>>().join("; ")))
        .collect()
}

fn schema_id(module: &str, name: &str) -> String {
    if module.is_empty() {
        format!("schema:{name}")
    } else {
        format!("schema:{module}.{name}")
    }
}

fn mermaid_id(raw: &str) -> String {
    format!("n_{}", to_hex_lower(raw.as_bytes()))
}

fn mermaid_label(raw: &str) -> String {
    raw.replace('#', "#35;")
        .replace('"', "#quot;")
        .replace(['\r', '\n'], " ")
        .replace('<', "#60;")
        .replace('>', "#62;")
        .replace('|', "#124;")
}

/// Sync a local MoDB `/describe` HTTP endpoint (confined to loopback with timeouts) into a
/// [`crate::db::schema_lock::LockedDb`] snapshot, preserving sensitivity tags reported by MoDB.
///
/// # Errors
/// Returns an error string if the target host is non-loopback, on HTTP fetch timeout/failure, or on JSON parse failure.
pub fn fetch_modb_locked_db(
    db_name: &str,
    base_url: &str,
) -> Result<crate::db::schema_lock::LockedDb, String> {
    let rest = base_url
        .trim_end_matches('/')
        .strip_prefix("http://")
        .ok_or_else(|| {
            "dana schema-sync --modb expects `http://<loopback-host>:<port>[/describe]`".to_string()
        })?;
    if rest.contains(['?', '#']) {
        return Err("dana schema-sync --modb does not accept URL queries or fragments".to_string());
    }
    let (host_port, path) = rest.split_once('/').unwrap_or((rest, ""));
    let path = match path {
        "" => "/describe".to_string(),
        value if value == "describe" || value.ends_with("/describe") => format!("/{value}"),
        value => format!("/{value}/describe"),
    };
    let authority = parse_loopback_authority(host_port).map_err(|e| e.to_string())?;
    let cfg = HttpsClientConfig {
        ca_cert_path: None,
        timeout_secs: MODB_TIMEOUT_SECS,
        max_response_bytes: MAX_MODB_RESPONSE_BYTES,
    };
    let response = local_http_request_bytes("GET", &path, &authority, &[], None, &cfg)
        .map_err(|e| format!("MoDB /describe: {e}"))?;
    let body = std::str::from_utf8(&response.body)
        .map_err(|_| "MoDB /describe response is not UTF-8".to_string())?;
    let parsed = crate::formats::json::parse_json(body)
        .map_err(|e| format!("invalid MoDB /describe JSON: {e}"))?;
    let mut tables = Vec::new();
    let tbl_arr = parsed
        .get("tables")
        .and_then(|v| match v {
            JsonValue::Array(a) => Some(a.as_slice()),
            _ => None,
        })
        .ok_or_else(|| "MoDB /describe response has no `tables` array".to_string())?;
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
                    .map_or(ScalarTy::Text, map_modb_ty);
                let nullable = matches!(c.get("nullable"), Some(JsonValue::Bool(true)));
                let mut tags = TagSet::empty();
                if let Some(JsonValue::Array(tarr)) = c.get("tags") {
                    for tv in tarr {
                        if let Some(ts) = tv.as_str() {
                            tags = tags.union(&TagSet::singleton(ts));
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
    Ok(crate::db::schema_lock::LockedDb {
        name: db_name.to_string(),
        dialect: crate::db::SqlDialect::Sqlite,
        tables,
    })
}

fn map_modb_ty(raw: &str) -> ScalarTy {
    match raw.to_ascii_lowercase().as_str() {
        "int" | "integer" | "bigint" => ScalarTy::Int,
        "float" | "double" | "real" => ScalarTy::Float,
        "decimal" | "numeric" => ScalarTy::Decimal,
        "bool" | "boolean" => ScalarTy::Bool,
        "date" => ScalarTy::Date,
        "timestamp" | "datetime" => ScalarTy::Timestamp,
        "bytes" | "blob" => ScalarTy::Bytes,
        _ => ScalarTy::Text,
    }
}
