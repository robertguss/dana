#![forbid(unsafe_code)]

use crate::mcp::McpConfig;
use crate::mcp::firewall::{scrub_error, scrub_text};
use crate::mcp::rpc::{MAX_RPC_LINE_BYTES, truncate_ident};
use crate::mcp::worker::CompileTool;
use crate::runtime::explain::explain_bundle_json;
use crate::vm::fixtures::run_tests_bundle;
use dana_core::discover::catalog::{CatalogFilter, CatalogKind, lock_catalog_json};
use dana_core::discover::lineage::{LineageQuery, column_lineage_json};
use dana_core::discover::quarantine::quarantine_stub_json;
use dana_core::frontend::json::Json;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::{lock::SchemaLock, policy::Policy};
use std::collections::BTreeMap;

pub const ALLOWED_TOOLS: [&str; 7] = [
    "check",
    "explain",
    "test",
    "lock_catalog",
    "column_lineage",
    "quarantine_stub",
    "guide",
];
const MAX_MCP_PARAMS: usize = 256;
const MAX_MCP_PARAM_BYTES: usize = 1024 * 1024;
const GUIDE_REFERENCE: &str = include_str!("../../../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../../../docs/PRIVACY.md");

type RpcErr = (i64, String);

pub fn tool_definitions() -> Json {
    Json::Array(vec![
        tool_def(
            "check",
            "Resolve, type-check, grain-check, and policy-check a workspace .dana file against host-pinned policy and lock.",
            file_and_params_schema(),
        ),
        tool_def(
            "explain",
            "Return structured JSON ExplainReport with checked dependencies, labels, keys, releases, and SQL pushdown decisions without live values.",
            file_and_params_schema(),
        ),
        tool_def(
            "test",
            "Run isolated offline synthetic tests in a workspace .dana file with full synthetic assertion diffs.",
            file_and_params_schema(),
        ),
        tool_def(
            "lock_catalog",
            "List authorized schema.lock tables/files, access rights, column types/tags/keys, and policy constraints (unauthorized entries and tags are hidden).",
            lock_catalog_schema(),
        ),
        tool_def(
            "column_lineage",
            "Inspect static per-column tags, trust, grain risk, risk_cause, origins, upstream source_columns, and release/validation transforms.",
            column_lineage_schema(),
        ),
        tool_def(
            "quarantine_stub",
            "Generate deterministic zero-PII synthetic fake_file/fake_db fixtures (including constraint violations) and compliant src.bad quarantine handler stubs.",
            quarantine_stub_schema(),
        ),
        tool_def(
            "guide",
            "Return the embedded Dana v2 language reference and privacy specification.",
            empty_schema(),
        ),
    ])
}

pub fn call_tool(cfg: &McpConfig, name: &str, args: &Json) -> Result<Json, RpcErr> {
    match name {
        "check" => {
            let (file_rel, params) = parse_file_and_params_arg(args)?;
            run_compile_tool(cfg, CompileTool::Check, file_rel, &params, &BTreeMap::new())
        }
        "explain" => {
            let (file_rel, params) = parse_file_and_params_arg(args)?;
            run_compile_tool(
                cfg,
                CompileTool::Explain,
                file_rel,
                &params,
                &BTreeMap::new(),
            )
        }
        "test" => {
            let (file_rel, params) = parse_file_and_params_arg(args)?;
            run_compile_tool(cfg, CompileTool::Test, file_rel, &params, &BTreeMap::new())
        }
        "lock_catalog" => {
            let filter = parse_lock_catalog_args(args)?;
            let out = lock_catalog_json(&cfg.policy, cfg.lock.as_ref(), &filter);
            tool_result(cfg, Ok(out), true)
        }
        "column_lineage" => {
            let (file_rel, params, options) = parse_column_lineage_args(args)?;
            run_compile_tool(cfg, CompileTool::ColumnLineage, file_rel, &params, &options)
        }
        "quarantine_stub" => {
            let (file_rel, params, options) = parse_quarantine_stub_args(args)?;
            run_compile_tool(
                cfg,
                CompileTool::QuarantineStub,
                file_rel,
                &params,
                &options,
            )
        }
        "guide" => {
            parse_empty_args(args)?;
            let guide = format!("{GUIDE_REFERENCE}\n{GUIDE_PRIVACY}");
            tool_result(cfg, Ok(guide), true)
        }
        _ => Err((
            -32602,
            format!(
                "tool '{}' is not authorized on dana mcp",
                truncate_ident(name)
            ),
        )),
    }
}

fn run_compile_tool(
    cfg: &McpConfig,
    tool: CompileTool,
    file_rel: &str,
    params: &BTreeMap<String, String>,
    options: &BTreeMap<String, String>,
) -> Result<Json, RpcErr> {
    let bundle = match cfg.load_workspace_bundle(file_rel) {
        Ok((_, bundle)) => bundle,
        Err(err) => return tool_result(cfg, Err(err), true),
    };
    let result = if let Some(worker) = &cfg.worker {
        worker
            .run(tool, &bundle, params, options)
            .map_err(|err| (-32603, err.message().into()))?
    } else {
        compile_bundle(
            tool,
            &bundle,
            params,
            options,
            &cfg.policy,
            cfg.lock.as_ref(),
        )
    };
    tool_result(cfg, result, true)
}

pub(super) fn compile_bundle(
    tool: CompileTool,
    bundle: &SourceBundle,
    params: &BTreeMap<String, String>,
    options: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    match tool {
        CompileTool::Check => {
            let unit = check_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
            Ok(format!("ok (digest: {})", dana_core::ir::hex(&unit.digest)))
        }
        CompileTool::Explain => explain_bundle_json(bundle, params, policy, lock),
        CompileTool::Test => {
            let summary = run_tests_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
            Ok(format!("ok ({} passed)", summary.passed))
        }
        CompileTool::ColumnLineage => {
            let unit = check_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
            let plan = match options.get("plan") {
                Some(raw) => Some(
                    raw.parse::<usize>()
                        .map_err(|_| "invalid 'plan' index".to_owned())?,
                ),
                None => None,
            };
            let query = LineageQuery {
                sink: options.get("sink").cloned(),
                plan,
            };
            column_lineage_json(&unit, &query)
        }
        CompileTool::QuarantineStub => {
            let unit = check_bundle(bundle, params, policy, lock).map_err(|d| d.render())?;
            quarantine_stub_json(&unit, options.get("source").map(String::as_str))
        }
    }
}

fn tool_result(
    cfg: &McpConfig,
    res: Result<String, String>,
    preserve_newlines: bool,
) -> Result<Json, RpcErr> {
    let (text, is_error) = match res {
        Ok(ok) => (scrub_text(&ok, &cfg.firewall, preserve_newlines), false),
        Err(err) => (scrub_error(&err, &cfg.firewall), true),
    };
    if text.len() >= MAX_RPC_LINE_BYTES {
        return Err((-32603, "tool response exceeded its output limit".into()));
    }
    Ok(Json::Object(vec![
        (
            "content".into(),
            Json::Array(vec![Json::Object(vec![
                ("type".into(), Json::String("text".into())),
                ("text".into(), Json::String(text)),
            ])]),
        ),
        ("isError".into(), Json::Bool(is_error)),
    ]))
}

fn reject_unknown_keys(entries: &[(String, Json)], allowed: &[&str]) -> Result<(), RpcErr> {
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err((
                -32602,
                format!(
                    "unexpected argument '{}' (additionalProperties forbidden)",
                    truncate_ident(k)
                ),
            ));
        }
    }
    Ok(())
}

fn parse_optional_params(args: &Json) -> Result<BTreeMap<String, String>, RpcErr> {
    let mut params = BTreeMap::new();
    let Some(raw_params) = args.obj_get("params") else {
        return Ok(params);
    };
    let Json::Object(pairs) = raw_params else {
        return Err((
            -32602,
            "'params' argument must be an object of strings".into(),
        ));
    };
    if pairs.len() > MAX_MCP_PARAMS {
        return Err((-32602, "too many entries in 'params'".into()));
    }
    let mut total_bytes = 0usize;
    for (k, v) in pairs {
        if k.is_empty() {
            return Err((-32602, "empty parameter name in 'params'".into()));
        }
        let Json::String(val) = v else {
            return Err((
                -32602,
                format!("parameter '{}' value must be a string", truncate_ident(k)),
            ));
        };
        total_bytes = total_bytes
            .checked_add(k.len() + val.len())
            .filter(|&n| n <= MAX_MCP_PARAM_BYTES)
            .ok_or_else(|| (-32602, "'params' exceeds maximum combined byte size".into()))?;
        if params.insert(k.clone(), val.clone()).is_some() {
            return Err((
                -32602,
                format!("duplicate parameter '{}' in 'params'", truncate_ident(k)),
            ));
        }
    }
    Ok(params)
}

fn parse_required_file(args: &Json) -> Result<&str, RpcErr> {
    match args.obj_get("file") {
        Some(Json::String(s)) if !s.is_empty() => Ok(s.as_str()),
        _ => Err((-32602, "missing required string argument 'file'".into())),
    }
}

fn parse_optional_nonempty_str(args: &Json, key: &str) -> Result<Option<String>, RpcErr> {
    match args.obj_get(key) {
        None => Ok(None),
        Some(Json::String(s)) if !s.is_empty() => Ok(Some(s.clone())),
        _ => Err((
            -32602,
            format!("'{key}' argument must be a non-empty string"),
        )),
    }
}

fn parse_file_and_params_arg(args: &Json) -> Result<(&str, BTreeMap<String, String>), RpcErr> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    reject_unknown_keys(entries, &["file", "params"])?;
    let file = parse_required_file(args)?;
    let params = parse_optional_params(args)?;
    Ok((file, params))
}

fn parse_lock_catalog_args(args: &Json) -> Result<CatalogFilter, RpcErr> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    reject_unknown_keys(entries, &["kind", "database", "name"])?;
    let kind = match parse_optional_nonempty_str(args, "kind")? {
        None => None,
        Some(k) if k == "db" => Some(CatalogKind::Db),
        Some(k) if k == "file" => Some(CatalogKind::File),
        Some(_) => return Err((-32602, "'kind' must be \"db\" or \"file\"".into())),
    };
    let database = parse_optional_nonempty_str(args, "database")?;
    let name = parse_optional_nonempty_str(args, "name")?;
    Ok(CatalogFilter {
        kind,
        database,
        name,
    })
}

type FileParamsOptions<'a> = (&'a str, BTreeMap<String, String>, BTreeMap<String, String>);

fn parse_column_lineage_args(args: &Json) -> Result<FileParamsOptions<'_>, RpcErr> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    reject_unknown_keys(entries, &["file", "sink", "plan", "params"])?;
    let file = parse_required_file(args)?;
    let params = parse_optional_params(args)?;
    let mut options = BTreeMap::new();
    let sink = parse_optional_nonempty_str(args, "sink")?;
    let plan = match args.obj_get("plan") {
        None => None,
        Some(Json::Number(raw)) => {
            let idx = raw
                .parse::<usize>()
                .map_err(|_| (-32602, "'plan' must be a non-negative integer".into()))?;
            Some(idx)
        }
        Some(_) => return Err((-32602, "'plan' must be a non-negative integer".into())),
    };
    if sink.is_some() && plan.is_some() {
        return Err((-32602, "specify at most one of 'sink' or 'plan'".into()));
    }
    if let Some(s) = sink {
        options.insert("sink".into(), s);
    }
    if let Some(p) = plan {
        options.insert("plan".into(), p.to_string());
    }
    Ok((file, params, options))
}

fn parse_quarantine_stub_args(args: &Json) -> Result<FileParamsOptions<'_>, RpcErr> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    reject_unknown_keys(entries, &["file", "source", "params"])?;
    let file = parse_required_file(args)?;
    let params = parse_optional_params(args)?;
    let mut options = BTreeMap::new();
    if let Some(src) = parse_optional_nonempty_str(args, "source")? {
        options.insert("source".into(), src);
    }
    Ok((file, params, options))
}

fn parse_empty_args(args: &Json) -> Result<(), RpcErr> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    if !entries.is_empty() {
        return Err((
            -32602,
            "guide takes no arguments (additionalProperties forbidden)".into(),
        ));
    }
    Ok(())
}

fn tool_def(name: &str, description: &str, input_schema: Json) -> Json {
    Json::Object(vec![
        ("name".into(), Json::String(name.to_owned())),
        ("description".into(), Json::String(description.to_owned())),
        ("inputSchema".into(), input_schema),
    ])
}

fn file_prop() -> (String, Json) {
    (
        "file".into(),
        Json::Object(vec![
            ("type".into(), Json::String("string".into())),
            (
                "description".into(),
                Json::String("Relative .dana path within the host workspace.".into()),
            ),
        ]),
    )
}

fn params_prop() -> (String, Json) {
    (
        "params".into(),
        Json::Object(vec![
            ("type".into(), Json::String("object".into())),
            (
                "description".into(),
                Json::String(
                    "Optional compile-time scalar parameter bindings (NAME -> string value)."
                        .into(),
                ),
            ),
            (
                "additionalProperties".into(),
                Json::Object(vec![("type".into(), Json::String("string".into()))]),
            ),
        ]),
    )
}

fn str_prop(name: &str, desc: &str) -> (String, Json) {
    (
        name.to_owned(),
        Json::Object(vec![
            ("type".into(), Json::String("string".into())),
            ("description".into(), Json::String(desc.to_owned())),
        ]),
    )
}

fn file_and_params_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![file_prop(), params_prop()]),
        ),
        (
            "required".into(),
            Json::Array(vec![Json::String("file".into())]),
        ),
        ("additionalProperties".into(), Json::Bool(false)),
    ])
}

fn lock_catalog_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![
                (
                    "kind".into(),
                    Json::Object(vec![
                        ("type".into(), Json::String("string".into())),
                        (
                            "enum".into(),
                            Json::Array(vec![
                                Json::String("db".into()),
                                Json::String("file".into()),
                            ]),
                        ),
                        (
                            "description".into(),
                            Json::String("Optional entry kind filter ('db' or 'file').".into()),
                        ),
                    ]),
                ),
                str_prop("database", "Optional database connection name filter."),
                str_prop(
                    "name",
                    "Optional exact table name or relative file path filter.",
                ),
            ]),
        ),
        ("additionalProperties".into(), Json::Bool(false)),
    ])
}

fn column_lineage_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![
                file_prop(),
                str_prop("sink", "Optional sink name to inspect."),
                (
                    "plan".into(),
                    Json::Object(vec![
                        ("type".into(), Json::String("integer".into())),
                        ("minimum".into(), Json::Number("0".into())),
                        (
                            "description".into(),
                            Json::String("Optional 0-based IR plan step index to inspect.".into()),
                        ),
                    ]),
                ),
                params_prop(),
            ]),
        ),
        (
            "required".into(),
            Json::Array(vec![Json::String("file".into())]),
        ),
        ("additionalProperties".into(), Json::Bool(false)),
    ])
}

fn quarantine_stub_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![
                file_prop(),
                str_prop(
                    "source",
                    "Optional declared source name to generate stubs for.",
                ),
                params_prop(),
            ]),
        ),
        (
            "required".into(),
            Json::Array(vec![Json::String("file".into())]),
        ),
        ("additionalProperties".into(), Json::Bool(false)),
    ])
}

fn empty_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        ("properties".into(), Json::Object(vec![])),
        ("additionalProperties".into(), Json::Bool(false)),
    ])
}
