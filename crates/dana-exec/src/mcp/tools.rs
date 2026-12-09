#![forbid(unsafe_code)]

use crate::formats::parquet::ParquetCompression;
use crate::mcp::McpConfig;
use crate::mcp::firewall::{scrub_error, scrub_text};
use crate::mcp::rpc::{MAX_RPC_LINE_BYTES, truncate_ident};
use crate::mcp::worker::CompileTool;
use crate::runtime::RunConfig;
use crate::runtime::dry_run::dry_run_source_with_config;
use crate::runtime::explain::explain_source;
use crate::vm::fixtures::run_tests;
use dana_core::frontend::check_source;
use dana_core::frontend::json::Json;
use dana_core::host::{lock::SchemaLock, policy::Policy};

pub const ALLOWED_TOOLS: [&str; 5] = ["check", "explain", "dry_run", "test", "guide"];
const GUIDE_REFERENCE: &str = include_str!("../../../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../../../docs/PRIVACY.md");

pub fn tool_definitions() -> Json {
    Json::Array(vec![
        tool_def(
            "check",
            "Resolve, type-check, grain-check, and policy-check a workspace .dana file against host-pinned policy and lock.",
            file_only_schema(),
        ),
        tool_def(
            "explain",
            "Show checked dependencies, labels, keys, releases, and SQL pushdown decisions without values.",
            file_only_schema(),
        ),
        tool_def(
            "dry_run",
            "Execute a read-only preview of a workspace .dana file under the privacy firewall with zero writes.",
            file_only_schema(),
        ),
        tool_def(
            "test",
            "Run isolated offline tests in a workspace .dana file against host-pinned policy and lock.",
            file_only_schema(),
        ),
        tool_def(
            "guide",
            "Return the embedded Dana v2 language reference and privacy specification.",
            empty_schema(),
        ),
    ])
}

pub fn call_tool(cfg: &McpConfig, name: &str, args: &Json) -> Result<Json, (i64, String)> {
    match name {
        "check" => run_compile_tool(cfg, CompileTool::Check, args),
        "explain" => run_compile_tool(cfg, CompileTool::Explain, args),
        "dry_run" => {
            let file_rel = parse_file_only_arg(args)?;
            let res = run_dry_run(cfg, file_rel)?;
            tool_result(cfg, res, true)
        }
        "test" => run_compile_tool(cfg, CompileTool::Test, args),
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
    args: &Json,
) -> Result<Json, (i64, String)> {
    let file_rel = parse_file_only_arg(args)?;
    let bytes = match cfg.read_workspace_dana(file_rel) {
        Ok((_, bytes)) => bytes,
        Err(err) => return tool_result(cfg, Err(err), true),
    };
    let result = if let Some(worker) = &cfg.worker {
        worker
            .run(tool, &bytes)
            .map_err(|err| (-32603, err.message().into()))?
    } else {
        compile_source(tool, &bytes, &cfg.policy, cfg.lock.as_ref())
    };
    tool_result(cfg, result, true)
}

pub(super) fn compile_source(
    tool: CompileTool,
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let render = |d: dana_core::frontend::Diagnostic| d.render(std::str::from_utf8(bytes).ok());
    match tool {
        CompileTool::Check => {
            let unit = check_source(bytes, policy, lock).map_err(render)?;
            Ok(format!("ok (digest: {})", dana_core::ir::hex(&unit.digest)))
        }
        CompileTool::Explain => explain_source(bytes, policy, lock),
        CompileTool::Test => {
            let summary = run_tests(bytes, policy, lock).map_err(render)?;
            Ok(format!("ok ({} passed)", summary.passed))
        }
    }
}

fn run_dry_run(cfg: &McpConfig, rel: &str) -> Result<Result<String, String>, (i64, String)> {
    let (resolved_path, bytes) = match cfg.read_workspace_dana(rel) {
        Ok(pair) => pair,
        Err(err) => return Ok(Err(err)),
    };
    if let Some(worker) = &cfg.worker {
        let checked = worker
            .run(CompileTool::Check, &bytes)
            .map_err(|err| (-32603, err.message().into()))?;
        if let Err(diag) = checked {
            return Ok(Err(diag));
        }
    }
    let run_cfg = RunConfig {
        file: resolved_path,
        policy: cfg.policy.clone(),
        lock: cfg.lock.clone(),
        root: cfg.root.clone(),
        db_bindings: cfg.db_bindings.clone(),
        secret_files: cfg.secret_files.clone(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    Ok(dry_run_source_with_config(&bytes, &run_cfg))
}

fn tool_result(
    cfg: &McpConfig,
    res: Result<String, String>,
    preserve_newlines: bool,
) -> Result<Json, (i64, String)> {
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

fn parse_file_only_arg(args: &Json) -> Result<&str, (i64, String)> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    for (k, _) in entries {
        if k != "file" {
            return Err((
                -32602,
                format!(
                    "unexpected argument '{}' (additionalProperties forbidden)",
                    truncate_ident(k)
                ),
            ));
        }
    }
    match args.obj_get("file") {
        Some(Json::String(s)) if !s.is_empty() => Ok(s.as_str()),
        _ => Err((-32602, "missing required string argument 'file'".into())),
    }
}

fn parse_empty_args(args: &Json) -> Result<(), (i64, String)> {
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

fn file_only_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![(
                "file".into(),
                Json::Object(vec![
                    ("type".into(), Json::String("string".into())),
                    (
                        "description".into(),
                        Json::String("Relative .dana path within the host workspace.".into()),
                    ),
                ]),
            )]),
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
