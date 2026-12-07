#![forbid(unsafe_code)]

use crate::formats::parquet::ParquetCompression;
use crate::frontend::json::Json;
use crate::frontend::{check_source, fake_source, run_tests};
use crate::host::{lock::SchemaLock, policy::Policy};
use crate::mcp::McpConfig;
use crate::mcp::firewall::{scrub_error, scrub_text};
use crate::mcp::rpc::{MAX_RPC_LINE_BYTES, truncate_ident};
use crate::mcp::worker::CompileTool;
use crate::runtime::RunConfig;
use crate::runtime::dry_run::dry_run_source_with_config_with_https;
use crate::runtime::explain::explain_source;

pub const ALLOWED_TOOLS: [&str; 6] = ["check", "explain", "dry_run", "test", "fake", "guide"];
const MAX_FAKE_ROWS: usize = 1000;
const GUIDE_REFERENCE: &str = include_str!("../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../docs/PRIVACY.md");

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
            "fake",
            "Generate deterministic synthetic fixtures from schema declarations in a workspace .dana file.",
            fake_schema(),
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
            let res = run_dry_run(cfg, file_rel);
            Ok(tool_result(cfg, res, true))
        }
        "test" => run_compile_tool(cfg, CompileTool::Test, args),
        "fake" => {
            let (file_rel, rows, seed) = parse_fake_args(args)?;
            let res = run_fake(cfg, file_rel, rows, seed);
            Ok(tool_result(cfg, res, true))
        }
        "guide" => {
            parse_empty_args(args)?;
            let guide = format!("{GUIDE_REFERENCE}\n{GUIDE_PRIVACY}");
            Ok(tool_result(cfg, Ok(guide), true))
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
        Err(err) => return Ok(tool_result(cfg, Err(err), true)),
    };
    let result = if let Some(worker) = &cfg.worker {
        worker
            .run(tool, &bytes)
            .map_err(|err| (-32603, err.message().into()))?
    } else {
        compile_source(tool, &bytes, &cfg.policy, cfg.lock.as_ref())
    };
    Ok(tool_result(cfg, result, true))
}

pub(super) fn compile_source(
    tool: CompileTool,
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let render = |d: crate::frontend::Diagnostic| d.render(std::str::from_utf8(bytes).ok());
    match tool {
        CompileTool::Check => {
            let unit = check_source(bytes, policy, lock).map_err(render)?;
            Ok(format!("ok (digest: {})", crate::ir::hex(&unit.digest)))
        }
        CompileTool::Explain => explain_source(bytes, policy, lock),
        CompileTool::Test => {
            let summary = run_tests(bytes, policy, lock).map_err(render)?;
            Ok(format!("ok ({} passed)", summary.passed))
        }
    }
}

fn run_dry_run(cfg: &McpConfig, rel: &str) -> Result<String, String> {
    let (resolved_path, bytes) = cfg.read_workspace_dana(rel)?;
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
    dry_run_source_with_config_with_https(&bytes, &run_cfg, &cfg.https_opts)
}

fn run_fake(cfg: &McpConfig, rel: &str, rows: usize, seed: u64) -> Result<String, String> {
    let (_, bytes) = cfg.read_workspace_dana(rel)?;
    let out = fake_source(&bytes, rows, seed).map_err(|d| {
        let txt = std::str::from_utf8(&bytes).ok();
        d.render(txt)
    })?;
    if out.len() > MAX_RPC_LINE_BYTES {
        return Err("fake output exceeds 4 MiB frame limit".into());
    }
    Ok(out)
}

fn tool_result(cfg: &McpConfig, res: Result<String, String>, preserve_newlines: bool) -> Json {
    let (text, is_error) = match res {
        Ok(ok) => (scrub_text(&ok, &cfg.firewall, preserve_newlines), false),
        Err(err) => (scrub_error(&err, &cfg.firewall), true),
    };
    Json::Object(vec![
        (
            "content".into(),
            Json::Array(vec![Json::Object(vec![
                ("type".into(), Json::String("text".into())),
                ("text".into(), Json::String(text)),
            ])]),
        ),
        ("isError".into(), Json::Bool(is_error)),
    ])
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

fn parse_fake_args(args: &Json) -> Result<(&str, usize, u64), (i64, String)> {
    let Json::Object(entries) = args else {
        return Err((-32602, "arguments must be an object".into()));
    };
    for (k, _) in entries {
        if !matches!(k.as_str(), "file" | "rows" | "seed") {
            return Err((
                -32602,
                format!(
                    "unexpected argument '{}' (additionalProperties forbidden)",
                    truncate_ident(k)
                ),
            ));
        }
    }
    let file = match args.obj_get("file") {
        Some(Json::String(s)) if !s.is_empty() => s.as_str(),
        _ => return Err((-32602, "missing required string argument 'file'".into())),
    };
    let rows = match args.obj_get("rows") {
        None => 3usize,
        Some(Json::Number(raw)) => {
            let n = parse_u64_json_int(raw)
                .ok_or_else(|| (-32602, "rows must be a positive integer".to_owned()))?;
            let n_usize =
                usize::try_from(n).map_err(|_| (-32602, "rows out of range".to_owned()))?;
            if n_usize == 0 || n_usize > MAX_FAKE_ROWS {
                return Err((
                    -32602,
                    format!("rows must be between 1 and {MAX_FAKE_ROWS}"),
                ));
            }
            n_usize
        }
        Some(_) => return Err((-32602, "rows must be an integer".into())),
    };
    let seed = match args.obj_get("seed") {
        None => 1u64,
        Some(Json::Number(raw)) => parse_u64_json_int(raw)
            .ok_or_else(|| (-32602, "seed must be a nonnegative integer".to_owned()))?,
        Some(_) => return Err((-32602, "seed must be an integer".into())),
    };
    Ok((file, rows, seed))
}

fn parse_u64_json_int(raw: &str) -> Option<u64> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    raw.parse::<u64>().ok()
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

fn fake_schema() -> Json {
    Json::Object(vec![
        ("type".into(), Json::String("object".into())),
        (
            "properties".into(),
            Json::Object(vec![
                (
                    "file".into(),
                    Json::Object(vec![
                        ("type".into(), Json::String("string".into())),
                        (
                            "description".into(),
                            Json::String("Relative .dana path within the host workspace.".into()),
                        ),
                    ]),
                ),
                (
                    "rows".into(),
                    Json::Object(vec![
                        ("type".into(), Json::String("integer".into())),
                        ("minimum".into(), Json::Number("1".into())),
                        ("maximum".into(), Json::Number(MAX_FAKE_ROWS.to_string())),
                    ]),
                ),
                (
                    "seed".into(),
                    Json::Object(vec![
                        ("type".into(), Json::String("integer".into())),
                        ("minimum".into(), Json::Number("0".into())),
                    ]),
                ),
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
