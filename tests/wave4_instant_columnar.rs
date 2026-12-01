use std::fs;
use std::path::{Path, PathBuf};

use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::syntax::TagSet;
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::json::to_json_compact;
use dana::mcp::{McpConfig, McpServer};
use dana::vm::trace::{StageCache, TraceOpts, trace_pipeline_with_cache};

type TestResult = Result<(), String>;

fn fixture_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("dana_w4_instant_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    fs::write(dir.join("l.csv"), "id,v\n2,a\n10,b\n100,c\n").map_err(|e| e.to_string())?;
    Ok(dir)
}

fn query_error(dir: &Path, pipeline: &str) -> Result<String, String> {
    let req = QueryRequest {
        source_spec: "l.csv".to_string(),
        pipeline: pipeline.to_string(),
        format: QueryOutputFormat::Table,
        out_file: None,
        graduate_path: None,
        allowed_show: TagSet::empty(),
        load_opts: InstantLoadOpts::default(),
    };
    match execute_query(&req, dir, None) {
        Ok(outcome) => Err(format!("expected a diagnostic, got: {}", outcome.stdout)),
        Err(e) => Ok(e),
    }
}

fn assert_no_wrapper_text(err: &str) {
    for generated in ["__query_entry", "<dana-q>", "<instant>", "rows |>"] {
        assert!(!err.contains(generated), "`{generated}` leaked into: {err}");
    }
}

#[test]
fn q_diagnostics_point_at_the_pipeline_text() -> TestResult {
    let dir = fixture_dir("q")?;

    let one_line = query_error(&dir, "|> where(.idd > 1)")?;
    assert!(one_line.contains("  --> <pipeline>:1:11\n"), "{one_line}");
    assert!(
        one_line.contains("  1 | |> where(.idd > 1)\n    |           ^^^\n"),
        "{one_line}"
    );
    assert_no_wrapper_text(&one_line);

    let two_lines = query_error(&dir, "|> where(.id > 1)\n|> where(.idd > 1)")?;
    assert!(two_lines.contains("  --> <pipeline>:2:11\n"), "{two_lines}");
    assert!(
        two_lines.contains("  2 | |> where(.idd > 1)\n    |           ^^^\n"),
        "{two_lines}"
    );
    assert_no_wrapper_text(&two_lines);

    let starts_in_wrapper = query_error(&dir, "|> wher(.id > 1)")?;
    assert!(
        starts_in_wrapper.contains("  --> <pipeline>:1:"),
        "{starts_in_wrapper}"
    );
    assert!(
        starts_in_wrapper.contains("  1 | |> wher(.id > 1)\n"),
        "{starts_in_wrapper}"
    );
    assert_no_wrapper_text(&starts_in_wrapper);

    let ends_in_wrapper = query_error(&dir, "|> where(.id > 1")?;
    assert!(
        ends_in_wrapper.starts_with("error[E0002]: expected `)`"),
        "{ends_in_wrapper}"
    );
    assert!(!ends_in_wrapper.contains("-->"), "{ends_in_wrapper}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn mcp_query_diagnostic_points_at_the_pipeline_text() -> TestResult {
    let dir = fixture_dir("mcp")?;
    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });
    let req = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"query_dana\",\"arguments\":{\"source\":\"l.csv\",\"pipeline\":\"where(.idd > 1)\"}}}";
    let resp = server
        .handle_json_line(req)
        .map(|r| to_json_compact(&r))
        .ok_or("no MCP response")?;

    assert!(resp.contains("\"isError\":true"), "{resp}");
    assert!(resp.contains("--> <pipeline>:1:8\\n"), "{resp}");
    assert!(resp.contains("  1 | where(.idd > 1)\\n"), "{resp}");
    assert_no_wrapper_text(&resp);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn trace_diagnostic_points_at_the_stage_inside_the_pipeline_text() -> TestResult {
    let dir = fixture_dir("trace")?;
    let loaded = load_instant_source("l.csv", &dir, &InstantLoadOpts::default())?;
    let Err(err) = trace_pipeline_with_cache(
        &loaded,
        "where(.id > 1) |> where(.idd > 1)",
        &dir,
        None,
        &mut StageCache::new(),
        &TraceOpts::default(),
    ) else {
        return Err("expected a diagnostic from stage 2".to_string());
    };

    assert!(err.contains("  --> <pipeline>:1:26\n"), "{err}");
    assert!(
        err.contains("  1 | where(.id > 1) |> where(.idd > 1)\n"),
        "{err}"
    );
    assert_no_wrapper_text(&err);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
