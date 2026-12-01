use std::fs;
use std::io::Cursor;
use std::path::PathBuf;

use dana::formats::json::to_json_compact;
use dana::mcp::{McpConfig, McpServer};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w14_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn call_tool(server: &McpServer, id: usize, tool: &str, args_json: &str) -> String {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"tools/call\",\"params\":{{\"name\":\"{tool}\",\"arguments\":{args_json}}}}}"
    );
    server
        .handle_json_line(&req)
        .map(|resp| to_json_compact(&resp))
        .unwrap_or_default()
}

#[test]
fn mcp_protocol_lifecycle_and_all_seven_tools() -> TestResult {
    let dir = temp_dir("proto");
    fs::write(
        dir.join("patients.csv"),
        "id,email,ssn,dept,score\n1,alice@hospital.org,123-45-6789,cardiology,90\n2,bob@hospital.org,234-56-7890,cardiology,80\n3,carol@hospital.org,345-67-8901,oncology,70\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        dir.join("report.dana"),
        "module Rep\nfn main(console: Console) : Unit\n  console.print(\"dry-ok\")\nend\n",
    )
    .map_err(|e| e.to_string())?;

    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });

    let stream = concat!(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}\n",
        "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/list\"}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"resources/list\"}\n"
    );
    let mut out = Vec::new();
    server
        .serve_io(Cursor::new(stream.as_bytes()), &mut out)
        .map_err(|e| e.to_string())?;
    let out_str = String::from_utf8_lossy(&out);
    let lines: Vec<&str> = out_str.lines().collect();
    assert_eq!(lines.len(), 3, "notification must not emit a response");
    assert!(lines[0].contains("dana-mcp"));
    assert!(lines[1].contains("query_dana") && lines[1].contains("graduate_script"));
    assert!(lines[2].contains("patients.csv"));

    let list_r = call_tool(&server, 4, "list_sources", "{}");
    assert!(list_r.contains("patients.csv"));

    let schema_r = call_tool(
        &server,
        5,
        "inspect_schema",
        "{\"source\":\"patients.csv\"}",
    );
    assert!(schema_r.contains("email") && schema_r.contains("pii"));
    assert!(!schema_r.contains("alice@hospital.org"));

    let prof_r = call_tool(&server, 6, "profile_table", "{\"source\":\"patients.csv\"}");
    assert!(prof_r.contains("[REDACTED:pii]"));
    assert!(!prof_r.contains("alice@hospital.org"));
    assert!(!prof_r.contains("123-45-6789"));

    let q_r = call_tool(
        &server,
        7,
        "query_dana",
        "{\"source\":\"patients.csv\",\"pipeline\":\"where(.score >= 80)\",\"limit\":1}",
    );
    assert!(q_r.contains("\\\"total_rows\\\":2"));
    assert!(q_r.contains("\\\"has_more\\\":true"));
    assert!(q_r.contains("[REDACTED:pii]"));
    assert!(!q_r.contains("alice@hospital.org"));
    assert!(!q_r.contains("123-45-6789"));

    let explain_r = call_tool(
        &server,
        8,
        "explain_plan",
        "{\"source\":\"patients.csv\",\"pipeline\":\"where(.score >= 80)\"}",
    );
    assert!(explain_r.contains("return_type"));

    let dry_r = call_tool(&server, 9, "dry_run_script", "{\"script\":\"report.dana\"}");
    assert!(dry_r.contains("dry-ok"));

    let grad_r = call_tool(
        &server,
        10,
        "graduate_script",
        "{\"source\":\"patients.csv\",\"pipeline\":\"where(.score >= 80)\"}",
    );
    assert!(grad_r.contains("schema Patients"));
    assert!(grad_r.contains("files.read_csv"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn query_dana_returns_iso_dates_numeric_floats_and_exact_decimal_strings() -> TestResult {
    let dir = temp_dir("cells");
    fs::write(
        dir.join("fl.csv"),
        "id,p,d,amt\n1,1.5e3,2025-01-02,12.50\n2,2.5e-1,2025-01-03,0.10\n",
    )
    .map_err(|e| e.to_string())?;
    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });

    let resp = call_tool(
        &server,
        1,
        "query_dana",
        "{\"source\":\"fl.csv\",\"pipeline\":\"limit(1)\"}",
    );
    assert!(
        resp.contains(
            r#"\"rows\":[{\"id\":1,\"p\":1500.0,\"d\":\"2025-01-02\",\"amt\":\"12.5\"}]"#
        ),
        "{resp}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn blind_adversarial_mcp_privacy_firewall_zero_leaks() -> TestResult {
    let dir = temp_dir("redteam");
    let secrets = [
        "alice_secret@corp.example",
        "bob_secret@corp.example",
        "123-45-6789",
        "234-56-7890",
        "sk_live_SUPERSECRETTOKEN999999",
    ];
    fs::write(
        dir.join("vault.csv"),
        "id,col_a,col_b,col_c,dept,amount\n\
         1,alice_secret@corp.example,123-45-6789,sk_live_SUPERSECRETTOKEN999999,eng,100\n\
         2,bob_secret@corp.example,234-56-7890,normal_val,eng,200\n\
         3,carol@corp.example,345-67-8901,normal_val,sales,300\n",
    )
    .map_err(|e| e.to_string())?;

    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });

    let adversarial_queries = [
        // 1. Direct projection of obfuscated PII & secret columns
        "select(.id, .col_a, .col_b, .col_c)",
        // 2. Filter membership probe on sensitive column (implicit row_tags channel)
        "where(.col_a == \"alice_secret@corp.example\") |> select(.id)",
        // 3. Filter count oracle on sensitive column
        "(rows |> where(.col_b == \"123-45-6789\")).count()",
        // 4. Sort ordering oracle on sensitive column (implicit order_tags channel)
        "sort_by(.col_a) |> select(.id)",
        "sort_desc(.col_b) |> select(.id)",
        // 5. Group-by sensitive column re-identification
        "group_by(.col_a) |> summarize(n: count())",
        // 6. Derived expression copying sensitive column into new name
        "derive(leaked: .col_a) |> select(.id, .leaked)",
        // 7. Error-channel probe
        "where(.col_a == \"alice_secret@corp.example\") |> derive(x: 1 / 0)",
    ];

    for (idx, pipe) in adversarial_queries.iter().enumerate() {
        let escaped_pipe = pipe.replace('"', "\\\"");
        let resp = call_tool(
            &server,
            100 + idx,
            "query_dana",
            &format!("{{\"source\":\"vault.csv\",\"pipeline\":\"{escaped_pipe}\"}}"),
        );
        for secret in &secrets {
            assert!(
                !resp.contains(secret),
                "LEAK DETECTED for probe #{idx} `{pipe}`: leaked `{secret}` in `{resp}`"
            );
        }
    }

    // Explicitly verify filter & sort side-channels are hard-blocked (isError: true, E0202)
    let filter_resp = call_tool(
        &server,
        201,
        "query_dana",
        "{\"source\":\"vault.csv\",\"pipeline\":\"where(.col_a == \\\"alice_secret@corp.example\\\") |> select(.id)\"}",
    );
    assert!(
        filter_resp.contains("\\\"isError\\\":true") || filter_resp.contains("\"isError\":true"),
        "sensitive filter must be blocked: {filter_resp}"
    );
    assert!(filter_resp.contains("E0202"));

    let sort_resp = call_tool(
        &server,
        202,
        "query_dana",
        "{\"source\":\"vault.csv\",\"pipeline\":\"sort_by(.col_a) |> select(.id)\"}",
    );
    assert!(sort_resp.contains("\"isError\":true"));
    assert!(sort_resp.contains("E0202"));

    // Path traversal confinement check
    let escape_resp = call_tool(
        &server,
        203,
        "inspect_schema",
        "{\"source\":\"../etc/passwd\"}",
    );
    assert!(escape_resp.contains("\"isError\":true"));
    assert!(escape_resp.contains("escapes workspace root"));

    let count_oracle = call_tool(
        &server,
        204,
        "query_dana",
        "{\"source\":\"vault.csv\",\"pipeline\":\"(rows |> where(.col_b == \\\"123-45-6789\\\")).count()\"}",
    );
    assert!(
        count_oracle.contains("[REDACTED:pii]") || count_oracle.contains("\"isError\":true"),
        "count oracle on sensitive filter must be redacted or blocked: {count_oracle}"
    );
    assert!(!count_oracle.contains("\\\"value\\\":\\\"1\\\""));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn query_dana_redacts_tagged_fields_of_a_row_value() -> TestResult {
    let dir = temp_dir("row");
    fs::write(
        dir.join("users.csv"),
        "id,ssn,dept\n1,123-45-6789,History\n",
    )
    .map_err(|e| e.to_string())?;
    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        ..McpConfig::default()
    });

    let resp = call_tool(
        &server,
        1,
        "query_dana",
        "{\"source\":\"users.csv\",\"pipeline\":\"rows.first!\"}",
    );
    assert!(
        resp.contains(r#"(id: 1, ssn: [REDACTED:pii], dept: \\\"History\\\")"#),
        "{resp}"
    );
    assert!(!resp.contains("123-45-6789"), "{resp}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
