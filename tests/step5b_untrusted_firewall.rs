#![forbid(unsafe_code)]

use dana::base::{DiagCode, Diagnostic, SourceMap};
use dana::check::check_module;
use dana::lower::{LoweredProgram, lower_program};
use dana::syntax::parse_module;

fn compile(source: &str) -> Result<LoweredProgram, Vec<Diagnostic>> {
    let mut sources = SourceMap::new();
    let file = sources.add_file("untrusted.dana", source);
    let module = parse_module(file, source).map_err(|diag| vec![diag])?;
    lower_program(check_module(file, module, None, &sources)?).map_err(|diag| vec![diag])
}

#[test]
fn untrusted_text_cannot_supply_interpreting_arguments() {
    let source = r#"
module Firewall

fn get(api: HttpsAllow("api.example.com", allows: [untrusted]), url: Text [untrusted])
  api.get_json(url)
end
"#;
    let errors = compile(source).expect_err("untrusted URL");
    assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
    let valid = source.replace(
        "get_json(url)",
        "get_json(\"https://api.example.com/health\")",
    );
    compile(&valid).expect("a trusted URL works with the same capability");
}

#[test]
fn untrusted_csv_requires_literal_formula_sanitization() {
    let source = r#"
module Firewall

schema In
  label: Text? [untrusted]
end

fn to_csv(rows: Table(In))
  rows.format_csv()
end
"#;
    let errors = compile(source).expect_err("untrusted CSV formulas");
    assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
    assert_eq!(errors[0].hints(), ["pass sanitize_formulas: true"]);
    compile(&source.replace("format_csv()", "format_csv(sanitize_formulas: true)"))
        .expect("explicit sanitization permits CSV formatting");
}

#[test]
fn structural_validation_keeps_confidentiality_tags() {
    let public = r#"
module Firewall
use Date

fn parse_units(raw: Text [untrusted]) : Int
  raw.try_parse_int ?? 0
end

fn parse_day(raw: Text [untrusted]) : Date
  Date.parse(raw, "%F") ?? 2026-01-01
end

fn metadata(raw: Text [untrusted]) : Int
  raw.len
end
"#;
    compile(public).expect("validated values carry public scalar types");
    let secret = public.replace("[untrusted]", "[untrusted, pii]");
    let errors = compile(&secret).expect_err("validation preserves confidentiality");
    assert!(
        errors
            .iter()
            .any(|diag| diag.code() == DiagCode::PrivacyError)
    );

    let aggregates = r#"
module Firewall

schema Rows
  score: Int [untrusted]
end

fn total(rows: Table(Rows)) : Int
  rows.sum(.score)
end

fn summarized(rows: Table(Rows)) : Int
  (rows |> summarize(total: sum(.score))).first!.total
end
"#;
    compile(aggregates).expect("numeric aggregates strip integrity taint");
    let secret = aggregates.replace("[untrusted]", "[untrusted, financial]");
    assert!(compile(&secret).is_err());
}

#[test]
fn mcp_handles_keep_pagination_and_preserve_confidentiality()
-> Result<(), Box<dyn std::error::Error>> {
    use dana::core::syntax::{ScalarTy, TagSet};
    use dana::db::schema_lock::{LockedCol, LockedDb, LockedTable, SchemaLockFile};
    use dana::db::sqlite::SqliteDriver;
    use dana::db::{SqlDialect, SqliteUri};
    use dana::formats::json::{JsonValue, parse_json, to_json_compact};
    use dana::mcp::{McpConfig, McpServer};

    let dir = std::env::temp_dir().join(format!("dana-step5b-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let path = dir.join("comments.db");
    let mut conn = SqliteDriver::open(&SqliteUri {
        path: path.to_string_lossy().into_owned(),
        read_only: false,
        attachments: Vec::new(),
    })?;
    conn.execute_batch(
        "CREATE TABLE comments (body TEXT NOT NULL, private TEXT NOT NULL);
         INSERT INTO comments VALUES ('alpha', 'confidential one'), ('beta', 'confidential two');",
    )?;
    let col = |name: &str, tags: &[&str]| LockedCol {
        name: name.into(),
        ty: ScalarTy::Text,
        nullable: false,
        pk: false,
        tags: TagSet::of_list(tags.iter().map(|tag| (*tag).to_owned()).collect()),
    };
    let lock = SchemaLockFile {
        dbs: vec![LockedDb {
            name: "Comments".into(),
            dialect: SqlDialect::Sqlite,
            tables: vec![LockedTable {
                name: "comments".into(),
                cols: vec![
                    col("body", &["untrusted"]),
                    col("private", &["untrusted", "pii"]),
                ],
            }],
        }],
        ..SchemaLockFile::default()
    };
    let server = McpServer::new(McpConfig {
        work_dir: dir.clone(),
        schema_lock: Some(lock),
        ..McpConfig::default()
    });
    let raw = r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"query_dana","arguments":{"source":"comments.db::comments","pipeline":"where(.body != \"\") |> sort_by(.body)","offset":1,"limit":1}}}"#;
    let response = server.handle_json_line(raw).expect("response");
    let payload = response
        .get("result")
        .and_then(|value| value.get("content"))
        .and_then(|value| match value {
            JsonValue::Array(values) => Some(values),
            _ => None,
        })
        .and_then(|values| values.first())
        .and_then(|value| value.get("text"))
        .and_then(|value| value.as_str())
        .unwrap_or_default();
    assert!(!payload.is_empty(), "{}", to_json_compact(&response));
    let result = parse_json(payload)?;
    assert_eq!(
        result.get("total_rows").and_then(|value| value.as_i64()),
        Some(2)
    );
    assert_eq!(
        result.get("offset").and_then(|value| value.as_i64()),
        Some(1)
    );
    assert_eq!(
        result.get("limit").and_then(|value| value.as_i64()),
        Some(1)
    );
    assert!(payload.contains("\"has_more\":false"), "{payload}");
    assert!(
        payload.contains("[UNTRUSTED_TEXT:sha256:f44e64e75f39:len=4]"),
        "{payload}"
    );
    assert!(payload.contains("[REDACTED:pii]"), "{payload}");
    assert!(!payload.contains("confidential two") && !payload.contains("\"beta\""));
    drop(conn);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn declassify_and_console_cannot_authorize_untrusted_text() {
    for cap in ["Declassify", "Console"] {
        let source = format!("module Firewall\nfn f(cap: {cap}(allows: [untrusted]))\n  1\nend\n");
        let errors = compile(&source).expect_err("integrity cannot be granted at this boundary");
        assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
        compile(&source.replace("untrusted", "pii"))
            .expect("confidential authorization remains supported");
    }
}

#[test]
fn redaction_clears_both_confidentiality_and_integrity() {
    let source = r#"
module Firewall
schema Rows
  text: Text [pii, untrusted]
end
fn cleaned(rows: Table(Rows)) : Table(text: Text)
  rows |> redact(.text)
end
"#;
    compile(source).expect("redact replaces the value and clears both tags");
    assert!(compile(&source.replace(" |> redact(.text)", "")).is_err());
}

#[test]
fn csv_sanitization_covers_row_and_order_tags() {
    for verb in ["where(.taint != \"\")", "sort_by(.taint)"] {
        let source = format!(
            "module Firewall\nfn csv(rows: Table(label: Text, taint: Text [untrusted]))\n  (rows |> {verb} |> select(.label)).format_csv()\nend\n"
        );
        let errors = compile(&source).expect_err("CSV must sanitize under untrusted rows or order");
        assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
        compile(&source.replace("format_csv()", "format_csv(sanitize_formulas: true)"))
            .expect("explicit sanitizer permits safe output");
    }
}

#[test]
fn conditional_path_is_rejected_by_the_surface_checker() {
    let source = r#"
module Firewall
schema Rows
  id: Int
end
fn read(files: ReadFiles, flag: Bool [untrusted])
  if flag
    files.read_csv("rows.csv", as: Rows)
  else
    files.read_csv("trusted.csv", as: Rows)
  end
end
"#;
    let errors = compile(source).expect_err("untrusted control flow is reflected on paths");
    assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
    compile(&source.replace("Bool [untrusted]", "Bool"))
        .expect("trusted control flow allows the same paths");
}

#[test]
fn console_output_requires_runtime_consent_even_through_mcp()
-> Result<(), Box<dyn std::error::Error>> {
    use dana::formats::json::to_json_compact;
    use dana::mcp::{McpConfig, McpServer};
    let directory = std::env::temp_dir().join(format!("dana-step5-console-{}", std::process::id()));
    std::fs::create_dir_all(&directory)?;
    std::fs::write(directory.join("rows.csv"), "body\nprivate-value\n")?;
    std::fs::write(
        directory.join("console.dana"),
        r#"
module Firewall
schema Rows
  body: Text [pii]
end
fn main(console: Console(allows: [pii]), files: ReadFiles) : Int
  (rows, _) = try files.read_csv("rows.csv", as: Rows)
  console.print(rows.first!.body)
  0
end
"#,
    )?;
    for authorized in [false, true] {
        let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_dana"));
        command
            .current_dir(&directory)
            .args(["run", "console.dana"]);
        if authorized {
            command.args(["--allow-export", "pii"]);
        }
        let output = command.output()?;
        assert_eq!(
            output.status.success(),
            authorized,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stdout).contains("private-value"),
            authorized
        );
    }
    let server = McpServer::new(McpConfig {
        work_dir: directory.clone(),
        ..McpConfig::default()
    });
    let frame = server.handle_json_line(r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"dry_run_script","arguments":{"script":"console.dana"}}}"#).expect("MCP response");
    let response = to_json_compact(&frame);
    assert!(!response.contains("private-value"));
    assert!(response.contains("authorization required"), "{response}");
    std::fs::remove_dir_all(directory)?;
    Ok(())
}

#[test]
fn xlsx_sheet_names_are_checked_in_literals_and_variables() {
    for body in [
        r##"out.write_xlsx("data.xlsx", sheets: {"#{title}": rows})"##,
        "sheets = {\"#{title}\": rows}\n  out.write_xlsx(\"data.xlsx\", sheets: sheets)",
    ] {
        let source = format!(
            "module Firewall\nfn workbook(out: WriteFiles(\"out/\", allows: [untrusted]), title: Text [untrusted], rows: Table(id: Int))\n  {body}\nend\n"
        );
        let errors = compile(&source).expect_err("sheet names are interpreted");
        assert_eq!(errors[0].code(), DiagCode::PrivacyError, "{errors:?}");
        compile(&source.replace("title: Text [untrusted]", "title: Text"))
            .expect("trusted sheet names work with both map forms");
    }
}
