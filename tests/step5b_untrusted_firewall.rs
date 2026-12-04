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
