use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::process::Command;

use dana::base::SourceMap;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use dana::formats::infer::{
    InferFormat, infer_schema_from_reader, read_csv_file_untyped, read_jsonl_file_untyped,
};
use dana::formats::parquet::{
    ParquetCompression, infer_parquet_schema_from_bytes, read_parquet_file_untyped,
    write_parquet_bytes,
};
use dana::formats::pii_scan::{
    ColumnPiiScanner, DEFAULT_PII_CONFIDENCE, SensitivityTag, scan_column_name, scan_column_values,
};
use dana::formats::xlsx::{read_xlsx_file_untyped, write_xlsx_sheets};
use dana::oracle::value::{TableRow, TableVal, Val};
use dana::syntax::{format_module, parse_module};

fn temp_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("dana_wave1_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(dir)
}

fn col(name: &str, ty: ScalarTy) -> ColSpec {
    ColSpec {
        name: name.to_string(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    }
}

fn row(cells: Vec<Val>) -> TableRow {
    TableRow {
        cells,
        group_meta: None,
    }
}

fn assert_tag(result: &dana::formats::pii_scan::ColumnScanResult, tag: SensitivityTag) {
    assert!(
        result.tags(DEFAULT_PII_CONFIDENCE).contains(&tag),
        "missing {tag:?}: {result:?}"
    );
}

#[test]
fn wave11_header_and_value_detectors_are_strict() {
    assert!(scan_column_name("president").is_empty());
    assert!(scan_column_name("consider").is_empty());
    assert!(
        scan_column_name("student_id")
            .iter()
            .any(|f| f.tag == SensitivityTag::Pii)
    );
    assert!(
        scan_column_name("credit_card")
            .iter()
            .any(|f| f.tag == SensitivityTag::Financial)
    );
    assert!(
        scan_column_name("diagnosis_code")
            .iter()
            .any(|f| f.tag == SensitivityTag::Health)
    );
    assert!(
        scan_column_name("transcript")
            .iter()
            .any(|f| f.tag == SensitivityTag::Ferpa)
    );
    assert!(
        scan_column_name("client_secret")
            .iter()
            .any(|f| f.tag == SensitivityTag::Secret)
    );

    let emails = scan_column_values(
        "c1",
        [
            "a@example.com",
            "bob.smith@test.org",
            "not an email",
            "carol@example.net",
        ],
        20,
    );
    assert_tag(&emails, SensitivityTag::Pii);
    assert!(emails.findings.iter().any(|f| f.detector == "email"));

    let ssn = scan_column_values("c2", ["123-45-6789", "not here", "none", "x"], 20);
    assert_tag(&ssn, SensitivityTag::Pii);
    assert!(
        scan_column_values("c2", ["000-45-6789"], 20)
            .findings
            .is_empty()
    );
    assert!(
        scan_column_values("c2", ["666-45-6789"], 20)
            .findings
            .is_empty()
    );

    let phones = scan_column_values("c3", ["555-123-4567", "(555) 123-4567", "x", "y", "z"], 20);
    assert_tag(&phones, SensitivityTag::Pii);
    assert!(
        scan_column_values("c3", ["1234567890", "1234567890"], 20)
            .findings
            .is_empty()
    );

    let cc = scan_column_values("c4", ["4111 1111 1111 1111"], 20);
    assert_tag(&cc, SensitivityTag::Financial);
    let bad_cc = scan_column_values("c4", ["4111 1111 1111 1112"], 20);
    assert!(
        !bad_cc
            .findings
            .iter()
            .any(|f| f.detector == "credit-card-luhn")
    );

    let iban = scan_column_values("c5", ["GB29 NWBK 6016 1331 9268 19"], 20);
    assert_tag(&iban, SensitivityTag::Financial);
    let bad_iban = scan_column_values("c5", ["GB29 NWBK 6016 1331 9268 18"], 20);
    assert!(!bad_iban.findings.iter().any(|f| f.detector == "iban-mod97"));

    let one_secret = scan_column_values(
        "c6",
        [
            "ordinary",
            "sk_live_1234567890abcdef",
            "ordinary",
            "ordinary",
        ],
        20,
    );
    assert_tag(&one_secret, SensitivityTag::Secret);
    assert_eq!(
        one_secret
            .findings
            .iter()
            .find(|f| f.detector == "api-token")
            .map(|f| f.matched_count),
        Some(1)
    );

    let jwt = scan_column_values(
        "c7",
        ["eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0In0.c2lnbmF0dXJl"],
        20,
    );
    assert_tag(&jwt, SensitivityTag::Secret);
    let pem = scan_column_values(
        "c8",
        ["-----BEGIN RSA PRIVATE KEY-----\nabc\n-----END RSA PRIVATE KEY-----"],
        20,
    );
    assert_tag(&pem, SensitivityTag::Secret);

    let icd = scan_column_values("c9", ["E11.9", "I10", "A10", "notes", "notes"], 20);
    assert_tag(&icd, SensitivityTag::Health);
    assert!(
        scan_column_values("c9", ["U99", "123"], 20)
            .findings
            .is_empty()
    );

    let npi = scan_column_values(
        "provider",
        [
            "1234567893",
            "1234567893",
            "1234567893",
            "1234567893",
            "1234567893",
        ],
        20,
    );
    assert_tag(&npi, SensitivityTag::Health);
    assert!(
        scan_column_values("provider", ["1234567892"; 5], 20)
            .findings
            .is_empty()
    );

    let mut capped = ColumnPiiScanner::new("c1", 1);
    capped.observe("a@example.com");
    capped.observe("sk_live_1234567890abcdef");
    let capped = capped.finish();
    assert!(capped.findings.iter().any(|f| f.detector == "email"));
    assert!(!capped.findings.iter().any(|f| f.detector == "api-token"));
}

#[test]
fn wave11_cardinality_uniqueness_and_numeric_ranges_are_tracked() -> Result<(), String> {
    let csv = concat!(
        "id,status,balance\n",
        "1,open,0.5\n",
        "2,closed,1.5\n",
        "3,open,2.5\n",
        "4,closed,3.5\n",
        "5,open,4.5\n",
        "6,closed,5.5\n"
    );
    let inferred = infer_schema_from_reader(
        Cursor::new(csv.as_bytes()),
        "Metrics",
        InferFormat::Csv,
        100,
    )?;
    assert!(inferred.cols[0].unique_in_sample);
    assert_eq!(inferred.cols[0].numeric_min, Some(1.0));
    assert_eq!(inferred.cols[0].numeric_max, Some(6.0));
    assert_eq!(inferred.cols[1].distinct_sample, vec!["closed", "open"]);
    assert!(!inferred.cols[1].unique_in_sample);
    assert_eq!(inferred.cols[2].numeric_min, Some(0.5));
    assert_eq!(inferred.cols[2].numeric_max, Some(5.5));
    let hints = inferred.render_dana_with_hints(true);
    assert!(hints.contains("id: Int where . >= 0"), "{hints}");
    assert!(
        hints.contains("status: Text where .in?([\"closed\", \"open\"])"),
        "{hints}"
    );
    assert!(hints.contains("balance: Decimal where . >= 0"), "{hints}");
    Ok(())
}

#[test]
fn wave11_obfuscated_csv_and_jsonl_scan_content_and_never_retain_sensitive_samples()
-> Result<(), String> {
    let csv = concat!(
        "c1,c2,c3,c4\n",
        "a@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,1\n",
        "b@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,2\n",
        "c@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,3\n",
        "d@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,4\n",
        "e@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,5\n"
    );
    let inferred = infer_schema_from_reader(
        Cursor::new(csv.as_bytes()),
        "Obfuscated",
        InferFormat::Csv,
        100,
    )?;
    assert!(inferred.cols[0].tags.contains(&"pii".to_string()));
    assert!(inferred.cols[1].tags.contains(&"financial".to_string()));
    assert!(inferred.cols[2].tags.contains(&"secret".to_string()));
    for c in &inferred.cols[..3] {
        assert!(c.pii_hint);
        assert!(
            c.distinct_sample.is_empty(),
            "sensitive samples leaked for {}",
            c.name
        );
        assert!(c.numeric_min.is_none() && c.numeric_max.is_none());
    }

    let dir = temp_dir("csv_jsonl")?;
    let csv_path = dir.join("obfuscated.csv");
    fs::write(&csv_path, csv).map_err(|e| e.to_string())?;
    let (csv_inf, csv_tv) = read_csv_file_untyped(&csv_path, "Obfuscated", None)?;
    assert!(csv_tv.cols[0].tags.contains("pii"));
    assert!(csv_tv.cols[1].tags.contains("financial"));
    assert!(csv_tv.cols[2].tags.contains("secret"));
    assert!(csv_inf.cols[0].distinct_sample.is_empty());

    let jsonl = concat!(
        "{\"c1\":\"a@example.com\",\"c2\":\"4111 1111 1111 1111\",\"c3\":\"sk_live_1234567890abcdef\"}\n",
        "{\"c1\":\"b@example.com\",\"c2\":\"4111 1111 1111 1111\",\"c3\":\"sk_live_1234567890abcdef\"}\n",
        "{\"c1\":\"c@example.com\",\"c2\":\"4111 1111 1111 1111\",\"c3\":\"sk_live_1234567890abcdef\"}\n",
        "{\"c1\":\"d@example.com\",\"c2\":\"4111 1111 1111 1111\",\"c3\":\"sk_live_1234567890abcdef\"}\n"
    );
    let jsonl_path = dir.join("obfuscated.jsonl");
    fs::write(&jsonl_path, jsonl).map_err(|e| e.to_string())?;
    let (jsonl_inf, jsonl_tv) = read_jsonl_file_untyped(&jsonl_path, "Obfuscated")?;
    assert!(jsonl_tv.cols[0].tags.contains("pii"));
    assert!(jsonl_tv.cols[1].tags.contains("financial"));
    assert!(jsonl_tv.cols[2].tags.contains("secret"));
    assert!(
        jsonl_inf
            .cols
            .iter()
            .take(3)
            .all(|c| c.distinct_sample.is_empty())
    );
    Ok(())
}

fn sensitive_test_table(include_null: bool) -> TableVal {
    let rows = vec![
        row(vec![
            Val::Text("a@example.com".to_string()),
            Val::Text("4111 1111 1111 1111".to_string()),
            Val::OptSome(Box::new(Val::Text("x".to_string()))),
        ]),
        row(vec![
            Val::Text("b@example.com".to_string()),
            Val::Text("4111 1111 1111 1111".to_string()),
            if include_null {
                Val::OptNone
            } else {
                Val::OptSome(Box::new(Val::Text("y".to_string())))
            },
        ]),
        row(vec![
            Val::Text("c@example.com".to_string()),
            Val::Text("4111 1111 1111 1111".to_string()),
            Val::OptSome(Box::new(Val::Text("z".to_string()))),
        ]),
    ];
    TableVal {
        cols: vec![
            col("c1", ScalarTy::Text),
            col("c2", ScalarTy::Text),
            col("c3", ScalarTy::Option(Box::new(ScalarTy::Text))),
        ],
        rows,
    }
}

#[test]
fn wave11_obfuscated_parquet_scans_content_and_counts_nulls() -> Result<(), String> {
    let tv = sensitive_test_table(true);
    let bytes = write_parquet_bytes(&tv, ParquetCompression::Uncompressed)?;
    let inferred = infer_parquet_schema_from_bytes(&bytes, "Obfuscated")?;
    assert!(inferred.cols[0].tags.contains(&"pii".to_string()));
    assert!(inferred.cols[1].tags.contains(&"financial".to_string()));
    assert_eq!(inferred.cols[2].non_null_count, 2);
    assert!(inferred.cols[2].nullable);
    assert!(inferred.cols[0].distinct_sample.is_empty());
    assert!(inferred.cols[1].distinct_sample.is_empty());

    let dir = temp_dir("parquet")?;
    let path = dir.join("obfuscated.parquet");
    fs::write(&path, &bytes).map_err(|e| e.to_string())?;
    let (read_inf, read_tv) = read_parquet_file_untyped(&path, "Obfuscated")?;
    assert!(read_tv.cols[0].tags.contains("pii"));
    assert!(read_tv.cols[1].tags.contains("financial"));
    assert_eq!(read_inf.cols[2].non_null_count, 2);
    Ok(())
}

#[test]
fn wave11_obfuscated_xlsx_scans_content_and_cli_sheet_hints_are_canonical() -> Result<(), String> {
    let dir = temp_dir("xlsx")?;
    let path = dir.join("book.xlsx");
    let sheet1 = TableVal {
        cols: vec![col("ignored", ScalarTy::Text)],
        rows: vec![row(vec![Val::Text("first".to_string())])],
    };
    let mut sheet2_rows = Vec::new();
    for value in [
        "a@example.com",
        "b@example.com",
        "c@example.com",
        "d@example.com",
        "e@example.com",
    ] {
        sheet2_rows.push(row(vec![
            Val::Text(value.to_string()),
            Val::Text(
                if value.starts_with('a') {
                    "open"
                } else {
                    "closed"
                }
                .to_string(),
            ),
        ]));
    }
    sheet2_rows.extend((0..7).map(|i| {
        row(vec![
            Val::Text(format!("x{i}@example.com")),
            Val::Text(if i % 2 == 0 { "open" } else { "closed" }.to_string()),
        ])
    }));
    let sheet2 = TableVal {
        cols: vec![col("c1", ScalarTy::Text), col("status", ScalarTy::Text)],
        rows: sheet2_rows,
    };
    let xlsx = write_xlsx_sheets(&[
        ("Sheet1".to_string(), sheet1),
        ("Sheet2".to_string(), sheet2),
    ])?;
    fs::write(&path, xlsx).map_err(|e| e.to_string())?;

    let (inf, tv) = read_xlsx_file_untyped(&path, Some("Sheet2"), "SheetTwo")?;
    assert!(inf.cols[0].tags.contains(&"pii".to_string()));
    assert!(tv.cols[0].tags.contains("pii"));
    assert!(inf.cols[0].distinct_sample.is_empty());

    let out = Command::new(env!("CARGO_BIN_EXE_dana"))
        .args([
            "infer-schema",
            path.to_str().ok_or("non-utf8 temp path")?,
            "--sheet",
            "Sheet2",
            "--name=SheetTwo",
            "--format=xlsx",
            "--hints",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let schema_src = String::from_utf8(out.stdout).map_err(|e| e.to_string())?;
    assert!(schema_src.contains("c1: Text [pii]"), "{schema_src}");
    assert!(
        schema_src.contains("status: Text where .in?([\"closed\", \"open\"])"),
        "{schema_src}"
    );

    let module_src = format!("module Inferred\n\n{schema_src}");
    let mut sm = SourceMap::new();
    let fid = sm.add_file("inferred.dana", module_src.clone());
    let parsed = parse_module(fid, &module_src).map_err(|d| d.message().to_string())?;
    assert_eq!(format_module(&parsed), module_src);
    let module_path = dir.join("inferred.dana");
    fs::write(&module_path, &module_src).map_err(|e| e.to_string())?;
    let checked = Command::new(env!("CARGO_BIN_EXE_dana"))
        .args(["check", module_path.to_str().ok_or("non-utf8 temp path")?])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    Ok(())
}
