use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};

use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TagSet};
use dana::formats::compress::{CompressionKind, compress_bytes};
use dana::formats::glob::{InstantLoadOpts, LoadedSource, load_instant_source};
use dana::formats::infer::{
    InferredSchema, InferredTy, default_schema_name_from_path, read_csv_file_untyped,
    read_csv_reader_untyped,
};
use dana::formats::json::to_json_compact;
use dana::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, read_parquet_file_untyped,
    write_parquet_bytes_with_options,
};
use dana::formats::time::{parse_decimal_bigint_strict, parse_iso_date, parse_iso_timestamp};
use dana::mcp::{McpConfig, McpServer};
use dana::oracle::value::{TableRow, TableVal, Val, val_eq};
use dana::vm::trace::{StageCache, TraceOpts, trace_pipeline_with_cache};

type TestResult = Result<(), String>;

fn fixture_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("dana_w4_instant_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    fs::write(dir.join("l.csv"), "id,v\n2,a\n10,b\n100,c\n").map_err(|e| e.to_string())?;
    Ok(dir)
}

fn query_stdout(dir: &Path, source: &str, pipeline: &str) -> Result<String, String> {
    let req = QueryRequest {
        source_spec: source.to_string(),
        with_sources: Vec::new(),
        pipeline: pipeline.to_string(),
        format: QueryOutputFormat::Table,
        out_file: None,
        graduate_path: None,
        allowed_show: TagSet::empty(),
        load_opts: InstantLoadOpts::default(),
    };
    execute_query(&req, dir, None).map(|outcome| outcome.stdout)
}

fn query_error(dir: &Path, pipeline: &str) -> Result<String, String> {
    match query_stdout(dir, "l.csv", pipeline) {
        Ok(stdout) => Err(format!("expected a diagnostic, got: {stdout}")),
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

const SAMPLE_ROWS: usize = 10_000;

fn schema_facts(schema: &InferredSchema) -> Vec<(&str, InferredTy, bool, &[String])> {
    schema
        .cols
        .iter()
        .map(|c| (c.name.as_str(), c.ty, c.nullable, c.tags.as_slice()))
        .collect()
}

fn same_load(what: &str, oracle: &(InferredSchema, TableVal), loaded: &LoadedSource) -> TestResult {
    let (want_schema, want) = oracle;
    let got = loaded.table.to_table_val();
    if schema_facts(want_schema) != schema_facts(&loaded.inferred) {
        return Err(format!(
            "{what}: inferred schema differs\n  row loader: {:?}\n  columnar:   {:?}",
            schema_facts(want_schema),
            schema_facts(&loaded.inferred)
        ));
    }
    if want.cols != got.cols {
        return Err(format!(
            "{what}: columns differ\n  row loader: {:?}\n  columnar:   {:?}",
            want.cols, got.cols
        ));
    }
    if want.rows.len() != got.rows.len() {
        return Err(format!(
            "{what}: row loader has {} rows, columnar has {}",
            want.rows.len(),
            got.rows.len()
        ));
    }
    for (i, (w, g)) in want.rows.iter().zip(&got.rows).enumerate() {
        let same = w.cells.len() == g.cells.len()
            && w.cells.iter().zip(&g.cells).all(|(a, b)| val_eq(a, b));
        if !same {
            return Err(format!(
                "{what}: row {} differs\n  row loader: {:?}\n  columnar:   {:?}",
                i + 1,
                w.cells,
                g.cells
            ));
        }
    }
    Ok(())
}

fn csv_parity(dir: &Path, file: &str, bytes: &[u8]) -> Result<TableVal, String> {
    let path = dir.join(file);
    fs::write(&path, bytes).map_err(|e| e.to_string())?;
    let oracle = read_csv_file_untyped(&path, &default_schema_name_from_path(&path), None)?;
    let loaded = load_instant_source(file, dir, &InstantLoadOpts::default())?;
    same_load(file, &oracle, &loaded)?;
    Ok(oracle.1)
}

fn csv_text(header: &str, rows: usize, row: impl Fn(usize) -> String) -> String {
    let mut out = format!("{header}\n");
    for i in 1..=rows {
        out.push_str(&row(i));
        out.push('\n');
    }
    out
}

fn types(tv: &TableVal) -> Vec<String> {
    tv.cols
        .iter()
        .map(|c| format!("{}: {:?}", c.name, c.ty))
        .collect()
}

fn assert_cell(tv: &TableVal, row: usize, col: usize, want: &Val) -> TestResult {
    let got = tv
        .rows
        .get(row - 1)
        .and_then(|r| r.cells.get(col))
        .ok_or_else(|| format!("no cell at row {row}, column {col}"))?;
    if val_eq(got, want) {
        Ok(())
    } else {
        Err(format!(
            "row {row}, column {col}: got {got:?}, want {want:?}"
        ))
    }
}

fn int(n: i64) -> Val {
    Val::Int(BigInt::from(n))
}

fn text(s: &str) -> Val {
    Val::Text(s.to_string())
}

fn some(v: Val) -> Val {
    Val::OptSome(Box::new(v))
}

fn dec(s: &str) -> Result<Val, String> {
    parse_decimal_bigint_strict(s)
        .map(Val::Decimal)
        .map_err(|e| e.to_string())
}

fn float(f: f64) -> Val {
    Val::Float(Float64::from_f64(f))
}

fn date(s: &str) -> Result<Val, String> {
    parse_iso_date(s)
        .map(|d| Val::Date(BigInt::from(d)))
        .map_err(|e| e.to_string())
}

fn timestamp(s: &str) -> Result<Val, String> {
    parse_iso_timestamp(s)
        .map(|t| Val::Timestamp(BigInt::from(t)))
        .map_err(|e| e.to_string())
}

#[test]
fn clean_file_loads_every_scalar_type_like_the_row_loader() -> TestResult {
    let dir = fixture_dir("clean")?;
    let tv = csv_parity(
        &dir,
        "clean.csv",
        b"i,d,f,t,day,at,ok\n1,1.50,1e3,west,2025-01-02,2025-01-02T03:04:05Z,true\n-2,3,2.5,east,2024-02-29,2024-02-29 23:59:59.5+02:00,FALSE\n",
    )?;
    assert_eq!(
        types(&tv),
        [
            "i: Int",
            "d: Decimal",
            "f: Float",
            "t: Text",
            "day: Date",
            "at: Timestamp",
            "ok: Bool"
        ]
    );
    for (col, want) in [
        int(-2),
        dec("3")?,
        float(2.5),
        text("east"),
        date("2024-02-29")?,
        timestamp("2024-02-29T21:59:59.5Z")?,
        Val::Bool(false),
    ]
    .iter()
    .enumerate()
    {
        assert_cell(&tv, 2, col, want)?;
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn a_cell_after_the_sample_widens_its_column_like_the_row_loader() -> TestResult {
    let dir = fixture_dir("widen")?;

    let int_then_decimal = csv_text("n", 60_000, |i| {
        if i == 50_000 {
            "1.5".to_string()
        } else {
            i.to_string()
        }
    });
    let tv = csv_parity(&dir, "int_then_decimal.csv", int_then_decimal.as_bytes())?;
    assert_eq!(types(&tv), ["n: Decimal"]);
    assert_eq!(tv.rows.len(), 60_000);
    assert_cell(&tv, 1, 0, &dec("1")?)?;
    assert_cell(&tv, 50_000, 0, &dec("1.5")?)?;
    assert_cell(&tv, 60_000, 0, &dec("60000")?)?;

    let late_leading_zero = csv_text("zip", 25_000, |i| {
        if i == 20_000 {
            "00501".to_string()
        } else {
            (10_000 + i).to_string()
        }
    });
    let tv = csv_parity(&dir, "late_leading_zero.csv", late_leading_zero.as_bytes())?;
    assert_eq!(types(&tv), ["zip: Text"]);
    assert_cell(&tv, 1, 0, &text("10001"))?;
    assert_cell(&tv, 20_000, 0, &text("00501"))?;

    let late_non_date = csv_text("day", 12_500, |i| {
        if i == 12_000 {
            "n/a".to_string()
        } else {
            "2025-01-02".to_string()
        }
    });
    let tv = csv_parity(&dir, "late_non_date.csv", late_non_date.as_bytes())?;
    assert_eq!(types(&tv), ["day: Text"]);
    assert_cell(&tv, 1, 0, &text("2025-01-02"))?;
    assert_cell(&tv, 12_000, 0, &text("n/a"))?;

    let late_blank = csv_text("id,n", 10_500, |i| {
        if i == 10_001 {
            format!("{i},")
        } else {
            format!("{i},{i}")
        }
    });
    let tv = csv_parity(&dir, "late_blank.csv", late_blank.as_bytes())?;
    assert_eq!(types(&tv), ["id: Int", "n: Option(Int)"]);
    assert_cell(&tv, 1, 1, &some(int(1)))?;
    assert_cell(&tv, 10_001, 1, &Val::OptNone)?;

    let blank_then_int = csv_text("id,n", 12_500, |i| {
        if i < 12_000 {
            format!("{i},")
        } else {
            format!("{i},{i}")
        }
    });
    let tv = csv_parity(&dir, "blank_then_int.csv", blank_then_int.as_bytes())?;
    assert_eq!(types(&tv), ["id: Int", "n: Option(Int)"]);
    assert_cell(&tv, 1, 1, &Val::OptNone)?;
    assert_cell(&tv, 12_000, 1, &some(int(12_000)))?;

    let two_misfits_in_one_row = csv_text("a,b,c", 10_500, |i| {
        if i == 10_200 {
            "x,2.5,7".to_string()
        } else {
            format!("{i},{i},{i}")
        }
    });
    let tv = csv_parity(
        &dir,
        "two_misfits_in_one_row.csv",
        two_misfits_in_one_row.as_bytes(),
    )?;
    assert_eq!(types(&tv), ["a: Text", "b: Decimal", "c: Int"]);
    assert_cell(&tv, 10_200, 0, &text("x"))?;
    assert_cell(&tv, 10_200, 1, &dec("2.5")?)?;
    assert_cell(&tv, 10_500, 0, &text("10500"))?;
    assert_cell(&tv, 10_500, 1, &dec("10500")?)?;

    let decimal_past_128_bits = csv_text("d", 10_500, |i| {
        if i == 10_400 {
            "340282366920938463463374607431768211456.5".to_string()
        } else {
            "1.5".to_string()
        }
    });
    let tv = csv_parity(
        &dir,
        "decimal_past_128_bits.csv",
        decimal_past_128_bits.as_bytes(),
    )?;
    assert_eq!(types(&tv), ["d: Float"]);
    assert_cell(&tv, 1, 0, &float(1.5))?;
    assert_cell(&tv, 10_400, 0, &float(2f64.powi(128)))?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn every_late_token_types_each_sampled_column_like_the_row_loader() -> TestResult {
    let sampled = [
        "7",
        "1.5",
        "1e3",
        "true",
        "2025-01-02",
        "2025-01-02T03:04:05Z",
        "abc",
        "",
    ];
    let late = [
        "7",
        "-3",
        "+12",
        "007",
        "-01",
        "0",
        "1.5",
        "2.",
        ".5",
        "1.0000000000000000001",
        "9223372036854775808",
        "170141183460469231731.5",
        "1e3",
        "inf",
        "NaN",
        "TRUE",
        "yes",
        "2025-01-02",
        "2025-01-02T03:04:05Z",
        "2025-13-01",
        " 42 ",
        "abc",
        "",
        "  ",
        "00.5",
        "-0",
        "-.5",
        "1_000",
        "5E-1",
        " TRUE ",
        "2025-01-02 03:04:05+02:00",
        "2025-01-02T03:04:05",
        "2024-02-30",
    ];
    let header: Vec<String> = (0..sampled.len() * late.len())
        .map(|c| format!("c{c}"))
        .collect();
    let sample_row = sampled
        .iter()
        .flat_map(|s| std::iter::repeat_n(*s, late.len()))
        .collect::<Vec<_>>()
        .join(",");
    let late_row = std::iter::repeat_n(late.join(","), sampled.len())
        .collect::<Vec<_>>()
        .join(",");
    let body = csv_text(&header.join(","), SAMPLE_ROWS + 2, |i| {
        if i == SAMPLE_ROWS + 1 {
            late_row.clone()
        } else {
            sample_row.clone()
        }
    });

    let dir = fixture_dir("tokens")?;
    let tv = csv_parity(&dir, "tokens.csv", body.as_bytes())?;
    assert_eq!(tv.cols.len(), sampled.len() * late.len());
    assert_eq!(tv.rows.len(), SAMPLE_ROWS + 2);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn date_cells_in_a_timestamp_column_load_as_midnight_timestamps() -> TestResult {
    let dir = fixture_dir("date_in_ts")?;
    let tv = csv_parity(
        &dir,
        "mixed.csv",
        b"at,maybe\n2025-01-02T03:04:05Z,2025-01-02T03:04:05Z\n2025-01-03,\n2025-01-04T00:00:00Z,2025-01-05\n",
    )?;
    assert_eq!(types(&tv), ["at: Timestamp", "maybe: Option(Timestamp)"]);
    assert_cell(&tv, 2, 0, &timestamp("2025-01-03T00:00:00Z")?)?;
    assert_cell(&tv, 3, 1, &some(timestamp("2025-01-05T00:00:00Z")?))?;

    let late_date = csv_text("at", SAMPLE_ROWS + 5, |i| {
        if i == SAMPLE_ROWS + 3 {
            "2025-01-03".to_string()
        } else {
            "2025-01-02T03:04:05Z".to_string()
        }
    });
    let tv = csv_parity(&dir, "late_date.csv", late_date.as_bytes())?;
    assert_eq!(types(&tv), ["at: Timestamp"]);
    assert_cell(&tv, SAMPLE_ROWS + 3, 0, &timestamp("2025-01-03T00:00:00Z")?)?;
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn ragged_rows_and_renamed_headers_match_the_row_loader() -> TestResult {
    let dir = fixture_dir("ragged")?;

    let tv = csv_parity(&dir, "ragged.csv", b"a,b,c\n1,2\n3,4,5,6\n")?;
    assert_eq!(types(&tv), ["a: Int", "b: Int", "c: Option(Int)"]);
    assert_cell(&tv, 1, 2, &Val::OptNone)?;
    assert_cell(&tv, 2, 2, &some(int(5)))?;
    assert_eq!(tv.rows[1].cells.len(), 3);

    let tv = csv_parity(
        &dir,
        "headers.csv",
        b"Order ID,Order ID,where,2024 total,\nA-1,7,x,1.5,\n",
    )?;
    assert_eq!(
        types(&tv),
        [
            "order_id: Text",
            "order_id_: Int",
            "where_col: Text",
            "col_4: Decimal",
            "col_5: Option(Text)"
        ]
    );
    assert_cell(&tv, 1, 0, &text("A-1"))?;
    assert_cell(&tv, 1, 1, &int(7))?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn quoted_newlines_tsv_gzip_and_stdin_match_the_row_loader() -> TestResult {
    let dir = fixture_dir("framing")?;

    let quoted = b"id,note\n1,\"line one\nline two\"\n2,\"said \"\"hi\"\", twice\"\n";
    let tv = csv_parity(&dir, "quoted.csv", quoted)?;
    assert_cell(&tv, 1, 1, &text("line one\nline two"))?;
    assert_cell(&tv, 2, 1, &text("said \"hi\", twice"))?;
    assert_cell(&tv, 2, 0, &int(2))?;

    let tv = csv_parity(&dir, "tabs.tsv", b"id\tname\n1\ta,b\n2\tc\n")?;
    assert_eq!(types(&tv), ["id: Int", "name: Text"]);
    assert_cell(&tv, 1, 1, &text("a,b"))?;

    let widening = csv_text("n,zip", SAMPLE_ROWS + 50, |i| {
        if i == SAMPLE_ROWS + 20 {
            "1.5,00501".to_string()
        } else {
            format!("{i},{}", 10_000 + i)
        }
    });
    let gz =
        compress_bytes(widening.as_bytes(), CompressionKind::Gzip).map_err(|e| e.to_string())?;
    let tv = csv_parity(&dir, "widening.csv.gz", &gz)?;
    assert_eq!(types(&tv), ["n: Decimal", "zip: Text"]);
    assert_eq!(tv.rows.len(), SAMPLE_ROWS + 50);
    assert_cell(&tv, 1, 1, &text("10001"))?;

    let oracle = read_csv_reader_untyped(Cursor::new(widening.as_bytes()), "Stdin", b',', "stdin")?;
    let loaded = load_instant_source(
        "-",
        &dir,
        &InstantLoadOpts {
            stdin_bytes: Some(widening.into_bytes()),
            ..InstantLoadOpts::default()
        },
    )?;
    same_load("stdin", &oracle, &loaded)?;
    assert_eq!(types(&oracle.1), ["n: Decimal", "zip: Text"]);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn header_only_and_empty_files_match_the_row_loader() -> TestResult {
    let dir = fixture_dir("edges")?;

    let tv = csv_parity(&dir, "header_only.csv", b"id,name\n")?;
    assert_eq!(types(&tv), ["id: Text", "name: Text"]);
    assert!(tv.rows.is_empty());

    let tv = csv_parity(&dir, "one_column.csv", b"n\n1\n\n3\n")?;
    assert_eq!(types(&tv), ["n: Option(Int)"]);
    assert_eq!(tv.rows.len(), 3);
    assert_cell(&tv, 2, 0, &Val::OptNone)?;

    let empty = dir.join("empty.csv");
    fs::write(&empty, b"").map_err(|e| e.to_string())?;
    let want = read_csv_file_untyped(&empty, "Empty", None)
        .map(|_| ())
        .err();
    let got = load_instant_source("empty.csv", &dir, &InstantLoadOpts::default())
        .map(|_| ())
        .err();
    assert_eq!(
        want,
        Some(format!("cannot read empty CSV file `{}`", empty.display()))
    );
    assert_eq!(got, want);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn sensitive_columns_get_the_same_tags_and_stay_redacted() -> TestResult {
    let dir = fixture_dir("tags")?;
    let tagged = |tv: &TableVal| -> Vec<String> {
        tv.cols
            .iter()
            .map(|c| format!("{}:[{}]", c.name, c.tags.elems().join(",")))
            .collect()
    };

    let obfuscated = concat!(
        "c1,c2,c3,c4\n",
        "a@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,1\n",
        "b@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,2\n",
        "c@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,3\n",
        "d@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,4\n",
        "e@example.com,4111 1111 1111 1111,sk_live_1234567890abcdef,5\n"
    );
    let tv = csv_parity(&dir, "obfuscated.csv", obfuscated.as_bytes())?;
    assert_eq!(
        tagged(&tv),
        ["c1:[pii]", "c2:[financial]", "c3:[secret]", "c4:[]"]
    );

    let metrics = "id,status,balance\n1,open,0.5\n2,closed,1.5\n3,open,2.5\n4,closed,3.5\n5,open,4.5\n6,closed,5.5\n";
    let tv = csv_parity(&dir, "metrics.csv", metrics.as_bytes())?;
    assert_eq!(tagged(&tv), ["id:[]", "status:[]", "balance:[]"]);

    let detectors = concat!(
        "c1,c2,c3,c5,c9,provider,student_id,diagnosis_code,client_secret\n",
        "a@example.com,123-45-6789,555-123-4567,GB29 NWBK 6016 1331 9268 19,E11.9,1234567893,s1,x,k1\n",
        "bob.smith@test.org,234-56-7890,(555) 123-4567,GB29 NWBK 6016 1331 9268 19,I10,1234567893,s2,y,k2\n",
        "not an email,none,x,GB29 NWBK 6016 1331 9268 19,A10,1234567893,s3,z,k3\n",
        "carol@example.net,x,y,GB29 NWBK 6016 1331 9268 19,notes,1234567893,s4,w,k4\n",
        "dave@example.net,x,z,GB29 NWBK 6016 1331 9268 19,notes,1234567893,s5,v,k5\n"
    );
    let tv = csv_parity(&dir, "detectors.csv", detectors.as_bytes())?;
    assert_eq!(
        tagged(&tv),
        [
            "c1:[pii]",
            "c2:[pii]",
            "c3:[pii]",
            "c5:[financial]",
            "c9:[health]",
            "provider:[health]",
            "student_id:[pii]",
            "diagnosis_code:[health]",
            "client_secret:[secret]"
        ]
    );

    let late_emails = csv_text("id,contact", 2_048 + 2_000, |i| {
        if i <= 2_048 {
            format!("{i},n/a")
        } else {
            format!("{i},user{i}@example.com")
        }
    });
    let tv = csv_parity(&dir, "late_emails.csv", late_emails.as_bytes())?;
    assert_eq!(tagged(&tv), ["id:[]", "contact:[]"]);

    let shown = query_stdout(&dir, "obfuscated.csv", "|> limit(2)")?;
    assert!(shown.contains("[REDACTED:pii]"), "{shown}");
    assert!(shown.contains("[REDACTED:financial]"), "{shown}");
    assert!(!shown.contains("a@example.com"), "{shown}");
    assert!(!shown.contains("4111"), "{shown}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn parquet_files_load_like_the_row_reader() -> TestResult {
    let col = |name: &str, ty: ScalarTy| ColSpec {
        name: name.to_string(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    };
    let opt = |ty: ScalarTy| ScalarTy::Option(Box::new(ty));
    let row = |i: i64, email: &str, total: &str, note: Val| -> Result<TableRow, String> {
        Ok(TableRow {
            cells: vec![
                int(i),
                text(email),
                dec(total)?,
                note,
                Val::Bool(i % 2 == 0),
                some(float(0.5 * i as f64)),
                date("2026-10-01")?,
                timestamp("2026-10-01T12:34:56.123456Z")?,
                Val::Bytes(vec![0x00, 0xDE, 0xAD]),
            ],
            group_meta: None,
        })
    };
    let table = TableVal {
        cols: vec![
            col("Order ID", ScalarTy::Int),
            col("Contact", ScalarTy::Text),
            col("order.total", ScalarTy::Decimal),
            col("note", opt(ScalarTy::Text)),
            col("ok", ScalarTy::Bool),
            col("ratio", opt(ScalarTy::Float)),
            col("day", ScalarTy::Date),
            col("at", ScalarTy::Timestamp),
            col("raw", ScalarTy::Bytes),
        ],
        rows: vec![
            row(
                1,
                "a@example.com",
                "123456789012345.123456789012345678",
                Val::OptNone,
            )?,
            row(
                2,
                "b@example.com",
                "-0.000000000000000001",
                some(text("present")),
            )?,
            row(3, "c@example.com", "0.00", some(text("ok")))?,
        ],
    };

    let dir = fixture_dir("parquet")?;
    for (file, compression, row_group_rows) in [
        ("plain.parquet", ParquetCompression::Uncompressed, 1024),
        ("gzip.parquet", ParquetCompression::Gzip, 1024),
        ("zstd_two_groups.parquet", ParquetCompression::Zstd, 2),
    ] {
        let bytes = write_parquet_bytes_with_options(
            &table,
            ParquetWriteOptions {
                compression,
                row_group_rows,
            },
        )?;
        let path = dir.join(file);
        fs::write(&path, bytes).map_err(|e| e.to_string())?;
        let oracle = read_parquet_file_untyped(&path, &default_schema_name_from_path(&path))?;
        let loaded = load_instant_source(file, &dir, &InstantLoadOpts::default())?;
        same_load(file, &oracle, &loaded)?;
        assert_eq!(
            types(&oracle.1),
            [
                "order_id: Int",
                "contact: Text",
                "order_total: Decimal",
                "note: Option(Text)",
                "ok: Bool",
                "ratio: Option(Float)",
                "day: Date",
                "at: Timestamp",
                "raw: Bytes"
            ]
        );
        assert!(oracle.1.cols[1].tags.contains("pii"));
        assert_eq!(oracle.1.rows.len(), 3);
    }

    let shown = query_stdout(
        &dir,
        "plain.parquet",
        "|> where(.order_id >= 2) |> select(.order_id, .contact, .order_total)",
    )?;
    assert!(shown.contains("-0.000000000000000001"), "{shown}");
    assert!(shown.contains("[REDACTED:pii]"), "{shown}");
    assert!(!shown.contains("b@example.com"), "{shown}");
    assert!(!shown.contains("123456789012345"), "{shown}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn peek_column_after(
    dir: &Path,
    file: &str,
    keys: &str,
    col: usize,
) -> Result<Vec<String>, String> {
    let loaded = load_instant_source(file, dir, &InstantLoadOpts::default())?;
    let mut input = Cursor::new(format!("{keys}q").into_bytes());
    let mut screen = Vec::new();
    dana::cli::peek::run_peek_with_io(
        &loaded,
        &TagSet::empty(),
        None,
        100,
        30,
        &mut input,
        &mut screen,
    )?;
    let text = String::from_utf8(screen).map_err(|e| e.to_string())?;
    let frame = text.rsplit("\x1b[2J\x1b[H").next().unwrap_or_default();
    Ok(frame
        .lines()
        .skip_while(|line| !line.starts_with("| -"))
        .skip(1)
        .filter_map(|line| line.split('|').nth(col + 1))
        .map(|cell| cell.trim().to_string())
        .collect())
}

#[test]
fn peek_sorts_each_column_by_its_type() -> TestResult {
    let dir = fixture_dir("peek_sort")?;
    fs::write(
        dir.join("sort.csv"),
        "id,ticket,day,at,note\n\
         100,1234567890123456788,2024-03-01,2025-01-02T03:04:05Z,pear\n\
         2,1234567890123456789,2023-12-25,2025-01-02T03:04:05.5Z,\n\
         10,1234567890123456787,2024-01-15,2025-01-02T03:04:04Z,apple\n",
    )
    .map_err(|e| e.to_string())?;

    for (keys, col, want) in [
        ("s", 0, ["2", "10", "100"]),
        ("ss", 0, ["100", "10", "2"]),
        (
            "ls",
            1,
            [
                "1234567890123456787",
                "1234567890123456788",
                "1234567890123456789",
            ],
        ),
        ("lls", 2, ["2023-12-25", "2024-01-15", "2024-03-01"]),
        (
            "llls",
            3,
            [
                "2025-01-02T03:04:04Z",
                "2025-01-02T03:04:05Z",
                "2025-01-02T03:04:05.5Z",
            ],
        ),
        ("lllls", 4, ["none", "apple", "pear"]),
    ] {
        assert_eq!(
            peek_column_after(&dir, "sort.csv", keys, col)?,
            want,
            "keys {keys:?}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn diff_text(dir: &Path, left: &str, right: &str, key: &str) -> Result<String, String> {
    let opts = InstantLoadOpts::default();
    let left = load_instant_source(left, dir, &opts)?;
    let right = load_instant_source(right, dir, &opts)?;
    let report = dana::cli::diff::diff_datasets(&left, &right, Some(key), &TagSet::empty())?;
    Ok(dana::cli::diff::render_dataset_diff(
        &report,
        dana::cli::diff::DiffFormat::Terminal,
    ))
}

fn write_csv(dir: &Path, name: &str, text: &str) -> TestResult {
    fs::write(dir.join(name), text).map_err(|e| e.to_string())
}

#[test]
fn diff_lists_keys_in_type_order() -> TestResult {
    let dir = fixture_dir("diff_order")?;

    write_csv(&dir, "r.csv", "id,v\n2,x\n10,y\n100,z\n")?;
    let filed = diff_text(&dir, "l.csv", "r.csv", "id")?;
    assert!(
        filed.contains(
            "Row diff: +0 inserted, -0 deleted, ~3 updated\n  \
             ~ key=2: v: a -> x\n  ~ key=10: v: b -> y\n  ~ key=100: v: c -> z\n"
        ),
        "{filed}"
    );

    write_csv(&dir, "l2.csv", "id,v\n100,c\n7,d\n2,a\n10,b\n")?;
    write_csv(&dir, "r2.csv", "id,v\n30,n\n2,x\n4,m\n10,b\n100,z\n")?;
    let mixed = diff_text(&dir, "l2.csv", "r2.csv", "id")?;
    assert!(
        mixed.contains(
            "Row diff: +2 inserted, -1 deleted, ~2 updated\n  \
             ~ key=2: v: a -> x\n  - key=7\n  ~ key=100: v: c -> z\n  + key=4\n  + key=30\n"
        ),
        "{mixed}"
    );

    write_csv(
        &dir,
        "ld.csv",
        "day,v\n2025-11-01,a\n2025-02-10,b\n2024-12-31,c\n",
    )?;
    write_csv(
        &dir,
        "rd.csv",
        "day,v\n2025-11-01,x\n2025-02-10,y\n2024-12-31,z\n",
    )?;
    let dated = diff_text(&dir, "ld.csv", "rd.csv", "day")?;
    assert!(
        dated.contains(
            "  ~ key=2024-12-31: v: c -> z\n  ~ key=2025-02-10: v: b -> y\n  \
             ~ key=2025-11-01: v: a -> x\n"
        ),
        "{dated}"
    );

    write_csv(
        &dir,
        "l40.csv",
        &csv_text("id,v", 40, |i| format!("{},a", 41 - i)),
    )?;
    write_csv(
        &dir,
        "r40.csv",
        &csv_text("id,v", 40, |i| format!("{},b", 41 - i)),
    )?;
    let capped = diff_text(&dir, "l40.csv", "r40.csv", "id")?;
    let first_fifteen: String = (1..=15)
        .map(|k| format!("  ~ key={k}: v: a -> b\n"))
        .collect();
    assert!(
        capped.contains(&format!(
            "Row diff: +0 inserted, -0 deleted, ~40 updated\n{first_fifteen}Statistical drift:"
        )),
        "{capped}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn diff_refuses_a_key_that_is_not_unique() -> TestResult {
    let dir = fixture_dir("diff_dup")?;
    write_csv(&dir, "a.csv", "id,v\n4101,a\n7707,b\n")?;
    write_csv(&dir, "b.csv", "id,v\n4101,a\n7707,b\n7707,c\n7707,d\n")?;
    write_csv(&dir, "c.csv", "id,v\n4101,a\n7707,b\n4101,c\n")?;
    write_csv(&dir, "d.csv", "id,v\n7707,b\n7707,c\n9909,d\n9909,e\n")?;

    for (left, right, repeats) in [
        (
            "a.csv",
            "b.csv",
            "2 row(s) repeat an earlier key in the right source",
        ),
        (
            "c.csv",
            "d.csv",
            "1 row(s) repeat an earlier key in the left source, \
             2 row(s) repeat an earlier key in the right source",
        ),
    ] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_dana"))
            .args(["diff", left, right, "--key", "id"])
            .current_dir(&dir)
            .output()
            .map_err(|e| e.to_string())?;
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("dana diff: key column `id` is not unique: {repeats}\n")
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn diff_matches_an_int_key_to_a_decimal_key_by_value() -> TestResult {
    let dir = fixture_dir("diff_widen")?;
    write_csv(&dir, "ints.csv", "id,v\n1,a\n2,b\n3,c\n")?;
    write_csv(&dir, "decimals.csv", "id,v\n1,a\n2.0,B\n3.5,c\n")?;

    let text = diff_text(&dir, "ints.csv", "decimals.csv", "id")?;
    assert!(
        text.contains(
            "Row diff: +1 inserted, -1 deleted, ~1 updated\n  \
             ~ key=2: v: b -> B\n  - key=3\n  + key=3.5\n"
        ),
        "{text}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn diff_redacts_a_tagged_key_column() -> TestResult {
    let dir = fixture_dir("diff_tagged")?;
    write_csv(
        &dir,
        "before.csv",
        "email,v\nann@example.com,1\nbob@example.com,2\n",
    )?;
    write_csv(
        &dir,
        "after.csv",
        "email,v\nann@example.com,1\nbob@example.com,3\ncat@example.com,4\n",
    )?;

    let text = diff_text(&dir, "before.csv", "after.csv", "email")?;
    assert!(
        text.contains(
            "Row diff: +1 inserted, -0 deleted, ~1 updated\n  \
             ~ key=[REDACTED:pii]: v: 2 -> 3\n  + key=[REDACTED:pii]\n"
        ),
        "{text}"
    );
    assert!(!text.contains("@example.com"), "{text}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
