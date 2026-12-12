#![forbid(unsafe_code)]

mod common;
use common::repo_root;
use dana_core::frontend::{check_source, format_source, parse_source};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::encode;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn sorted_dana_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut paths = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|s| s.to_str()) == Some("dana") {
            paths.push(p);
        }
    }
    paths.sort();
    Ok(paths)
}

fn extract_doc_snippets(path: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let path_str = path.display();
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim_start_matches(|c: char| c.is_whitespace() || c == '>');
        let fence_ch = if trimmed.starts_with("```") {
            Some('`')
        } else if trimmed.starts_with("~~~") {
            Some('~')
        } else {
            None
        };
        if let Some(ch) = fence_ch {
            let count = trimmed.chars().take_while(|&c| c == ch).count();
            let after = trimmed[count..].trim_start();
            let is_dana = after.len() >= 4
                && after[..4].eq_ignore_ascii_case("dana")
                && after[4..].chars().next().is_none_or(|c| c.is_whitespace());
            if is_dana {
                let mut end = None;
                for (j, line) in lines.iter().enumerate().skip(i + 1) {
                    let t = line.trim();
                    if t.len() >= count && t.chars().all(|c| c == ch) {
                        end = Some(j);
                        break;
                    }
                }
                let j = end.ok_or_else(|| format!("{path_str}:{}: unclosed fence", i + 1))?;
                out.push((
                    format!("{path_str}:{}", i + 1),
                    lines[i + 1..j].join("\n").into_bytes(),
                ));
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
    if out.is_empty() {
        return Err(format!("{path_str}: missing Dana snippets"));
    }
    Ok(out)
}

fn check_with_bison(bin: &Path, bytes: &[u8]) -> Result<bool, String> {
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| e.to_string())?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(bytes).map_err(|e| e.to_string())?;
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    Ok(status.success())
}

fn assert_parser_and_formatter(
    name: &str,
    bytes: &[u8],
    bison: Option<&Path>,
) -> Result<(), String> {
    if let Some(bin) = bison {
        let bison_ok = check_with_bison(bin, bytes)?;
        if !bison_ok {
            return Err(format!("Bison reference unexpectedly rejected {name}"));
        }
    }
    parse_source(bytes).map_err(|d| format!("Rust parser rejected {name}: {}", d.render(None)))?;
    let formatted = format_source(bytes)
        .map_err(|d| format!("Formatter rejected {name}: {}", d.render(None)))?;
    let second = format_source(formatted.as_bytes())
        .map_err(|d| format!("Second format rejected {name}: {}", d.render(None)))?;
    assert_eq!(formatted, second, "Formatter not idempotent on {name}");
    parse_source(formatted.as_bytes()).map_err(|d| {
        format!(
            "Rust parser rejected formatted output of {name}: {}",
            d.render(None)
        )
    })?;
    if let Some(bin) = bison {
        assert!(
            check_with_bison(bin, formatted.as_bytes())?,
            "Bison reference rejected formatted output of {name}"
        );
    }
    Ok(())
}

#[test]
fn fixture_width_errors_mark_the_bad_row_and_count_its_cells() -> Result<(), String> {
    for (literal, marker, detail) in [
        (
            "| id | qty |\n| --- |\n| 7 | 5 |",
            "| --- |",
            "Expected 2 separator cells, found 1.",
        ),
        (
            "| id | | --- | --- |",
            "| --- | --- |",
            "Expected 1 separator cell, found 2.",
        ),
        (
            "| id | qty |\n| --- | --- |\n| 7 |\n| 9 | 2 |",
            "| 7 |",
            "In data row 1, expected 2 cells, found 1.",
        ),
        (
            "| id | | --- | | 1 | | 7 |\n8 |",
            "| 7 |",
            "In data row 2, expected 1 cell, found 2.",
        ),
    ] {
        for site in [
            "fake_file(rows, LITERAL) assert true",
            "fake_db(rows, LITERAL) assert true",
            "assert table(rows) == LITERAL",
        ] {
            let src = format!("test \"fixture\" {{ {site} }}")
                .replace("LITERAL", &format!("table {{ {literal} }}"));
            let error = parse_source(src.as_bytes())
                .err()
                .ok_or("accepted wrong width")?;
            let span = error.span.ok_or("missing table location")?;
            assert_eq!(span.start, src.find(marker).ok_or("missing test marker")?);
            assert_eq!(&src[span.start..span.end], "|");
            assert_eq!(error.code, "E0002");
            assert_eq!(error.detail.as_ref().map(|s| s.as_str()), Some(detail));
            assert!(error.render(Some(&src)).contains(detail));
        }
    }
    Ok(())
}

#[test]
fn table_syntax_hints_preserve_the_diagnostic_and_give_a_parseable_repair() -> Result<(), String> {
    let example = "table { | id | | --- | | 1 | }";
    for (literal, expected) in [
        ("missing", "expected 'table'"),
        ("table { id | }", "expected '|'"),
        ("table { | id | | 1 | }", "expected '---'"),
        (
            "table { | id | name | | --- | }",
            "table separator width does not match header width",
        ),
        (
            "table { | id | | --- | | 1 | 2 | }",
            "table row width does not match header width",
        ),
    ] {
        for site in [
            "fake_db(rows, LITERAL) assert true",
            "fake_file(rows, LITERAL) assert true",
            "assert table(rows) == LITERAL",
        ] {
            let program = format!("test \"fixture\" {{ {site} }}");
            let source = program.replace("LITERAL", literal);
            let err = parse_source(source.as_bytes())
                .err()
                .ok_or("invalid table accepted")?;
            assert_eq!(err.code, "E0002");
            assert_eq!(err.message, expected);
            assert!(err.span.is_some());
            let hint = err.hint.ok_or("missing table hint")?;
            assert!(hint.contains(example));
            assert!(!hint.contains("rows"));
            parse_source(program.replace("LITERAL", example).as_bytes())
                .map_err(|d| d.render(None))?;
        }
    }
    for source in [
        "test \"fixture\" { assert table(rows) == table { | id | | --- | | ) | } }",
        "test \"fixture\" { assert true",
    ] {
        let err = parse_source(source.as_bytes())
            .err()
            .ok_or("invalid source accepted")?;
        assert_eq!(err.code, "E0002");
        assert!(err.hint.is_none());
    }
    Ok(())
}

#[test]
fn parser_and_formatter_match_grammar_corpus() -> Result<(), String> {
    let root = repo_root();
    let bison_path = root.join("build/grammar/parse");
    let require_bison = std::env::var_os("DANA_REQUIRE_BISON").is_some_and(|v| !v.is_empty());
    if require_bison && !bison_path.exists() {
        return Err("build/grammar/parse missing while DANA_REQUIRE_BISON is set".into());
    }
    let bison = bison_path.exists().then_some(bison_path.as_path());
    if bison.is_none() {
        eprintln!("note: skipping Bison binary parity check (build/grammar/parse not built)");
    }

    let examples = sorted_dana_files(&root.join("examples"))?;
    assert!(!examples.is_empty());
    for p in &examples {
        let bytes = fs::read(p).map_err(|e| e.to_string())?;
        assert_parser_and_formatter(&p.display().to_string(), &bytes, bison)?;
    }

    let good = sorted_dana_files(&root.join("grammar/tests/good"))?;
    assert!(!good.is_empty());
    for p in &good {
        let bytes = fs::read(p).map_err(|e| e.to_string())?;
        assert_parser_and_formatter(&p.display().to_string(), &bytes, bison)?;
    }

    for doc in ["README.md", "docs/REFERENCE.md"] {
        for (label, bytes) in extract_doc_snippets(&root.join(doc))? {
            assert_parser_and_formatter(&label, &bytes, bison)?;
        }
    }

    let bad = sorted_dana_files(&root.join("grammar/tests/bad"))?;
    assert!(!bad.is_empty());
    for p in &bad {
        let bytes = fs::read(p).map_err(|e| e.to_string())?;
        if let Some(bin) = bison {
            assert!(
                !check_with_bison(bin, &bytes)?,
                "Bison accepted bad fixture {}",
                p.display()
            );
        }
        assert!(
            parse_source(&bytes).is_err(),
            "Rust parser accepted bad fixture {}",
            p.display()
        );
    }

    let mut invalid: Vec<Vec<u8>> = (0u8..32)
        .filter(|c| !matches!(c, 9 | 10 | 13))
        .map(|c| vec![c])
        .collect();
    invalid.extend([
        vec![0x7f],
        vec![0x80],
        vec![0xc0, 0xaf],
        vec![0xed, 0xa0, 0x80],
        vec![0xf4, 0x90, 0x80, 0x80],
        vec![0xe2, 0x82],
    ]);
    let scalars = [
        0x85u32, 0xAD, 0x34F, 0x61C, 0x115F, 0x17B4, 0x180B, 0x200B, 0x200D, 0x2028, 0x202E,
        0x2060, 0x2066, 0x3164, 0xFE00, 0xFEFF, 0xFFA0, 0xFFF0, 0x1BCA0, 0x1D173, 0xE0000,
    ];
    for code in scalars {
        let ch = char::from_u32(code).ok_or("bad scalar test constant")?;
        let mut buf = [0u8; 4];
        invalid.push(ch.encode_utf8(&mut buf).as_bytes().to_vec());
    }
    for seq in &invalid {
        let mut program = b"source x = file(\"a".to_vec();
        program.extend_from_slice(seq);
        program.extend_from_slice(b"b\") as A");
        if let Some(bin) = bison {
            assert!(
                !check_with_bison(bin, &program)?,
                "Bison accepted forbidden byte sequence {seq:?}"
            );
        }
        assert!(
            parse_source(&program).is_err(),
            "Rust parser accepted forbidden byte sequence {seq:?}"
        );
    }
    let raw_tab = b"fn f() -> Text { \"a\tb\" }";
    if let Some(bin) = bison {
        assert!(!check_with_bison(bin, raw_tab)?);
    }
    assert!(parse_source(raw_tab).is_err());

    let pol =
        parse_policy(&fs::read(root.join("examples/dana.policy")).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let lock = parse_lock(&fs::read(root.join("examples/schema.lock")).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    for p in &examples {
        let raw = fs::read(p).map_err(|e| e.to_string())?;
        let fmt = format_source(&raw).map_err(|d| d.render(None))?;
        let u1 = check_source(&raw, &pol, Some(&lock)).map_err(|d| d.render(None))?;
        let u2 = check_source(fmt.as_bytes(), &pol, Some(&lock)).map_err(|d| d.render(None))?;
        assert_eq!(
            u1.digest,
            u2.digest,
            "format altered digest on {}",
            p.display()
        );
        assert_eq!(
            encode(&u1.program),
            encode(&u2.program),
            "format altered Core IR on {}",
            p.display()
        );
    }
    Ok(())
}
