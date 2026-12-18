#![forbid(unsafe_code)]

mod common;
use common::repo_root;
use dana_core::discover::lineage::{LineageQuery, column_lineage_json};
use dana_core::frontend::{
    SourceBundle, check_bundle_with_export, check_source, format_source, parse_source,
};
use dana_core::host::{
    lock::parse_lock,
    policy::{intersect_policies, parse_policy},
};
use dana_core::ir::{Target, encode};
use std::collections::BTreeMap;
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

#[test]
fn slice3a_parameterized_paths_wildcards_fn_shadowing_and_semi_anti_lineage() -> Result<(), String>
{
    let job = br#"
param region: Text = "east"
param batch_date: Date = Date("2026-01-15")
schema Row {
  id: Int [pii]
  key(.id)
}
source raw = file("in/${region}/${batch_date}.csv") as Row
sink out = file("out/report_${batch_date}.parquet", private: true, allows: [pii]) from raw.ok
"#;
    let formatted = format_source(job).map_err(|d| d.render(None))?;
    let formatted2 = format_source(formatted.as_bytes()).map_err(|d| d.render(None))?;
    assert_eq!(formatted, formatted2);
    assert!(formatted.contains("file(\"in/${region}/${batch_date}.csv\")"));

    let pol = parse_policy(
        br#"
allow read file "in/*/*.csv" [pii]
allow write file "out/report_*.parquet" [pii]
allow export file "out/report_*.parquet" [pii]
"#,
    )
    .map_err(|e| e.to_string())?;
    let lock = parse_lock(
        br#"
file "in/*/*.csv" {
  row [pii]
  order []
  id: bigint [pii]
  key(.id)
}
"#,
    )
    .map_err(|e| e.to_string())?;

    let mut params = BTreeMap::new();
    params.insert("region".to_owned(), "west".to_owned());
    params.insert("batch_date".to_owned(), "2026-02-01".to_owned());
    let unit = check_bundle_with_export(
        &SourceBundle::unnamed(job.to_vec()),
        &params,
        &pol,
        Some(&lock),
        true,
    )
    .map_err(|d| d.render())?;
    assert!(
        unit.context
            .grants
            .iter()
            .any(|g| matches!(g, dana_core::ir::Grant::AllowRead(Target::File(p), _) if p == "in/west/2026-02-01.csv"))
    );

    for bad_region in ["../etc", "a/b", "a\\b", ".", "..", "e*st", ""] {
        let mut bad_p = params.clone();
        bad_p.insert("region".to_owned(), bad_region.to_owned());
        assert!(
            check_bundle_with_export(
                &SourceBundle::unnamed(job.to_vec()),
                &bad_p,
                &pol,
                Some(&lock),
                true,
            )
            .is_err(),
            "unsafe param fragment {bad_region:?} must be rejected"
        );
    }

    let bad_ext_job = br#"
param ext: Text = "csv"
schema Row { id: Int }
source raw = file("in/data.${ext}") as Row
sink out = stdout from raw
"#;
    assert!(
        check_bundle_with_export(
            &SourceBundle::unnamed(bad_ext_job.to_vec()),
            &BTreeMap::new(),
            &pol,
            Some(&lock),
            false,
        )
        .is_err(),
        "parameterized file extension must be rejected"
    );

    let nullable_param_job = br#"
param region: Text?
schema Row { id: Int }
source raw = file("in/${region}.csv") as Row
sink out = stdout from raw
"#;
    assert!(
        check_bundle_with_export(
            &SourceBundle::unnamed(nullable_param_job.to_vec()),
            &BTreeMap::new(),
            &pol,
            Some(&lock),
            false,
        )
        .is_err(),
        "nullable file path param must be rejected"
    );

    let ambig_pol = parse_policy(
        br#"
allow read file "in/w*/*.csv" [pii]
allow read file "in/*t/*.csv" [pii]
allow write file "out/report_*.parquet" [pii]
allow export file "out/report_*.parquet" [pii]
"#,
    )
    .map_err(|e| e.to_string())?;
    let ambig_err = check_bundle_with_export(
        &SourceBundle::unnamed(job.to_vec()),
        &params,
        &ambig_pol,
        Some(&lock),
        true,
    )
    .err()
    .ok_or("ambiguous wildcard policy must fail closed")?;
    assert!(
        ambig_err
            .diagnostic
            .message
            .contains("ambiguous wildcard policy")
    );

    let ambig_lock = parse_lock(
        br#"
file "in/*t/*.csv" {
  row [pii]
  order []
  id: bigint [pii]
  key(.id)
}
file "in/w*/*.csv" {
  row [pii]
  order []
  id: bigint [pii]
  key(.id)
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let ambig_lock_err = check_bundle_with_export(
        &SourceBundle::unnamed(job.to_vec()),
        &params,
        &pol,
        Some(&ambig_lock),
        true,
    )
    .err()
    .ok_or("ambiguous wildcard schema.lock must fail closed")?;
    assert!(
        ambig_lock_err
            .diagnostic
            .message
            .contains("ambiguous wildcard schema.lock")
    );

    let p_a = parse_policy(
        b"allow read file \"in/special.csv\" [pii, financial]\nallow read file \"in/*.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let p_b = parse_policy(b"allow read file \"in/*.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let merged = intersect_policies(&[p_a, p_b]);
    let special_tags = merged
        .resolve_read_tags(&Target::File("in/special.csv".to_owned()))?
        .ok_or("missing intersected exact target")?;
    assert_eq!(special_tags.len(), 1);
    assert!(special_tags.contains("pii"));

    for bad_fn in [
        "fn bucket(x: Int) -> Int { x }",
        "fn coarsen(x: Date) -> Date { x }",
        "fn to_decimal(x: Int) -> Decimal { to_decimal(x) }",
        "fn validate_token(x: Text) -> Text { x }",
    ] {
        assert!(
            parse_source(bad_fn.as_bytes()).is_err(),
            "fn shadowing built-in scalar must fail parse: {bad_fn}"
        );
    }

    let semi_anti_src = br#"
schema Left {
  id: Int
  note: Text
  key(.id)
}
schema Right {
  id: Int
  note: Text
  key(.id)
}
source left_src = file("left.csv") as Left
source right_src = file("right.csv") as Right
pipeline semi_p = left_src.ok |> semi_join(right_src.ok, on: .id)
pipeline anti_p = left_src.ok |> anti_join(right_src.ok, on: .id)
sink out_semi = stdout from semi_p
sink out_anti = stdout from anti_p
"#;
    let sa_pol =
        parse_policy(b"allow read file \"left.csv\" []\nallow read file \"right.csv\" []\n")
            .map_err(|e| e.to_string())?;
    let sa_lock = parse_lock(
        b"file \"left.csv\" {\n  row []\n  order []\n  id: bigint []\n  note: text []\n  key(.id)\n}\nfile \"right.csv\" {\n  row []\n  order []\n  id: bigint []\n  note: text []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let sa_unit =
        check_source(semi_anti_src, &sa_pol, Some(&sa_lock)).map_err(|d| d.render(None))?;
    let lin_semi_note = column_lineage_json(
        &sa_unit,
        &LineageQuery {
            sink: Some("out_semi".to_owned()),
            plan: None,
        },
    )?;
    assert!(lin_semi_note.contains("\"left_src\""));
    assert!(
        !lin_semi_note.contains("\"right_src\""),
        "semi_join must not attribute left column to right source: {lin_semi_note}"
    );
    let lin_anti_id = column_lineage_json(
        &sa_unit,
        &LineageQuery {
            sink: Some("out_anti".to_owned()),
            plan: None,
        },
    )?;
    assert!(lin_anti_id.contains("\"left_src\""));
    assert!(
        !lin_anti_id.contains("\"right_src\""),
        "anti_join must not attribute left key to right source: {lin_anti_id}"
    );
    Ok(())
}

#[test]
fn round1_policy_intersection_path_budget_fragment_and_composite_key_regressions()
-> Result<(), Box<dyn std::error::Error>> {
    let pol_ambig = parse_policy(
        b"allow read file \"in/*.csv\" []\nallow read file \"in/s*.csv\" []\nallow write file \"out/*.csv\" []\nallow write file \"out/s*.csv\" []\nallow export file \"out/*.csv\" []\nallow export file \"out/s*.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let pol_single = parse_policy(
        b"allow read file \"in/*.csv\" []\nallow write file \"out/*.csv\" []\nallow export file \"out/*.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let merged_ab = intersect_policies(&[pol_ambig.clone(), pol_single.clone()]);
    let merged_ba = intersect_policies(&[pol_single, pol_ambig]);
    assert_eq!(merged_ab, merged_ba);
    for merged in [&merged_ab, &merged_ba] {
        assert!(
            merged
                .resolve_read_tags(&Target::File("in/special.csv".to_owned()))
                .is_err()
        );
        assert!(
            merged
                .resolve_write_tags(&Target::File("out/special.csv".to_owned()))
                .is_err()
        );
        assert!(
            merged
                .resolve_export_tags(&Target::File("out/special.csv".to_owned()))
                .is_err()
        );
    }

    let p1 = parse_policy(b"allow read file \"in/*.csv\" [pii, financial]\n")
        .map_err(|e| e.to_string())?;
    let p2 = parse_policy(b"allow read file \"in/s*.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let cross_tags = intersect_policies(&[p1, p2])
        .resolve_read_tags(&Target::File("in/special.csv".to_owned()))?
        .ok_or("expected overlapping single wildcards across distinct policies to intersect")?;
    assert_eq!(cross_tags.len(), 1);
    assert!(cross_tags.contains("pii"));

    let path_src = br#"
param seg: Text
schema Row { id: Int }
source s = file("in/${seg}.csv") as Row
sink out = stdout from s.ok
"#;
    let p_in = parse_policy(b"allow read file \"in/*.csv\" []\n").map_err(|e| e.to_string())?;
    let l_in = parse_lock(b"file \"in/*.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n")
        .map_err(|e| e.to_string())?;
    for bad_frag in ["C:", "a b", ".", "..", "a/b", "a*b"] {
        let mut params = BTreeMap::new();
        params.insert("seg".to_owned(), bad_frag.to_owned());
        assert!(
            check_bundle_with_export(
                &SourceBundle::unnamed(path_src.to_vec()),
                &params,
                &p_in,
                Some(&l_in),
                false,
            )
            .is_err(),
            "unsafe path fragment must fail closed: {bad_frag:?}"
        );
    }

    let blowup_src = br#"
param seg: Text
schema Row { id: Int }
source s = file("in/${seg}${seg}${seg}${seg}${seg}${seg}${seg}${seg}${seg}.csv") as Row
sink out = stdout from s.ok
"#;
    let mut big_params = BTreeMap::new();
    big_params.insert("seg".to_owned(), "a".repeat(1_000_000));
    let budget_err = check_bundle_with_export(
        &SourceBundle::unnamed(blowup_src.to_vec()),
        &big_params,
        &p_in,
        Some(&l_in),
        false,
    )
    .err()
    .ok_or("file path param expansion over 8 MiB must fail budget check")?;
    assert!(
        budget_err.diagnostic.message.contains("budget")
            || budget_err.diagnostic.message.contains("limit"),
        "{}",
        budget_err.diagnostic.message
    );

    let comp_src = br#"
schema Person {
  person_id: Int
  income: Int
  key(.person_id)
}
schema Event {
  event_id: Int
  person_id: Int
  region: Text
  key(.event_id)
}
source people = file("people.csv") as Person
source events = file("events.csv") as Event
pipeline joined = people.ok
  |> join_many(events.ok, on: .person_id)
  |> group_by(.person_id, .region, .income)
  |> summarize(n: count())
sink out = file("out.csv") from joined
"#;
    let comp_pol = parse_policy(
        b"allow read file \"people.csv\" []\nallow read file \"events.csv\" []\nallow write file \"out.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let comp_lock = parse_lock(
        b"file \"events.csv\" {\n  row []\n  order []\n  event_id: bigint []\n  person_id: bigint []\n  region: text [trusted]\n  key(.event_id)\n}\nfile \"out.csv\" {\n  row []\n  order []\n  person_id: bigint []\n  region: text [trusted]\n  income: bigint []\n  n: bigint []\n  key(.income, .person_id, .region)\n}\nfile \"people.csv\" {\n  row []\n  order []\n  person_id: bigint []\n  income: bigint []\n  key(.person_id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let comp_err = check_source(comp_src, &comp_pol, Some(&comp_lock))
        .err()
        .ok_or("fanned-out measure in composite destination key must be rejected")?;
    assert_eq!(comp_err.code, "E0203");
    assert!(
        comp_err.message.contains("non-current measure"),
        "{}",
        comp_err.message
    );
    Ok(())
}
