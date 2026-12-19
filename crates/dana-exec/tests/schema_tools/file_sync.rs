#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::frontend::{SourceBundle, check_source};
use dana_core::host::lock::{NativeType, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, Field, ScalarTy};
use dana_exec::formats::compress::GzipWriter;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::runtime::schema_sync::{
    SchemaSyncConfig, parse_schema_sync_args, run_schema_sync, run_schema_sync_with_notices,
};
use dana_exec::vm::fixtures::run_tests_bundle;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::Write;
use std::process::Command;

fn dana_bin() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn write_sample_parquet(path: &std::path::Path) -> Result<(), Box<dyn Error>> {
    let fields = vec![
        Field {
            name: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: dana_core::ir::check::bottom(),
            grain: dana_core::ir::ColGrain {
                risk: dana_core::ir::Risk::Current,
                origins: vec![],
            },
            generation: dana_core::ir::Gen::Raw,
        },
        Field {
            name: "amount".into(),
            ty: ScalarTy {
                base: Base::Decimal,
                nullable: true,
            },
            label: dana_core::ir::check::bottom(),
            grain: dana_core::ir::ColGrain {
                risk: dana_core::ir::Risk::Current,
                origins: vec![],
            },
            generation: dana_core::ir::Gen::Raw,
        },
        Field {
            name: "note".into(),
            ty: ScalarTy {
                base: Base::Text,
                nullable: true,
            },
            label: dana_core::ir::check::bottom(),
            grain: dana_core::ir::ColGrain {
                risk: dana_core::ir::Risk::Current,
                origins: vec![],
            },
            generation: dana_core::ir::Gen::Raw,
        },
    ];
    let file = fs::File::create(path)?;
    let writer = ParquetWriter::new(file, fields, ParquetCompression::Uncompressed)?;
    let _ = writer.finish()?;
    Ok(())
}

#[test]
fn schema_sync_files_and_dirs_preserve_floors_and_skip_data_rows() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("file_sync")?;
    let backup = dir.join("backup");
    fs::create_dir_all(&backup)?;

    let mut bom_csv = vec![0xEF, 0xBB, 0xBF];
    bom_csv.extend_from_slice(b"id,display_name,ssn\r\n\"unterminated_row2_never_read");
    fs::write(backup.join("people.csv"), &bom_csv)?;

    let gz_file = fs::File::create(backup.join("events.csv.gz"))?;
    let mut gz = GzipWriter::new(gz_file)?;
    gz.write_all(b"ev_id,kind\n1,login\n")?;
    let _ = gz.finish()?;

    write_sample_parquet(&backup.join("summary.parquet"))?;
    fs::write(backup.join("ignored.jsonl"), b"{\"a\":1}\n")?;

    let (synced_txt, _notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        root: Some(dir.path.clone()),
        dirs: vec!["backup".to_owned()],
        ..Default::default()
    })?;
    let lock = parse_lock(synced_txt.as_bytes())?;
    assert!(lock.files.contains_key("backup/people.csv"));
    assert!(lock.files.contains_key("backup/events.csv.gz"));
    assert!(lock.files.contains_key("backup/summary.parquet"));
    assert!(!lock.files.contains_key("backup/ignored.jsonl"));

    let pq = lock
        .files
        .get("backup/summary.parquet")
        .ok_or("missing parquet")?;
    assert_eq!(
        pq.col("id").map(|c| c.native_type),
        Some(NativeType::Bigint)
    );
    assert_eq!(pq.col("id").map(|c| c.nullable), Some(false));
    assert_eq!(
        pq.col("amount").map(|c| c.native_type),
        Some(NativeType::Numeric)
    );
    assert_eq!(pq.col("amount").map(|c| c.nullable), Some(true));
    assert_eq!(
        pq.col("note").map(|c| c.native_type),
        Some(NativeType::Text)
    );

    let existing = parse_lock(
        br#"file "backup/people.csv" {
  row [pii]
  order [pii]
  id: text [pii, person_id]
  display_name: text? [pii]
  key(.id)
}
"#,
    )?;
    let merged_txt = run_schema_sync(&SchemaSyncConfig {
        existing_lock: Some(existing),
        root: Some(dir.path.clone()),
        files: vec!["backup/people.csv".to_owned()],
        ..Default::default()
    })?;
    let merged = parse_lock(merged_txt.as_bytes())?;
    let people = merged
        .files
        .get("backup/people.csv")
        .ok_or("missing merged people")?;
    assert_eq!(people.row, vec!["pii"]);
    assert_eq!(people.keys, vec![vec!["id".to_owned()]]);
    let id_col = people.col("id").ok_or("missing id")?;
    assert!(!id_col.nullable);
    assert!(id_col.person_id);
    assert_eq!(id_col.tags, vec!["pii"]);
    let ssn_col = people.col("ssn").ok_or("missing newly added ssn")?;
    assert!(ssn_col.nullable);
    assert_eq!(ssn_col.native_type, NativeType::Text);

    let pol = parse_policy(br#"allow read file "backup/*.csv" [pii]"#)?;
    let filtered_txt = run_schema_sync(&SchemaSyncConfig {
        policy: Some(pol),
        root: Some(dir.path.clone()),
        dirs: vec!["backup".to_owned()],
        ..Default::default()
    })?;
    let filtered = parse_lock(filtered_txt.as_bytes())?;
    assert!(filtered.files.contains_key("backup/people.csv"));
    assert!(!filtered.files.contains_key("backup/events.csv.gz"));
    assert!(!filtered.files.contains_key("backup/summary.parquet"));

    let jsonl_err = run_schema_sync(&SchemaSyncConfig {
        root: Some(dir.path.clone()),
        files: vec!["backup/ignored.jsonl".to_owned()],
        ..Default::default()
    })
    .err()
    .ok_or("jsonl must be rejected by schema-sync")?;
    assert!(jsonl_err.contains("CSV, TSV, and Parquet"), "{jsonl_err}");

    let trav_err = run_schema_sync(&SchemaSyncConfig {
        root: Some(dir.path.clone()),
        files: vec!["../escape.csv".to_owned()],
        ..Default::default()
    })
    .err()
    .ok_or("traversal must fail")?;
    assert!(
        trav_err.contains("invalid relative file path"),
        "{trav_err}"
    );

    let cli_out = Command::new(dana_bin())
        .args([
            "schema-sync",
            "--root",
            dir.path.to_str().ok_or("utf8")?,
            "--dir",
            "backup",
        ])
        .output()?;
    assert!(
        cli_out.status.success(),
        "cli failed: {}",
        String::from_utf8_lossy(&cli_out.stderr)
    );
    let cli_lock = parse_lock(&cli_out.stdout)?;
    assert_eq!(cli_lock.files.len(), 3);

    assert!(parse_schema_sync_args(&["--file".into(), "a.csv".into()]).is_err());
    assert!(parse_schema_sync_args(&["--root".into(), "/tmp".into()]).is_err());
    Ok(())
}

#[test]
fn count_if_allows_window_and_joined_predicates_but_blocks_resum_fanout()
-> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "subs.csv" {
  row []
  order []
  sub_id: bigint []
  sid: text [trusted]
  term_idx: bigint []
  submitted: bigint []
  key(.sub_id)
}
file "terms.csv" {
  row []
  order []
  sid: text [trusted]
  term_idx: bigint []
  score: bigint []
  cutoff: bigint []
  key(.sid, .term_idx)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read file "terms.csv" []
allow read file "subs.csv" []
"#,
    )?;
    let ok_src = r#"
schema Term { sid: Text term_idx: Int score: Int cutoff: Int key(.sid, .term_idx) }
schema Sub { sub_id: Int sid: Text term_idx: Int submitted: Int key(.sub_id) }
source terms = file("terms.csv") as Term
source subs = file("subs.csv") as Sub

pipeline with_prev = terms.ok
  |> window(partition_by: [.sid], order_by: [asc(.term_idx)], prev_score: lag(.score))
  |> derive(dropped: .prev_score != none and .score < (.prev_score ?? 0))

pipeline drop_summary = with_prev
  |> group_by(.term_idx)
  |> summarize(dropped_n: count_if(.dropped))

pipeline sub_summary = terms.ok
  |> join_many(subs.ok, on: .sid, .term_idx)
  |> derive(on_time: .submitted <= .cutoff)
  |> group_by(.sid)
  |> summarize(on_time_n: count_if(.on_time))

test "count_if on window and join_many predicate" {
  fake_file(terms, table {
    | sid | term_idx | score | cutoff |
    | --- | --- | --- | --- |
    | "s1" | 1 | 90 | 10 |
    | "s1" | 2 | 70 | 20 |
    | "s2" | 1 | 80 | 10 |
    | "s2" | 2 | 85 | 20 |
  })
  fake_file(subs, table {
    | sub_id | sid | term_idx | submitted |
    | --- | --- | --- | --- |
    | 1 | "s1" | 1 | 8 |
    | 2 | "s1" | 1 | 12 |
    | 3 | "s2" | 2 | 19 |
  })
  assert table(drop_summary) == table {
    | term_idx | dropped_n |
    | --- | --- |
    | 1 | 0 |
    | 2 | 1 |
  }
  assert table(sub_summary) == table {
    | sid | on_time_n |
    | --- | --- |
    | "s1" | 1 |
    | "s2" | 1 |
  }
}
"#;
    let bundle = SourceBundle::single("count_if.dana".into(), ok_src.as_bytes().to_vec());
    let summary = run_tests_bundle(&bundle, &BTreeMap::new(), &policy, Some(&lock))
        .map_err(|d| d.render())?;
    assert_eq!(summary.passed, 1);

    let bad_resum = r#"
schema Term { sid: Text term_idx: Int score: Int cutoff: Int key(.sid, .term_idx) }
schema Sub { sub_id: Int sid: Text term_idx: Int submitted: Int key(.sub_id) }
source terms = file("terms.csv") as Term
source subs = file("subs.csv") as Sub

pipeline per_term = terms.ok
  |> group_by(.sid, .term_idx)
  |> summarize(high_n: count_if(.score >= 80))

pipeline fanned = per_term
  |> join_many(subs.ok, on: .sid, .term_idx)
  |> summarize(bad_total: sum(.high_n))

sink out = stdout from fanned
"#;
    let err = check_source(bad_resum.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("fanned-out count_if re-sum must fail E0205")?;
    assert_eq!(err.code, "E0205");
    Ok(())
}

#[test]
fn e0201_names_grant_visible_excess_tags_without_leaking_ungranted_tags()
-> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "a.csv" {
  row [ferpa]
  order [ferpa]
  id: text [pii]
  key(.id)
}
file "b.csv" {
  row [ssn]
  order [ssn]
  id: text [pii]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read file "a.csv" [ferpa, pii]
allow read file "b.csv" [pii, ssn]
allow write file "out/a_bad.jsonl" [ferpa, pii, ssn]
allow export file "out/a_bad.jsonl" [ferpa, pii, ssn]
"#,
    )?;
    let src = r#"
tag ssn
schema A { id: Text [pii] key(.id) }
schema B { id: Text [pii] key(.id) }
source a = file("a.csv") as A
source b = file("b.csv") as B
sink bad_out = file("out/a_bad.jsonl", private: true, allows: [ferpa, pii]) from a.bad
"#;
    let err = check_source(src.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("missing ssn from job outcome must fail E0201")?;
    assert_eq!(err.code, "E0201");
    assert!(err.message.contains("missing: [ssn]"), "{}", err.message);
    let hint = err.hint.as_deref().map(String::as_str).unwrap_or("");
    assert!(hint.contains("job-wide outcome"), "{hint}");
    assert!(hint.contains("[ssn]"), "{hint}");
    Ok(())
}
