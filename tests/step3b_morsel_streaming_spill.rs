#![forbid(unsafe_code)]

use std::fs::{self, File};
use std::io::{self, Cursor, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TableTy, TagSet};
use dana::formats::csv::{CsvScanOptions, read_csv_stream_to_vm_table, scan_csv_morsels};
use dana::oracle::value::{TableRow, Val, val_eq};
use dana::vm::morsel::MorselPool;
use dana::vm::spill::SpillStore;

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "dana-3b-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    fn cli(&self, args: &[&str]) -> io::Result<Output> {
        Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&self.0)
            .env("TMPDIR", &self.0)
            .args(args)
            .output()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn no_spills(dir: &Path) -> io::Result<bool> {
    Ok(!fs::read_dir(dir)?.flatten().any(|entry| {
        entry
            .file_name()
            .to_string_lossy()
            .starts_with("dana-spill-")
    }))
}

#[test]
fn workers_bound_outstanding_tasks_and_reuse_threads() -> io::Result<()> {
    let pool = MorselPool::new(Some(2))?;
    let mut queue = pool.ordered();
    let mut results = Vec::new();
    for i in 0..17 {
        let received = queue.submit(move || (i, std::thread::current().id()))?;
        if i < 2 {
            assert!(received.is_none());
        }
        results.extend(received);
    }
    while let Some(result) = queue.receive()? {
        results.push(result);
    }
    assert_eq!(
        results.iter().map(|(i, _)| *i).collect::<Vec<_>>(),
        (0..17).collect::<Vec<_>>()
    );
    assert!(
        results
            .iter()
            .map(|(_, id)| *id)
            .collect::<std::collections::HashSet<_>>()
            .len()
            <= 2
    );
    let mut second = pool.ordered();
    assert!(second.submit(std::thread::current)?.is_none());
    assert!(second.receive()?.is_some());
    Ok(())
}

fn spec(name: &str, ty: ScalarTy, tags: TagSet) -> ColSpec {
    ColSpec {
        name: name.to_string(),
        ty,
        tags,
        bucketed: false,
        agg_kind: AggKind::Raw,
    }
}

#[test]
fn quoted_crlf_chunks_validate_omitted_columns_and_preserve_quarantine() -> Result<(), String> {
    let schema = TableTy {
        cols: vec![
            spec("id", ScalarTy::Int, TagSet::empty()),
            spec("note", ScalarTy::Text, TagSet::singleton("pii")),
            spec("qty", ScalarTy::Int, TagSet::empty()),
        ],
        ..TableTy::default()
    };
    let long = "x".repeat(512 * 1024 + 10);
    let csv = format!(
        "\u{feff}qty,note,id\r\n1,first,1\r\n2,\"{long}\r\nquoted \"\"text\"\"\",2\r\n2.5,private,3\r\n4,last,4"
    );
    let (full, expected_bad) =
        read_csv_stream_to_vm_table(Cursor::new(&csv), &schema, b',', 2048, &[], |_, _| true)?;
    let pool = MorselPool::new(Some(3)).map_err(|e| e.to_string())?;
    let mut projected = Vec::new();
    let mut bad_rows = Vec::new();
    for collect_bad in [true, false] {
        projected.clear();
        bad_rows.clear();
        scan_csv_morsels(
            Cursor::new(&csv),
            &schema,
            &["id".to_string()],
            CsvScanOptions {
                delimiter: b',',
                batch_size: 2048,
                read: Default::default(),
                collect_bad,
            },
            &pool,
            |table, bad| (table, bad),
            |(table, bad)| {
                assert_eq!(table.cols.len(), 1);
                assert!(
                    table
                        .batches
                        .iter()
                        .all(|b| b.cols.len() == 1 && b.len <= 2048)
                );
                assert_eq!(bad.cols, expected_bad.cols);
                projected.extend(
                    table
                        .into_table_val()
                        .rows
                        .into_iter()
                        .flat_map(|r| r.cells),
                );
                bad_rows.extend(bad.rows);
                Ok(())
            },
        )?;
        let ids = full
            .to_table_val()
            .rows
            .into_iter()
            .map(|r| r.cells[0].clone())
            .collect::<Vec<_>>();
        assert_eq!(projected.len(), ids.len());
        assert!(projected.iter().zip(&ids).all(|(a, b)| val_eq(a, b)));
        if collect_bad {
            assert_eq!(bad_rows.len(), expected_bad.rows.len());
            assert!(
                bad_rows
                    .iter()
                    .zip(&expected_bad.rows)
                    .all(|(a, b)| { a.cells.iter().zip(&b.cells).all(|(a, b)| val_eq(a, b)) })
            );
            let Some(TableRow { cells, .. }) = bad_rows.first() else {
                return Err("quarantine empty".into());
            };
            assert!(val_eq(&cells[0], &Val::Int(BigInt::from(5))));
            assert!(val_eq(&cells[1], &Val::Text("qty".to_string())));
        } else {
            assert!(bad_rows.is_empty());
        }
    }
    Ok(())
}

#[test]
fn encrypted_frames_have_private_modes_detect_tampering_and_unlink() -> io::Result<()> {
    let fixture = Fixture::new()?;
    let raw = b"ferpa: private student identifier";
    let path;
    {
        let mut store = SpillStore::new(&fixture.0)?;
        let (id, mut writer) = store.create_run()?;
        store.write_frame(&mut writer, raw)?;
        store.write_frame(&mut writer, raw)?;
        writer.flush()?;
        path = store.path(id);
        let parent = path
            .parent()
            .ok_or_else(|| io::Error::other("missing parent"))?;
        assert_eq!(fs::metadata(parent)?.permissions().mode() & 0o777, 0o700);
        assert_eq!(fs::metadata(&path)?.permissions().mode() & 0o777, 0o600);
        let bytes = fs::read(&path)?;
        assert!(!bytes.windows(raw.len()).any(|bytes| bytes == raw));
        let mid = bytes.len() / 2;
        assert_ne!(&bytes[32..mid - 32], &bytes[mid + 32..bytes.len() - 32]);
        assert_ne!(&bytes[32..36], b"\x28\xb5\x2f\xfd");
        let mut reader = store.open_run(id)?;
        assert_eq!(
            store.read_frame(&mut reader)?.as_deref(),
            Some(raw.as_slice())
        );
        assert_eq!(
            store.read_frame(&mut reader)?.as_deref(),
            Some(raw.as_slice())
        );
        assert_eq!(store.read_frame(&mut reader)?, None);
        let mut corrupted = bytes;
        corrupted[28] ^= 0x80;
        assert_eq!(
            store
                .read_frame(&mut corrupted.as_slice())
                .err()
                .map(|err| err.kind()),
            Some(io::ErrorKind::InvalidData)
        );
        let (empty_id, mut empty) = store.create_run()?;
        store.write_frame(&mut empty, &[])?;
        empty.flush()?;
        let mut empty = store.open_run(empty_id)?;
        assert_eq!(store.read_frame(&mut empty)?, Some(Vec::new()));
        assert_eq!(store.read_frame(&mut empty)?, None);
    }
    assert!(!path.exists());
    assert!(no_spills(&fixture.0)?);
    Ok(())
}

#[test]
fn cli_count_quarantines_unprojected_cells_and_emits_canonical_groups() -> io::Result<()> {
    let fixture = Fixture::new()?;
    fs::write(
        fixture.0.join("orders.csv"),
        "region,qty\nWest,1\nEast,2\nWest,2.5\nNorth,3\nWest,4\n",
    )?;
    fs::write(
        fixture.0.join("count.dana"),
        "module CountRows\nschema Order\n  region: Text\n  qty: Int\nend\nfn main(files: ReadFiles, console: Console): Int\n  (orders, _bad) = try files.read_csv(\"orders.csv\", as: Order)\n  console.print_table(orders |> group_by(.region) |> summarize(n: count()))\n  0\nend\n",
    )?;
    let output = fixture.cli(&["run", "--threads", "2", "--memory-limit", "1", "count.dana"])?;
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let oracle = fixture.cli(&["run", "--oracle", "count.dana"])?;
    assert!(
        oracle.status.success(),
        "{}",
        String::from_utf8_lossy(&oracle.stderr)
    );
    let oracle = String::from_utf8_lossy(&oracle.stdout);
    let mut rows = oracle.lines().skip(2).collect::<Vec<_>>();
    rows.sort_unstable();
    assert_eq!(stdout.lines().skip(2).collect::<Vec<_>>(), rows);
    assert!(
        stdout
            .lines()
            .any(|line| line.contains("West") && line.contains("| 2 |"))
    );
    assert!(no_spills(&fixture.0)?);
    Ok(())
}

#[test]
fn instant_count_widens_and_external_sort_preserves_stable_ties() -> io::Result<()> {
    let fixture = Fixture::new()?;
    let mut file = File::create(fixture.0.join("rows.csv"))?;
    writeln!(file, "id,key")?;
    for id in 0..18_000 {
        if id == 10_500 {
            writeln!(file, "{id},2.5")?;
        } else {
            writeln!(file, "{id},{}", id % 7)?;
        }
    }
    let pipe = "|> group_by(.key) |> summarize(n: count())";
    let counts = fixture.cli(&["q", "rows.csv", pipe, "--memory-limit", "1KiB"])?;
    assert!(
        counts.status.success(),
        "{}",
        String::from_utf8_lossy(&counts.stderr)
    );
    assert!(String::from_utf8_lossy(&counts.stdout).contains("2.5"));
    let pipe = "|> sort_desc(.key) |> limit(20)";
    let normal = fixture.cli(&["q", "rows.csv", pipe])?;
    let external = fixture.cli(&["q", "rows.csv", pipe, "--memory-limit", "16KiB"])?;
    assert!(
        normal.status.success(),
        "{}",
        String::from_utf8_lossy(&normal.stderr)
    );
    assert!(
        external.status.success(),
        "{}",
        String::from_utf8_lossy(&external.stderr)
    );
    assert_eq!(normal.stdout, external.stdout);
    assert!(no_spills(&fixture.0)?);
    Ok(())
}

#[test]
fn trace_counts_and_peek_keep_exact_source_cardinality() -> io::Result<()> {
    let fixture = Fixture::new()?;
    let mut file = File::create(fixture.0.join("rows.csv"))?;
    writeln!(file, "id,grp")?;
    for i in 0..25_000 {
        writeln!(file, "{i},g{}", i % 4)?;
    }
    let peek = fixture.cli(&["peek", "rows.csv"])?;
    assert!(
        peek.status.success(),
        "{}",
        String::from_utf8_lossy(&peek.stderr)
    );
    assert!(String::from_utf8_lossy(&peek.stdout).contains("25000 rows"));
    let trace = fixture.cli(&[
        "trace",
        "rows.csv",
        "|> where(.id > 10) |> group_by(.grp) |> summarize(n: count())",
    ])?;
    assert!(
        trace.status.success(),
        "{}",
        String::from_utf8_lossy(&trace.stderr)
    );
    let output = String::from_utf8_lossy(&trace.stdout);
    assert!(
        output.contains("24989") && output.contains("| 4 |"),
        "{output}"
    );
    Ok(())
}

#[test]
fn filter_derive_and_projection_feed_streaming_count() -> io::Result<()> {
    let fixture = Fixture::new()?;
    fs::write(
        fixture.0.join("items.csv"),
        "id,key\n1,West\n2,North\n3,East\n4,North\n",
    )?;
    let output = fixture.cli(&[
        "q", "items.csv",
        "|> where(.id > 1) |> derive(group_label: .key) |> select(.group_label) |> group_by(.group_label) |> summarize(n: count())",
    ])?;
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("East") && text.contains("North") && !text.contains("West"));
    let scalar = fixture.cli(&[
        "q",
        "items.csv",
        "|> where(.id > 1) |> select(.key) |> count()",
    ])?;
    assert!(
        scalar.status.success(),
        "{}",
        String::from_utf8_lossy(&scalar.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&scalar.stdout).trim(), "3");
    Ok(())
}

#[test]
fn spill_round_trips_nullable_scalar_columns_and_grouped_rows() -> io::Result<()> {
    let fixture = Fixture::new()?;
    fs::write(
        fixture.0.join("cells.csv"),
        "id,region,active,price,placed,at,note\n4,north,true,4.01,2025-02-01,2025-02-01T12:00:00Z,\n2,south,false,2.02,2025-02-02,2025-02-02T12:00:00Z,keep\n1,south,true,1.03,2025-02-03,2025-02-03T12:00:00Z,check\n3,north,,3.04,2025-02-04,2025-02-04T12:00:00Z,write\n5,south,true,1.01,2025-02-05,2025-02-05T12:00:00Z,keep\n6,south,false,1.01,2025-02-05,2025-02-05T12:00:00Z,\n7,south,true,1.01,2025-02-05,2025-02-05T12:00:00Z,check\n",
    )?;
    for pipe in [
        "|> sort_by(.id)",
        "|> group_by(.region) |> summarize(n: count()) |> sort_by(.region)",
    ] {
        let reference = fixture.cli(&["q", "cells.csv", pipe, "--format", "csv"])?;
        assert!(
            reference.status.success(),
            "{}",
            String::from_utf8_lossy(&reference.stderr)
        );
        for budget in ["1", "1MiB"] {
            let actual = fixture.cli(&[
                "q",
                "cells.csv",
                pipe,
                "--format",
                "csv",
                "--memory-limit",
                budget,
            ])?;
            assert!(
                actual.status.success(),
                "{}",
                String::from_utf8_lossy(&actual.stderr)
            );
            assert_eq!(reference.stdout, actual.stdout);
        }
    }
    assert!(no_spills(&fixture.0)?);
    Ok(())
}

#[test]
fn large_csv_diff_and_twin_keep_key_order_and_redaction() -> io::Result<()> {
    use std::io::BufWriter;
    let fixture = Fixture::new()?;
    let fill = "x".repeat(8 * 1024);
    let mut left = BufWriter::new(File::create(fixture.0.join("large.csv"))?);
    let mut right = BufWriter::new(File::create(fixture.0.join("changed.csv"))?);
    writeln!(left, "id,email,zip,note")?;
    writeln!(right, "id,email,zip,note")?;
    for i in 1..=4096 {
        writeln!(left, "{i},source{i}@example.com,{:05},{fill}", i % 197)?;
    }
    for i in (1..=4096).rev() {
        let prefix = if matches!(i, 2 | 10) {
            "changed"
        } else {
            "source"
        };
        writeln!(right, "{i},{prefix}{i}@example.com,{:05},{fill}", i % 197)?;
    }
    left.flush()?;
    right.flush()?;
    let diff = fixture.cli(&["diff", "large.csv", "changed.csv", "--key", "id"])?;
    assert!(
        diff.status.success(),
        "{}",
        String::from_utf8_lossy(&diff.stderr)
    );
    let report = String::from_utf8_lossy(&diff.stdout);
    assert!(report.contains("+0 inserted, -0 deleted, ~2 updated"));
    assert!(!report.contains("@example.com"));
    assert!(
        report
            .find("~ key=2:")
            .is_some_and(|a| report.find("~ key=10:").is_some_and(|b| a < b))
    );
    assert!(!report.contains(&fill));

    let twin = fixture.cli(&["twin", "large.csv", "--out", "synth.csv", "--rows", "32"])?;
    assert!(
        twin.status.success(),
        "{}",
        String::from_utf8_lossy(&twin.stderr)
    );
    let content = fs::read_to_string(fixture.0.join("synth.csv"))?;
    assert!(!content.contains("@example.com"));
    let ids = content
        .lines()
        .skip(1)
        .filter_map(|line| line.split(',').next())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(ids.len(), 32);
    let zips: std::collections::HashSet<_> = content
        .lines()
        .skip(1)
        .filter_map(|line| line.split(',').nth(2))
        .collect();
    assert!(
        zips.len() > 1
            && zips
                .iter()
                .all(|zip| zip.len() == 5 && zip.bytes().all(|b| b.is_ascii_digit()))
    );
    let manifest = fs::read_to_string(fixture.0.join("synth.twin-manifest.json"))?;
    assert!(manifest.contains(r#""zero_real_sensitive_records":true"#));
    assert!(manifest.contains(r#""profile_sample_rows":"#));
    assert!(no_spills(&fixture.0)?);
    Ok(())
}
