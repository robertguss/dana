use std::fs;
use std::path::PathBuf;

use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
use dana::oracle::value::{TableRow, TableVal, Val, unwrap_numeric_float};
use dana::vm::spill::{
    SortKey, SpillAggOp, StreamingCsvBatchReader, external_sort_table, grace_hash_aggregate,
    grace_hash_join, parse_memory_limit,
};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w32_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

#[test]
fn out_of_core_external_sort_grace_agg_grace_join_and_streaming_batches() -> TestResult {
    assert_eq!(parse_memory_limit("64KB")?, 65_536);
    assert_eq!(parse_memory_limit("2MB")?, 2 * 1024 * 1024);

    // 1. External k-way merge sort with tiny 4KB memory budget -> forces multiple disk runs
    let cols = vec![
        ColSpec {
            name: "id".to_string(),
            ty: ScalarTy::Int,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        },
        ColSpec {
            name: "grp".to_string(),
            ty: ScalarTy::Text,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        },
        ColSpec {
            name: "val".to_string(),
            ty: ScalarTy::Int,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        },
    ];
    let mut rows = Vec::new();
    for i in 0..600i64 {
        let key = ((i * 73 + 19) % 600) + 1;
        let grp = format!("g_{}", key % 10);
        rows.push(TableRow {
            cells: vec![
                Val::Int(BigInt::from(key)),
                Val::Text(grp),
                Val::Int(BigInt::from(key * 2)),
            ],
            group_meta: None,
        });
    }
    let tv = TableVal {
        cols: cols.clone(),
        rows,
    };

    let (sorted, sort_stats) = external_sort_table(
        &tv,
        &[SortKey {
            col_idx: 0,
            desc: false,
        }],
        4096,
    )?;
    assert!(
        sort_stats.runs_spilled >= 4,
        "expected multiple spilled runs under 4KB budget, got {}",
        sort_stats.runs_spilled
    );
    assert_eq!(sorted.rows.len(), 600);
    for w in sorted.rows.windows(2) {
        let a = unwrap_numeric_float(&w[0].cells[0]).unwrap();
        let b = unwrap_numeric_float(&w[1].cells[0]).unwrap();
        assert!(a <= b, "external sort out of order: {a} > {b}");
    }

    // 2. Grace partition-spill hash aggregation
    let (agg, agg_stats) = grace_hash_aggregate(&tv, 1, 2, SpillAggOp::Sum, "total", 8)?;
    assert_eq!(agg_stats.partitions_spilled, 8);
    assert_eq!(agg.rows.len(), 10);
    let total_sum: f64 = agg
        .rows
        .iter()
        .filter_map(|r| unwrap_numeric_float(&r.cells[1]))
        .sum();
    let expected_sum: f64 = tv
        .rows
        .iter()
        .filter_map(|r| unwrap_numeric_float(&r.cells[2]))
        .sum();
    assert!((total_sum - expected_sum).abs() < 1e-6);

    // 3. Grace partition-spill hash join
    let right = TableVal {
        cols: vec![
            ColSpec {
                name: "grp".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
            ColSpec {
                name: "label".to_string(),
                ty: ScalarTy::Text,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            },
        ],
        rows: (0..5)
            .map(|g| TableRow {
                cells: vec![Val::Text(format!("g_{g}")), Val::Text(format!("Label {g}"))],
                group_meta: None,
            })
            .collect(),
    };
    let (joined, join_stats) = grace_hash_join(&tv, &right, 1, 0, 4)?;
    assert!(join_stats.bytes_spilled > 0);
    assert_eq!(joined.rows.len(), 300);

    // 4. Streaming multi-file CSV batch reader
    let dir = temp_dir("stream");
    let f1 = dir.join("p1.csv");
    let f2 = dir.join("p2.csv");
    fs::write(&f1, "a,b\n1,x\n2,y\n3,z\n").map_err(|e| e.to_string())?;
    fs::write(&f2, "a,b\n4,w\n5,v\n").map_err(|e| e.to_string())?;
    let mut sr = StreamingCsvBatchReader::open(vec![f1, f2], 2)?;
    assert_eq!(sr.headers(), &["a", "b"]);
    let mut total_rows = 0usize;
    let mut batches = 0usize;
    while let Some(b) = sr.next_batch()? {
        batches += 1;
        total_rows += b.len();
    }
    assert_eq!(total_rows, 5);
    assert_eq!(batches, 3);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
