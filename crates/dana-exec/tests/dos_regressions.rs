#![forbid(unsafe_code)]

use dana_core::frontend::{check_source, format_source};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::{Policy, parse_policy};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::RunConfig;
use dana_exec::runtime::dry_run::dry_run_source_with_config;
use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

fn row_lock() -> Result<dana_core::host::lock::SchemaLock, Box<dyn Error>> {
    Ok(parse_lock(
        b"file \"a.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
    )?)
}

fn row_policy() -> Result<Policy, Box<dyn Error>> {
    Ok(parse_policy(b"allow read file \"a.csv\" []\n")?)
}

#[test]
fn declaration_and_helper_expansion_bombs_fail_within_budget() -> Result<(), Box<dyn Error>> {
    let pol = Policy::default();

    let mut helpers = String::new();
    for i in 0..10_000usize {
        let _ = writeln!(helpers, "fn h{i}(x: Int) -> Int {{ x + 1 }}");
    }
    helpers.push_str("test \"t\" { assert h0(1) == 2 }\n");
    assert!(check_source(helpers.as_bytes(), &pol, None).is_err());

    let mut dup = String::from("fn d0(x: Int) -> Int { x + x }\n");
    for i in 1..=18usize {
        let prev = i - 1;
        let _ = writeln!(dup, "fn d{i}(x: Int) -> Int {{ d{prev}(x) + d{prev}(x) }}");
    }
    dup.push_str("test \"t\" { assert d18(1) == 0 }\n");
    assert!(check_source(dup.as_bytes(), &pol, None).is_err());

    let pad = "A".repeat(512 * 1024);
    let mut amp = String::from("fn b(x: Text) -> Text { \"${x}${x}\" }\n");
    amp.push_str("fn m(x: Text) -> Text { b(b(b(b(b(b(b(b(b(b(b(b(b(x))))))))))))) }\n");
    let _ = writeln!(amp, "test \"t\" {{ assert m(\"{pad}\") == \"\" }}");
    assert!(check_source(amp.as_bytes(), &pol, None).is_err());
    Ok(())
}

#[test]
fn pipeline_call_bombs_fail_and_deep_linear_pipelines_compile() -> Result<(), Box<dyn Error>> {
    let lock = row_lock()?;
    let pol = row_policy()?;

    let mut p_exp = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline p0(t: Table(R)) = t |> where(.id > 0)\n",
    );
    for i in 1..=13usize {
        let prev = i - 1;
        let _ = writeln!(
            p_exp,
            "pipeline p{i}(t: Table(R)) = p{prev}(t) |> union(p{prev}(t))"
        );
    }
    p_exp.push_str("pipeline out = p13(s.ok)\nsink o = stdout from out\n");
    assert!(check_source(p_exp.as_bytes(), &pol, Some(&lock)).is_err());

    let mut p_comp = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline c0(t: Table(R)) = t |> where(.id > 0)\n",
    );
    for i in 1..=13usize {
        let prev = i - 1;
        let _ = writeln!(p_comp, "pipeline c{i}(t: Table(R)) = c{prev}(c{prev}(t))");
    }
    p_comp.push_str("pipeline out = c13(s.ok)\nsink o = stdout from out\n");
    assert!(check_source(p_comp.as_bytes(), &pol, Some(&lock)).is_err());

    let mut p_drop = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline drop2(a: Table(R), b: Table(R)) = a\n\
         pipeline q0(t: Table(R)) = t |> where(.id > 0)\n",
    );
    for i in 1..=14usize {
        let prev = i - 1;
        let _ = writeln!(
            p_drop,
            "pipeline q{i}(t: Table(R)) = drop2(q{prev}(t), q{prev}(t))"
        );
    }
    p_drop.push_str("pipeline out = q14(s.ok)\nsink o = stdout from out\n");
    assert!(check_source(p_drop.as_bytes(), &pol, Some(&lock)).is_err());

    let mut linear = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline l0 = s.ok |> where(.id > 0)\n",
    );
    for i in 1..=1_500usize {
        let prev = i - 1;
        let _ = writeln!(linear, "pipeline l{i} = l{prev} |> where(.id > 0)");
    }
    linear.push_str("sink o = stdout from l1500\n");
    check_source(linear.as_bytes(), &pol, Some(&lock)).map_err(|d| d.render(None))?;
    Ok(())
}

#[test]
fn token_flood_is_rejected_and_formatter_scales_linearly() -> Result<(), Box<dyn Error>> {
    let pol = Policy::default();

    let mut tbl = String::from(
        "schema R { a: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline p = s.ok\n\
         test \"big\" {\n  fake_file(s, table {\n    | a |\n    | --- |\n",
    );
    for _ in 0..45_000usize {
        tbl.push_str("    | 1 |\n");
    }
    tbl.push_str("  })\n  assert table(p) == table {\n    | a |\n    | --- |\n    | 1 |\n  }\n}\n");
    assert!(check_source(tbl.as_bytes(), &pol, None).is_err());

    let mut expr = String::from("test \"fmt\" { assert 1");
    for _ in 0..5_000usize {
        expr.push_str(" + 1");
    }
    expr.push_str(" == 5001 }\n");
    let formatted = format_source(expr.as_bytes()).map_err(|d| d.render(None))?;
    assert!(formatted.contains("== 5001"));
    Ok(())
}

#[test]
fn deep_unary_and_summarize_chains_execute_live_without_stack_overflow()
-> Result<(), Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("dana-dos-live-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let dir = fs::canonicalize(&dir)?;
    fs::write(dir.join("a.csv"), "id\n1\n2\n")?;

    let lock = row_lock()?;
    let pol = row_policy()?;

    let mut deep_unary = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline p = s.ok",
    );
    for _ in 0..3_000usize {
        deep_unary.push_str("\n  |> where(.id > 0)");
    }
    deep_unary.push_str("\nsink o = stdout from p\n");

    let cfg = RunConfig {
        file: PathBuf::from("unary.dana"),
        policy: pol.clone(),
        lock: Some(lock.clone()),
        root: Some(dir.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let unary_out = dry_run_source_with_config(deep_unary.as_bytes(), &cfg)?;
    assert!(unary_out.contains("1"));
    assert!(unary_out.contains("2"));

    let mut deep_sum = String::from(
        "schema R { id: Int }\n\
         source s = file(\"a.csv\") as R\n\
         pipeline p = s.ok",
    );
    for _ in 0..100usize {
        deep_sum.push_str("\n  |> group_by(.id) |> summarize(c: count()) |> select(.id)");
    }
    deep_sum.push_str("\nsink o = stdout from p\n");
    let sum_out = dry_run_source_with_config(deep_sum.as_bytes(), &cfg)?;
    assert!(sum_out.contains("1"));
    assert!(sum_out.contains("2"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
