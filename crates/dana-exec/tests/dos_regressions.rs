#![forbid(unsafe_code)]

#[path = "common/temp.rs"]
mod temp;

use dana_core::firewall::FirewallRules;
use dana_core::frontend::{SourceBundle, check_bundle, check_source, format_source};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::{Policy, parse_policy};
use dana_exec::formats::fs_safe::HostFs;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::RunConfig;
use dana_exec::runtime::dry_run::dry_run_source_with_config;
use dana_exec::runtime::loader::{MAX_WORKSPACE_FILE_BYTES, load_entry_workspace};
use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use temp::TempDir;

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
    let dir = TempDir::new("dos-live")?;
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
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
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
    Ok(())
}

#[test]
fn h5_substitute_params_budget_and_single_param_cap() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "in.csv" {
  row []
  order []
  id: bigint []
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "in.csv" []"#)?;

    let mut prog = String::from(
        "param big: Text\n\
         schema Row { id: Int }\n\
         source src = file(\"in.csv\") as Row\n\
         pipeline p = src.ok |> derive(\n",
    );
    for i in 0..1000 {
        if i > 0 {
            prog.push_str(",\n");
        }
        prog.push_str(&format!("  c{i}: big"));
    }
    prog.push_str("\n)\nsink out = stdout from p\n");

    let bundle = SourceBundle::unnamed(prog.into_bytes());
    let mut params = BTreeMap::new();
    params.insert("big".to_owned(), "A".repeat(100 * 1024));
    let err = check_bundle(&bundle, &params, &policy, Some(&lock))
        .err()
        .ok_or("100 KiB x 1000 param substitution must fail with E0102")?;
    assert_eq!(err.diagnostic.code, "E0102", "{}", err.render());
    assert!(
        err.diagnostic.message.contains("budget"),
        "{}",
        err.diagnostic.message
    );

    let single_src = b"param big: Text\nschema Row { id: Int }\nsource src = file(\"in.csv\") as Row\nsink out = stdout from src.ok\n";
    let single_bundle = SourceBundle::unnamed(single_src.to_vec());
    let mut huge_param = BTreeMap::new();
    huge_param.insert("big".to_owned(), "B".repeat(2 * 1024 * 1024));
    let single_err = check_bundle(&single_bundle, &huge_param, &policy, Some(&lock))
        .err()
        .ok_or("single 2 MiB CLI param must fail with E0102")?;
    assert_eq!(
        single_err.diagnostic.code,
        "E0102",
        "{}",
        single_err.render()
    );
    Ok(())
}

#[test]
fn h6_loader_bounds_repeated_imports_fifo_and_firewall_scrubbing() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h6_loader_fw")?;

    let huge_entry = dir.join("huge.dana");
    fs::write(&huge_entry, vec![b' '; MAX_WORKSPACE_FILE_BYTES + 16])?;
    let huge_err = load_entry_workspace(&huge_entry)
        .err()
        .ok_or("CLI entry > 4 MiB must be rejected")?;
    assert!(huge_err.contains("4 MiB"), "{huge_err}");

    fs::write(dir.join("a.dana"), "fn helper(x: Int) -> Int = x + 1\n")?;
    let mut main_src = String::new();
    for _ in 0..200 {
        main_src.push_str("import \"a.dana\"\n");
    }
    main_src.push_str("schema Row { id: Int }\n");
    let main_path = dir.join("main.dana");
    fs::write(&main_path, main_src)?;
    let bundle = load_entry_workspace(&main_path)?;
    assert_eq!(bundle.files.len(), 2, "repeated import must deduplicate");

    #[cfg(unix)]
    {
        let fifo_path = dir.join("hang.csv");
        let st = std::process::Command::new("mkfifo")
            .arg(&fifo_path)
            .status()?;
        assert!(st.success(), "mkfifo failed");
        let host = HostFs::new(&dir)?;
        let fifo_err = host
            .open_read("hang.csv")
            .err()
            .ok_or("HostFs::open_read on FIFO must fail immediately")?;
        assert!(fifo_err.contains("not a regular file"), "{fifo_err}");
    }

    let rules = FirewallRules::<Vec<u8>>::default();
    let raw_uri = "err: postgres://u:p;1@db:5432/app?password=sec;part1,part2&sslmode=require https://api.example.com/v1?token=tk;a,b&ok=1 Authorization: Basic dXNlcjpwYXNz== Authorization: Bearer tok_xyz";
    let scrubbed = rules.scrub_error(raw_uri);
    for leaked in [
        "p;1",
        "sec;part1,part2",
        "part1",
        "part2",
        "tk;a,b",
        "a,b",
        "dXNlcjpwYXNz==",
        "tok_xyz",
    ] {
        assert!(
            !scrubbed.contains(leaked),
            "leaked '{leaked}' in: {scrubbed}"
        );
    }
    assert!(scrubbed.contains("sslmode=require"), "{scrubbed}");
    assert!(scrubbed.contains("ok=1"), "{scrubbed}");
    assert!(
        scrubbed.contains("Authorization: Basic [REDACTED:secret]"),
        "{scrubbed}"
    );
    assert!(
        scrubbed.contains("Authorization: Bearer [REDACTED:secret]"),
        "{scrubbed}"
    );
    Ok(())
}
