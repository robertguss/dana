use std::fs;
use std::path::PathBuf;
use std::process::Command;

use dana::formats::glob::{InstantLoadOpts, LoadedSource, load_instant_source};
use dana::vm::trace::{
    StageCache, TraceOpts, render_trace_json, render_trace_terminal, split_pipeline_stages,
    trace_pipeline_with_cache,
};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w23_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

#[test]
fn trace_waterfall_why_dropped_blame_null_and_sub_50ms_hot_reload() -> TestResult {
    let dir = temp_dir("trace");
    let mut csv = String::from("id,email,raw_code,amount\n");
    for i in 1..=300 {
        let raw = if i % 10 == 0 {
            "bad".to_string()
        } else {
            format!("{}", i * 2)
        };
        csv.push_str(&format!("{i},user{i}@example.com,{raw},{}\n", i * 5));
    }
    let csv_path = dir.join("events.csv");
    fs::write(&csv_path, &csv).map_err(|e| e.to_string())?;
    let loaded = load_instant_source(
        &csv_path.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?;

    let mut cache = StageCache::new();
    let pipe1 = "where(.amount >= 100) |> derive(parsed: .raw_code.try_parse_int()) |> where(.amount <= 500) |> sort_desc(.amount)";
    let rep1 = trace_pipeline_with_cache(
        &loaded,
        pipe1,
        &dir,
        None,
        &mut cache,
        &TraceOpts {
            why_dropped: Some(("id".to_string(), "5".to_string())),
            blame_null: Some("parsed".to_string()),
        },
    )?;

    assert_eq!(rep1.stages.len(), 5);
    assert_eq!(rep1.stages[0].rows_out, 300);
    assert!(rep1.stages[1].delta_rows < 0);
    assert!(
        rep1.why_dropped
            .iter()
            .any(|d| d.stage == 1 && d.operator.contains("where(.amount >= 100)")),
        "expected stage 1 drop reason for id=5: {:?}",
        rep1.why_dropped
    );
    assert!(
        rep1.null_blame
            .iter()
            .any(|b| b.stage == 2 && b.column == "parsed" && b.newly_null > 0),
        "expected stage 2 null blame for `parsed`: {:?}",
        rep1.null_blame
    );

    let term = render_trace_terminal(&rep1, None);
    assert!(term.contains("Why Dropped:"));
    assert!(term.contains("Null Blame:"));
    assert!(!term.contains("user5@example.com"));
    let json = render_trace_json(&rep1);
    assert!(json.contains("\"stages\":") && json.contains("\"why_dropped\":"));

    // Incremental `--watch` edit: change ONLY the final stage (stage 4), verify stages 0..=3
    // hit the in-memory `StageCache` and re-evaluation completes in < 50 ms!
    let pipe2 = "where(.amount >= 100) |> derive(parsed: .raw_code.try_parse_int()) |> where(.amount <= 500) |> sort_by(.amount)";
    let rep2 = trace_pipeline_with_cache(
        &loaded,
        pipe2,
        &dir,
        None,
        &mut cache,
        &TraceOpts::default(),
    )?;
    assert!(rep2.stages[0].cache_hit);
    assert!(rep2.stages[1].cache_hit);
    assert!(rep2.stages[2].cache_hit);
    assert!(rep2.stages[3].cache_hit);
    assert!(!rep2.stages[4].cache_hit);
    assert!(
        rep2.total_elapsed_us < 50_000,
        "incremental hot-reload must complete in <50ms, took {} us",
        rep2.total_elapsed_us
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

const ORDERS_MIN_CSV: &str = "order_id,email,region,amount_cents\n\
1,a@example.com,East,100\n\
2,b@example.com,West,250\n\
3,c@example.com,East,50\n";

fn orders_min_stage_rows(
    tag: &str,
    pipeline: &str,
    cache: &mut StageCache,
) -> Result<Vec<usize>, String> {
    let dir = temp_dir(tag);
    fs::write(dir.join("orders_min.csv"), ORDERS_MIN_CSV).map_err(|e| e.to_string())?;
    let loaded = load_instant_source("orders_min.csv", &dir, &InstantLoadOpts::default())?;
    let report =
        trace_pipeline_with_cache(&loaded, pipeline, &dir, None, cache, &TraceOpts::default());
    let _ = fs::remove_dir_all(&dir);
    Ok(report?.stages.iter().map(|s| s.rows_out).collect())
}

#[test]
fn group_by_stage_keeps_its_rows_and_groups_the_stage_after_it() -> TestResult {
    let mut cache = StageCache::new();
    assert_eq!(
        orders_min_stage_rows(
            "group_summarize",
            "group_by(.region) |> summarize(rev: sum(.amount_cents)) |> where(.rev == 150 or .rev == 250)",
            &mut cache,
        )?,
        [3, 3, 2, 2]
    );
    let cached = cache.len();
    assert_eq!(
        orders_min_stage_rows(
            "group_cached",
            "group_by(.region) |> summarize(n: count())",
            &mut cache,
        )?,
        [3, 3, 2]
    );
    assert_eq!(cache.len(), cached + 1);
    assert_eq!(
        orders_min_stage_rows(
            "group_last",
            "where(.amount_cents > 60) |> group_by(.region)",
            &mut StageCache::new(),
        )?,
        [3, 2, 2]
    );
    Ok(())
}

#[test]
fn failing_stage_names_its_stage_number() -> TestResult {
    let Err(err) = orders_min_stage_rows(
        "stage_number",
        "where(.amount_cents > 60) |> where(.nope > 1)",
        &mut StageCache::new(),
    ) else {
        return Err("expected stage 2 to fail".to_string());
    };
    assert!(err.starts_with("stage 2: error[E0201]"), "{err}");
    assert!(err.contains("unknown column `.nope`"), "{err}");
    Ok(())
}

fn tagged_events(tag: &str) -> Result<(PathBuf, LoadedSource), String> {
    let dir = temp_dir(tag);
    let mut csv = String::from("id,email,ssn,amount\n");
    for i in 1..=5000 {
        csv.push_str(&format!(
            "{i},user{i}@example.com,{},{}\n",
            100_000_000 + i,
            i * 5
        ));
    }
    fs::write(dir.join("events.csv"), csv).map_err(|e| e.to_string())?;
    let loaded = load_instant_source("events.csv", &dir, &InstantLoadOpts::default())?;
    Ok((dir, loaded))
}

#[test]
fn stage_rows_equal_dana_q_on_the_same_prefix_and_survive_the_cache() -> TestResult {
    let (dir, loaded) = tagged_events("prefix_rows")?;
    let pipeline = "where(.amount > 5000) |> derive(double: .amount * 2) |> summarize(n: count(), total: sum(.double))";
    let mut cache = StageCache::new();
    let mut trace = || {
        trace_pipeline_with_cache(
            &loaded,
            pipeline,
            &dir,
            None,
            &mut cache,
            &TraceOpts::default(),
        )
    };

    let first = trace()?;
    let rows: Vec<usize> = first.stages.iter().map(|s| s.rows_out).collect();
    assert_eq!(rows, [5000, 4000, 4000, 1]);
    for (stage, range) in first.stages[1..]
        .iter()
        .zip(split_pipeline_stages(pipeline))
    {
        let prefix = format!("{} |> count()", &pipeline[..range.end]);
        let out = Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&dir)
            .args(["q", "events.csv", &prefix])
            .output()
            .map_err(|e| e.to_string())?;
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            stage.rows_out.to_string(),
            "{prefix}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let second = trace()?;
    assert!(second.stages.iter().all(|s| s.cache_hit));
    assert_eq!(
        second.stages.iter().map(|s| s.rows_out).collect::<Vec<_>>(),
        rows
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn why_dropped_and_null_blame_on_a_tagged_column_show_no_tagged_value() -> TestResult {
    let (dir, loaded) = tagged_events("tagged_blame")?;
    let report = trace_pipeline_with_cache(
        &loaded,
        "where(.id > 10) |> derive(parsed: .email.try_parse_int())",
        &dir,
        None,
        &mut StageCache::new(),
        &TraceOpts {
            why_dropped: Some(("email".to_string(), "user7@example.com".to_string())),
            blame_null: Some("parsed".to_string()),
        },
    );
    let _ = fs::remove_dir_all(&dir);
    let report = report?;

    let [dropped] = report.why_dropped.as_slice() else {
        return Err(format!("expected one drop: {:?}", report.why_dropped));
    };
    assert_eq!(
        (dropped.stage, dropped.matched_before, dropped.matched_after),
        (1, 1, 0)
    );
    let [blame] = report.null_blame.as_slice() else {
        return Err(format!("expected one blame: {:?}", report.null_blame));
    };
    assert_eq!((blame.stage, blame.newly_null), (2, 4990));

    let shown = render_trace_terminal(&report, None) + &render_trace_json(&report);
    assert!(shown.contains("matching `email=[REDACTED]`"), "{shown}");
    assert!(!shown.contains("user7@example.com"), "{shown}");
    Ok(())
}

#[test]
fn table_method_stage_fails_with_a_pointer_to_dana_q() -> TestResult {
    let (dir, loaded) = tagged_events("table_method")?;
    let result = trace_pipeline_with_cache(
        &loaded,
        "where(.id > 10) |> sum(.ssn)",
        &dir,
        None,
        &mut StageCache::new(),
        &TraceOpts::default(),
    );
    let _ = fs::remove_dir_all(&dir);
    let Err(err) = result else {
        return Err("expected the `sum` stage to fail".to_string());
    };
    assert!(err.starts_with("stage 2: `sum(.ssn)`"), "{err}");
    assert!(err.contains("`dana q`"), "{err}");
    assert!(
        !err.contains("E0301") && !err.contains("499012502445"),
        "{err}"
    );
    Ok(())
}
