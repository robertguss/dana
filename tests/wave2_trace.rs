use std::fs;
use std::path::PathBuf;

use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::vm::trace::{
    StageCache, TraceOpts, render_trace_json, render_trace_terminal, trace_pipeline_with_cache,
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
