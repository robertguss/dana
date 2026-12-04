//! CLI entrypoint for `dana trace` (pipeline X-Ray waterfall, `--why-dropped`, `--blame-null`, `--watch`).

use std::fs;
use std::path::PathBuf;
use std::thread;
use std::time::{Duration, SystemTime};

use crate::formats::glob::{InstantLoadOpts, load_instant_source};
use crate::vm::trace::{
    StageCache, TraceOpts, TraceReport, render_trace_json, render_trace_terminal,
    trace_pipeline_with_cache,
};

pub(crate) fn cmd_trace(args: &[String]) -> i32 {
    let mut from_spec: Option<String> = None;
    let mut positionals: Vec<String> = Vec::new();
    let mut policy_path: Option<PathBuf> = None;
    let mut why_dropped: Option<(String, String)> = None;
    let mut blame_null: Option<String> = None;
    let mut watch = false;
    let mut interval_ms = 250u64;
    let mut json_out = false;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--from=") {
            from_spec = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--why-dropped=") {
            match parse_kv_filter(v) {
                Ok(pair) => why_dropped = Some(pair),
                Err(e) => {
                    eprintln!("dana trace: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--blame-null=") {
            blame_null = Some(v.trim_start_matches('.').to_string());
        } else if let Some(v) = arg.strip_prefix("--interval-ms=") {
            if let Ok(ms) = v.parse::<u64>() {
                interval_ms = ms.max(50);
            }
        } else {
            match arg {
                "--from" | "-f" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana trace: `--from` requires a source");
                        return 2;
                    };
                    from_spec = Some(v.clone());
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana trace: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--why-dropped" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana trace: `--why-dropped` requires `col=value`");
                        return 2;
                    };
                    match parse_kv_filter(v) {
                        Ok(pair) => why_dropped = Some(pair),
                        Err(e) => {
                            eprintln!("dana trace: {e}");
                            return 2;
                        }
                    }
                }
                "--blame-null" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana trace: `--blame-null` requires `.col`");
                        return 2;
                    };
                    blame_null = Some(v.trim_start_matches('.').to_string());
                }
                "--watch" => watch = true,
                "--json" => json_out = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana trace [--from SOURCE] [--why-dropped col=val] [--blame-null .col] [--watch] [--json] [--policy FILE] [SOURCE] \"<pipeline>\""
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana trace: unknown flag `{flag}`");
                    return 2;
                }
                pos => positionals.push(pos.to_string()),
            }
        }
        i += 1;
    }

    let (source_spec, pipeline_or_file) = match (from_spec, positionals.as_slice()) {
        (Some(src), [pipe]) => (src, pipe.clone()),
        (None, [src, pipe]) => (src.clone(), pipe.clone()),
        _ => {
            eprintln!(
                "dana trace: expected `<SOURCE> \"<pipeline>\"` or `--from SOURCE \"<pipeline>\"`"
            );
            return 2;
        }
    };

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana trace: {}", d.message());
            return 1;
        }
    };

    let opts = TraceOpts {
        why_dropped,
        blame_null,
    };
    let mut cache = StageCache::new();
    let mut prev_report: Option<TraceReport> = None;

    let pipe_path = PathBuf::from(&pipeline_or_file);
    let pipe_is_file = pipe_path.is_file();

    let mut run_once = |prev: &mut Option<TraceReport>| -> i32 {
        let pipe_text = if pipe_is_file {
            match fs::read_to_string(&pipe_path) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("dana trace: cannot read `{}`: {e}", pipe_path.display());
                    return 1;
                }
            }
        } else {
            pipeline_or_file.clone()
        };
        let report = crate::vm::trace::trace_csv_counts(
            &source_spec,
            &pipe_text,
            &cwd,
            policy.as_ref(),
            &opts,
        )
        .unwrap_or_else(|| {
            let loaded = load_instant_source(&source_spec, &cwd, &InstantLoadOpts::default())?;
            trace_pipeline_with_cache(
                &loaded,
                &pipe_text,
                &cwd,
                policy.as_ref(),
                &mut cache,
                &opts,
            )
        });
        match report {
            Ok(rep) => {
                if json_out {
                    print!("{}", render_trace_json(&rep));
                } else {
                    print!("{}", render_trace_terminal(&rep, prev.as_ref()));
                }
                *prev = Some(rep);
                0
            }
            Err(e) => {
                eprintln!("dana trace: {e}");
                1
            }
        }
    };

    let rc = run_once(&mut prev_report);
    if !watch {
        return rc;
    }

    let watch_target = if pipe_is_file {
        pipe_path.clone()
    } else {
        PathBuf::from(&source_spec)
    };
    let mut last_mtime = file_mtime(&watch_target);
    loop {
        thread::sleep(Duration::from_millis(interval_ms));
        let cur_mtime = file_mtime(&watch_target);
        if cur_mtime != last_mtime {
            last_mtime = cur_mtime;
            let _ = run_once(&mut prev_report);
        }
    }
}

fn file_mtime(path: &PathBuf) -> Option<SystemTime> {
    fs::metadata(path).ok().and_then(|m| m.modified().ok())
}

fn parse_kv_filter(raw: &str) -> Result<(String, String), String> {
    let Some((k, v)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `--why-dropped` `{raw}` (expected `col=val`)"
        ));
    };
    let col = k.trim().trim_start_matches('.');
    if col.is_empty() {
        return Err("`--why-dropped` column name cannot be empty".to_string());
    }
    Ok((col.to_string(), v.trim().to_string()))
}
