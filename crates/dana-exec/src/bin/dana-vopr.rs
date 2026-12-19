#![forbid(unsafe_code)]

use dana_exec::vopr::{VoprConfig, VoprSuite, run_vopr};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

fn main() -> ExitCode {
    match run_cli() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("dana-vopr error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut start_seed = 1u64;
    let mut seeds = 50u64;
    let mut suite = VoprSuite::All;
    let mut lean_bin: Option<PathBuf> = None;
    let mut pg_uri: Option<String> = None;
    let mut require_lean = false;
    let mut shrink = true;
    let mut require_coverage = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "missing value for --seed".to_owned())?;
                start_seed = parse_u64(val)?;
            }
            "--seeds" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "missing value for --seeds".to_owned())?;
                seeds = parse_u64(val)?;
            }
            "--suite" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "missing value for --suite".to_owned())?;
                suite = match val.as_str() {
                    "all" => VoprSuite::All,
                    "diff" => VoprSuite::Diff,
                    "ni" | "noninterference" => VoprSuite::NonInterference,
                    "fault" => VoprSuite::Fault,
                    other => return Err(format!("unknown --suite '{other}'")),
                };
            }
            "--lean-bin" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "missing value for --lean-bin".to_owned())?;
                lean_bin = Some(PathBuf::from(val));
            }
            "--pg-uri" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "missing value for --pg-uri".to_owned())?;
                pg_uri = Some(val.clone());
            }
            "--require-lean" => {
                require_lean = true;
            }
            "--no-shrink" => {
                shrink = false;
            }
            "--no-coverage-gate" => {
                require_coverage = false;
            }
            "-h" | "--help" => {
                println!(
                    "Usage: dana-vopr [--seed N] [--seeds COUNT] [--suite all|diff|ni|fault] [--lean-bin PATH] [--require-lean] [--no-shrink] [--no-coverage-gate]"
                );
                return Ok(());
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
        i += 1;
    }

    if lean_bin.is_none() {
        let default_lean = PathBuf::from("formal/.lake/build/bin/danacore");
        if default_lean.is_file() {
            lean_bin = Some(default_lean);
        }
    }
    if require_lean && lean_bin.as_ref().is_none_or(|p| !p.is_file()) {
        return Err(
            "missing Lean binary (formal/.lake/build/bin/danacore); run `make lean-bin`".into(),
        );
    }

    let cfg = VoprConfig {
        start_seed,
        seeds,
        suite,
        lean_bin,
        pg_uri,
        shrink,
        require_coverage,
    };
    let t0 = Instant::now();
    match run_vopr(&cfg) {
        Ok(summary) => {
            let elapsed = t0.elapsed().as_secs_f64();
            println!(
                "VOPR PASS: {} seeds (start={start_seed}, suite={suite:?}, lean={}, pg={}) in {elapsed:.2}s",
                summary.seeds_run,
                cfg.lean_bin.is_some(),
                cfg.pg_uri.is_some()
            );
            println!("Rare-event coverage (sometimes!):");
            for (tag, count) in &summary.report.events {
                println!("  {tag:<32} {count}");
            }
            Ok(())
        }
        Err(fail) => {
            let mut out = format!(
                "VOPR FAIL [engine={} seed={}]: {}",
                fail.engine, fail.seed, fail.message
            );
            if let Some(dana) = fail.shrunk_dana {
                out.push_str(&format!(
                    "\n--- shrunk reproducer (dims={:?}, facts={:?}) ---\n{dana}",
                    fail.shrunk_dims, fail.shrunk_facts
                ));
            }
            Err(out)
        }
    }
}

fn parse_u64(raw: &str) -> Result<u64, String> {
    if let Some(hex) = raw.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex u64 '{raw}': {e}"))
    } else {
        raw.parse::<u64>()
            .map_err(|e| format!("invalid u64 '{raw}': {e}"))
    }
}
