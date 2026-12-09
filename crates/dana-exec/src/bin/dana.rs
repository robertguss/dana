#![forbid(unsafe_code)]
use dana_core::frontend::{check_source, format_source};
use dana_exec::{runtime::parse_source_args, vm::fixtures::run_tests};
use std::{
    env, fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
};

const GUIDE_REFERENCE: &str = include_str!("../../../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../../../docs/PRIVACY.md");
const USAGE: &str = "usage: dana <check|format|test|guide|run|dry-run|explain|schema-sync|infer-schema|mcp> [options] [FILE]\n       dana --help | --version";

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        return Err(USAGE.into());
    };
    let rest: Vec<String> = args.collect();
    if cmd != "run"
        && rest
            .iter()
            .any(|a| a == "--allow-export" || a.starts_with("--allow-export="))
    {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    match cmd.as_str() {
        "--help" if rest.is_empty() => {
            writeln!(io::stdout(), "{USAGE}").map_err(|e| format!("write error: {e}"))
        }
        "--version" if rest.is_empty() => {
            writeln!(io::stdout(), "dana {}", env!("CARGO_PKG_VERSION"))
                .map_err(|e| format!("write error: {e}"))
        }
        "guide" => {
            if !rest.is_empty() {
                return Err("dana guide takes no arguments".into());
            }
            let mut out = io::stdout();
            out.write_all(GUIDE_REFERENCE.as_bytes())
                .map_err(|e| format!("write error: {e}"))?;
            out.write_all(b"\n")
                .map_err(|e| format!("write error: {e}"))?;
            out.write_all(GUIDE_PRIVACY.as_bytes())
                .map_err(|e| format!("write error: {e}"))?;
            Ok(())
        }
        "format" => {
            let file = single_file_arg(&rest, "format")?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let formatted = format_source(&bytes).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            io::stdout()
                .write_all(formatted.as_bytes())
                .map_err(|e| format!("write error: {e}"))
        }
        "check" => {
            let (file, policy, lock) = parse_source_args(&rest, "check")?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let unit = check_source(&bytes, &policy, lock.as_ref()).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            writeln!(
                io::stdout(),
                "ok (digest: {})",
                dana_core::ir::hex(&unit.digest)
            )
            .map_err(|e| format!("write error: {e}"))
        }
        "test" => {
            let (file, policy, lock) = parse_source_args(&rest, "test")?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let summary = run_tests(&bytes, &policy, lock.as_ref()).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            writeln!(io::stdout(), "ok ({} passed)", summary.passed)
                .map_err(|e| format!("write error: {e}"))
        }
        "run" => dana_exec::runtime::run_cli(&rest),
        "dry-run" => dana_exec::runtime::dry_run::dry_run_cli(&rest),
        "explain" => dana_exec::runtime::explain::explain_cli(&rest),
        "schema-sync" => dana_exec::runtime::schema_sync::schema_sync_cli(&rest),
        "infer-schema" => dana_exec::runtime::infer_schema::infer_schema_cli(&rest),
        "mcp" => dana_exec::mcp::mcp_cli(&rest),
        "--mcp-worker" => dana_exec::mcp::mcp_worker_cli(&rest),
        _ => Err(USAGE.into()),
    }
}

fn single_file_arg(rest: &[String], cmd: &str) -> Result<PathBuf, String> {
    if rest.len() != 1 || rest[0].starts_with('-') {
        return Err(format!("usage: dana {cmd} FILE"));
    }
    Ok(PathBuf::from(&rest[0]))
}
