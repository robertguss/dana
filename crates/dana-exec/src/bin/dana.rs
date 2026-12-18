#![forbid(unsafe_code)]
use dana_core::frontend::{check_bundle, format_source};
use dana_exec::{
    runtime::{load_entry_workspace, parse_source_args},
    vm::fixtures::run_tests_bundle,
};
use std::{
    env, fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
};

const GUIDE_REFERENCE: &str = include_str!("../../../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../../../docs/PRIVACY.md");
const USAGE: &str = "usage: dana <check|format|test|guide|run|dry-run|explain|ledger|schema-sync|infer-schema|mcp> [options] [FILE]\n       dana --help | --version";

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            let clean =
                dana_core::firewall::FirewallRules::<Vec<u8>>::default().scrub_text(&msg, true);
            let _ = writeln!(io::stderr(), "{clean}");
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
    if cmd != "dry-run"
        && rest
            .iter()
            .any(|a| a == "--allow-preview" || a.starts_with("--allow-preview="))
    {
        return Err("--allow-preview is only accepted by 'dana dry-run'".into());
    }
    if cmd != "explain"
        && rest
            .iter()
            .any(|a| a == "--show-constants" || a.starts_with("--show-constants="))
    {
        return Err("--show-constants is only accepted by 'dana explain'".into());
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
            let args = parse_source_args(&rest, "check")?;
            let bundle = load_entry_workspace(&args.file)?;
            let unit = check_bundle(&bundle, &args.params, &args.policy, args.lock.as_ref())
                .map_err(|d| d.render())?;
            writeln!(
                io::stdout(),
                "ok (digest: {})",
                dana_core::ir::hex(&unit.digest)
            )
            .map_err(|e| format!("write error: {e}"))
        }
        "test" => {
            let args = parse_source_args(&rest, "test")?;
            let bundle = load_entry_workspace(&args.file)?;
            let summary = run_tests_bundle(&bundle, &args.params, &args.policy, args.lock.as_ref())
                .map_err(|d| d.render())?;
            writeln!(io::stdout(), "ok ({} passed)", summary.passed)
                .map_err(|e| format!("write error: {e}"))
        }
        "run" => dana_exec::runtime::run_cli(&rest),
        "dry-run" => dana_exec::runtime::dry_run::dry_run_cli(&rest),
        "explain" => dana_exec::runtime::explain::explain_cli(&rest),
        "ledger" => dana_exec::runtime::ledger_cli(&rest),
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
