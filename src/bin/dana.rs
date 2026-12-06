#![forbid(unsafe_code)]
use dana::{
    frontend::{check_source, fake_source, format_source, run_tests},
    host::{
        lock::{SchemaLock, parse_lock},
        policy::{Policy, intersect_policies, parse_policy},
    },
};
use std::{
    env, fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
};

const GUIDE_REFERENCE: &str = include_str!("../../docs/REFERENCE.md");
const GUIDE_PRIVACY: &str = include_str!("../../docs/PRIVACY.md");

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
        return Err(usage());
    };
    let rest: Vec<String> = args.collect();
    if cmd != "run" && rest.iter().any(|a| a == "--allow-export") {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    match cmd.as_str() {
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
        "fake" => {
            let (file, rows, seed) = parse_fake_args(&rest)?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let out = fake_source(&bytes, rows, seed).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            io::stdout()
                .write_all(out.as_bytes())
                .map_err(|e| format!("write error: {e}"))
        }
        "check" => {
            let (file, policy, lock) = parse_host_args(&rest, "check")?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let unit = check_source(&bytes, &policy, lock.as_ref()).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            writeln!(io::stdout(), "ok (digest: {})", dana::ir::hex(&unit.digest))
                .map_err(|e| format!("write error: {e}"))
        }
        "test" => {
            let (file, policy, lock) = parse_host_args(&rest, "test")?;
            let bytes = fs::read(&file).map_err(|e| format!("failed to read file: {e}"))?;
            let summary = run_tests(&bytes, &policy, lock.as_ref()).map_err(|d| {
                let txt = std::str::from_utf8(&bytes).ok();
                d.render(txt)
            })?;
            writeln!(io::stdout(), "ok ({} passed)", summary.passed)
                .map_err(|e| format!("write error: {e}"))
        }
        "run" => dana::runtime::run_cli(&rest),
        "explain" => dana::runtime::explain::explain_cli(&rest),
        "schema-sync" => dana::runtime::schema_sync::schema_sync_cli(&rest),
        "infer-schema" => dana::runtime::infer_schema::infer_schema_cli(&rest),
        _ => Err(usage()),
    }
}

fn usage() -> String {
    "usage: dana <check|format|test|fake|guide|run|explain|schema-sync|infer-schema> [options] [FILE]".into()
}

fn single_file_arg(rest: &[String], cmd: &str) -> Result<PathBuf, String> {
    if rest.len() != 1 || rest[0].starts_with('-') {
        return Err(format!("usage: dana {cmd} FILE"));
    }
    Ok(PathBuf::from(&rest[0]))
}

fn parse_fake_args(rest: &[String]) -> Result<(PathBuf, usize, u64), String> {
    let mut rows = 3usize;
    let mut seed = 1u64;
    let mut file: Option<PathBuf> = None;
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--rows" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing value for --rows".to_owned())?;
                rows = val
                    .parse::<usize>()
                    .map_err(|_| "invalid --rows count".to_owned())?;
            }
            "--seed" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing value for --seed".to_owned())?;
                seed = val
                    .parse::<u64>()
                    .map_err(|_| "invalid --seed value".to_owned())?;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{arg}' for dana fake"));
            }
            arg => {
                if file.is_some() {
                    return Err("unexpected extra file argument for dana fake".into());
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }
    let f = file.ok_or_else(|| "usage: dana fake [--rows N] [--seed N] FILE".to_owned())?;
    Ok((f, rows, seed))
}

fn parse_host_args(
    rest: &[String],
    cmd: &str,
) -> Result<(PathBuf, Policy, Option<SchemaLock>), String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut file: Option<PathBuf> = None;
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --lock".to_owned())?;
                if lock_path.is_some() {
                    return Err("duplicate --lock flag".into());
                }
                lock_path = Some(PathBuf::from(val));
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{arg}' for dana {cmd}"));
            }
            arg => {
                if file.is_some() {
                    return Err(format!("unexpected extra argument '{arg}'"));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }
    let file =
        file.ok_or_else(|| format!("usage: dana {cmd} [--policy PATH]... [--lock PATH] FILE"))?;

    let mut all_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        all_policy_paths.extend(env::split_paths(&env_pol));
    }
    all_policy_paths.extend(policy_paths);

    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => lock_path = Some(env_lp),
            _ => {}
        }
    }

    let mut parsed_policies = Vec::with_capacity(all_policy_paths.len());
    for p in all_policy_paths {
        let bytes =
            fs::read(&p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
        let pol =
            parse_policy(&bytes).map_err(|e| format!("policy error in {}: {e}", p.display()))?;
        parsed_policies.push(pol);
    }
    let policy = intersect_policies(&parsed_policies);

    let lock = if let Some(lp) = lock_path {
        let bytes =
            fs::read(&lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
        Some(parse_lock(&bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?)
    } else {
        None
    };

    Ok((file, policy, lock))
}
