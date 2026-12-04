//! CLI entrypoint for `dana twin` — aggregate-only multi-table synthetic twins.

use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use crate::core::check::policy_allows_export;
use crate::core::syntax::{Policy, TagSet};
use crate::formats::twin::{
    FkSpec, TwinExtractOpts, TwinOutputFormat, TwinSynthOpts, extract_multi_table_profile,
    load_twin_sources, synthesize_twin_checked,
};

pub(crate) fn cmd_twin(args: &[String]) -> i32 {
    let mut from_specs: Vec<String> = Vec::new();
    let mut db_uri: Option<String> = None;
    let mut fks: Vec<FkSpec> = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut rows: Option<usize> = None;
    let mut scale = 1.0_f64;
    let mut seed = 42u64;
    let mut min_group_size = 5usize;
    let mut epsilon: Option<f64> = None;
    let mut format: Option<TwinOutputFormat> = None;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--from=") {
            from_specs.push(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--db=") {
            db_uri = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--fk=") {
            match parse_fk_spec(v) {
                Ok(fk) => fks.push(fk),
                Err(e) => {
                    eprintln!("dana twin: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--out=") {
            out_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--rows=") {
            match v.parse::<usize>() {
                Ok(n) if n > 0 => rows = Some(n),
                _ => {
                    eprintln!("dana twin: invalid `--rows` `{v}`");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--scale=") {
            match v.parse::<f64>() {
                Ok(f) if f > 0.0 && f.is_finite() => scale = f,
                _ => {
                    eprintln!("dana twin: invalid `--scale` `{v}`");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--seed=") {
            match v.parse::<u64>() {
                Ok(s) => seed = s,
                Err(_) => {
                    eprintln!("dana twin: invalid `--seed` `{v}`");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--min-group-size=") {
            match v.parse::<usize>() {
                Ok(k) if k >= 2 => min_group_size = k,
                _ => {
                    eprintln!("dana twin: `--min-group-size` must be >= 2");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--epsilon=") {
            match v.parse::<f64>() {
                Ok(e) if e > 0.0 && e.is_finite() => epsilon = Some(e),
                _ => {
                    eprintln!("dana twin: `--epsilon` must be a positive finite number");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--format=") {
            match TwinOutputFormat::parse(v) {
                Ok(f) => format = Some(f),
                Err(e) => {
                    eprintln!("dana twin: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--from" | "-f" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--from` requires a source");
                        return 2;
                    };
                    from_specs.push(v.clone());
                }
                "--db" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--db` requires a URI");
                        return 2;
                    };
                    db_uri = Some(v.clone());
                }
                "--fk" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--fk` requires `child.col=parent.col`");
                        return 2;
                    };
                    match parse_fk_spec(v) {
                        Ok(fk) => fks.push(fk),
                        Err(e) => {
                            eprintln!("dana twin: {e}");
                            return 2;
                        }
                    }
                }
                "--out" | "-o" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--out` requires a path");
                        return 2;
                    };
                    out_path = Some(PathBuf::from(v));
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--policy` requires a path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--rows" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--rows` requires a positive integer");
                        return 2;
                    };
                    match v.parse::<usize>() {
                        Ok(n) if n > 0 => rows = Some(n),
                        _ => {
                            eprintln!("dana twin: invalid `--rows` `{v}`");
                            return 2;
                        }
                    }
                }
                "--scale" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--scale` requires a positive number");
                        return 2;
                    };
                    match v.parse::<f64>() {
                        Ok(f) if f > 0.0 && f.is_finite() => scale = f,
                        _ => {
                            eprintln!("dana twin: invalid `--scale` `{v}`");
                            return 2;
                        }
                    }
                }
                "--seed" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--seed` requires an integer");
                        return 2;
                    };
                    match v.parse::<u64>() {
                        Ok(s) => seed = s,
                        Err(_) => {
                            eprintln!("dana twin: invalid `--seed` `{v}`");
                            return 2;
                        }
                    }
                }
                "--min-group-size" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--min-group-size` requires an integer >= 2");
                        return 2;
                    };
                    match v.parse::<usize>() {
                        Ok(k) if k >= 2 => min_group_size = k,
                        _ => {
                            eprintln!("dana twin: `--min-group-size` must be >= 2");
                            return 2;
                        }
                    }
                }
                "--epsilon" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--epsilon` requires a positive number");
                        return 2;
                    };
                    match v.parse::<f64>() {
                        Ok(e) if e > 0.0 && e.is_finite() => epsilon = Some(e),
                        _ => {
                            eprintln!("dana twin: `--epsilon` must be positive");
                            return 2;
                        }
                    }
                }
                "--format" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana twin: `--format` requires sqlite|parquet|csv");
                        return 2;
                    };
                    match TwinOutputFormat::parse(v) {
                        Ok(f) => format = Some(f),
                        Err(e) => {
                            eprintln!("dana twin: {e}");
                            return 2;
                        }
                    }
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana twin [--from SOURCE]... [--db URI] [--fk child.col=parent.col]... [--rows N] [--scale F] [--seed S] [--min-group-size K] [--epsilon E] [--format sqlite|parquet|csv] [--policy FILE] --out PATH"
                    );
                    println!(
                        "without --format, an --out PATH ending in .csv or .parquet writes that one file for a single-table twin; any other PATH writes a SQLite database"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana twin: unknown flag `{flag}`");
                    return 2;
                }
                pos => from_specs.push(pos.to_string()),
            }
        }
        i += 1;
    }

    let Some(out_path) = out_path else {
        eprintln!("dana twin: missing required `--out PATH`");
        return 2;
    };
    let out_ext = out_path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    let (format, single_file) = match (format, out_ext.as_deref()) {
        (Some(f), _) => (f, false),
        (None, Some("csv")) => (TwinOutputFormat::Csv, true),
        (None, Some("parquet")) => (TwinOutputFormat::Parquet, true),
        (None, _) => (TwinOutputFormat::Sqlite, false),
    };

    let cwd = match std::env::current_dir().and_then(fs::canonicalize) {
        Ok(dir) => dir,
        Err(e) => {
            eprintln!("dana twin: cannot resolve working directory: {e}");
            return 1;
        }
    };
    let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana twin: {}", d.message());
            return 1;
        }
    };
    if let Some(ref pol) = policy {
        if pol.forbid_write_files {
            eprintln!("dana twin: `dana.policy` sets `forbid write_files`");
            return 1;
        }
        if let Some(pol_k) = pol
            .min_group_size
            .to_i64()
            .and_then(|v| usize::try_from(v).ok())
        {
            min_group_size = min_group_size.max(pol_k);
        }
    }

    let extract_opts = TwinExtractOpts {
        min_group_size,
        epsilon,
        explicit_fks: fks,
    };
    let streamed = match (db_uri.as_deref(), from_specs.as_slice()) {
        (None, [source]) => {
            crate::formats::twin::extract_streamed_csv_twin(source, &cwd, &extract_opts, seed)
        }
        _ => None,
    };
    let profile = match streamed.unwrap_or_else(|| {
        let sources = load_twin_sources(db_uri.as_deref(), &from_specs, &cwd)?;
        extract_multi_table_profile(&sources, &extract_opts)
    }) {
        Ok(profile) => profile,
        Err(e) => {
            eprintln!("dana twin: {e}");
            return 1;
        }
    };
    match synthesize_twin_checked(
        &profile,
        &out_path,
        &TwinSynthOpts {
            seed,
            row_override: rows,
            scale,
            format,
            single_file,
        },
        |dst| {
            if let Some(pol) = &policy {
                check_twin_export(pol, &cwd, dst)
            } else {
                Ok(dst.to_path_buf())
            }
        },
    ) {
        Ok(res) => {
            println!(
                "synthesized {} table(s) -> {} (manifest: {})",
                res.tables.len(),
                res.out_path.display(),
                res.manifest_path.display()
            );
            0
        }
        Err(e) => {
            eprintln!("dana twin: {e}");
            1
        }
    }
}

fn check_twin_export(policy: &Policy, cwd: &Path, dst: &Path) -> Result<PathBuf, String> {
    let denied = || {
        format!(
            "output path `{}` is denied by `dana.policy` `allow export` rules",
            dst.display()
        )
    };
    let rel = if dst.is_absolute() {
        dst.strip_prefix(cwd).map_err(|_| denied())?
    } else {
        dst
    };
    let allowed = |path: &Path| {
        // Normalize `.` and OS separators, but never reinterpret a literal backslash on Unix.
        let parts = path
            .components()
            .filter(|c| *c != std::path::Component::CurDir)
            .map(|c| c.as_os_str().to_str())
            .collect::<Option<Vec<_>>>();
        parts.is_some_and(|p| policy_allows_export(policy, &p.join("/"), &TagSet::empty()))
    };
    if !allowed(rel) {
        return Err(denied());
    }
    let mut physical = cwd.to_path_buf();
    if let Some(parent) = rel.parent() {
        for part in parent.components() {
            physical.push(part);
            match fs::symlink_metadata(&physical) {
                Ok(meta) if meta.is_symlink() => {
                    physical = fs::canonicalize(&physical).map_err(|_| denied())?;
                    if !physical.starts_with(cwd) {
                        return Err(denied());
                    }
                }
                Ok(_) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(_) => return Err(denied()),
            }
        }
    }
    physical.push(rel.file_name().ok_or_else(denied)?);
    if !physical.strip_prefix(cwd).is_ok_and(allowed) {
        return Err(denied());
    }
    Ok(physical)
}

fn parse_fk_spec(raw: &str) -> Result<FkSpec, String> {
    let Some((lhs, rhs)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `--fk` `{raw}` (expected `child_table.col=parent_table.col`)"
        ));
    };
    let Some((ct, cc)) = lhs.trim().split_once('.') else {
        return Err(format!("invalid `--fk` left side `{lhs}`"));
    };
    let Some((pt, pc)) = rhs.trim().split_once('.') else {
        return Err(format!("invalid `--fk` right side `{rhs}`"));
    };
    Ok(FkSpec {
        child_table: ct.trim().to_string(),
        child_col: cc.trim().to_string(),
        parent_table: pt.trim().to_string(),
        parent_col: pc.trim().to_string(),
    })
}
