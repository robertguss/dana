//! CLI entrypoint for `dana twin` — aggregate-only multi-table synthetic twins.

use std::path::PathBuf;

use crate::formats::twin::{
    FkSpec, TwinExtractOpts, TwinOutputFormat, TwinSynthOpts, extract_multi_table_profile,
    load_twin_sources, synthesize_twin,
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

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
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
        if !pol.allow_export.is_empty() {
            let abs_out = if out_path.is_absolute() {
                out_path.clone()
            } else {
                cwd.join(&out_path)
            };
            let rel = abs_out.strip_prefix(&cwd).unwrap_or(&abs_out);
            let rel_norm = rel
                .to_string_lossy()
                .replace('\\', "/")
                .trim_start_matches("./")
                .to_string();
            let allowed = !rel.is_absolute()
                && !rel_norm.starts_with("..")
                && pol.allow_export.iter().any(|(prefix, _)| {
                    let p = prefix
                        .replace('\\', "/")
                        .trim_start_matches("./")
                        .trim_end_matches('/')
                        .to_string();
                    p == "*"
                        || p == "."
                        || rel_norm == p
                        || (!p.is_empty() && rel_norm.starts_with(&format!("{p}/")))
                });
            if !allowed {
                eprintln!(
                    "dana twin: output path `{}` is denied by `dana.policy` `allow export` rules",
                    out_path.display()
                );
                return 1;
            }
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
        seed,
        explicit_fks: fks,
    };
    let streamed = match (db_uri.as_deref(), from_specs.as_slice()) {
        (None, [source]) => {
            crate::formats::twin::extract_streamed_csv_twin(source, &cwd, &extract_opts)
        }
        _ => None,
    };
    let profile = match streamed.unwrap_or_else(|| {
        let sources = load_twin_sources(db_uri.as_deref(), &from_specs, &cwd)?;
        Ok(extract_multi_table_profile(&sources, &extract_opts))
    }) {
        Ok(profile) => profile,
        Err(e) => {
            eprintln!("dana twin: {e}");
            return 1;
        }
    };
    match synthesize_twin(
        &profile,
        &out_path,
        &TwinSynthOpts {
            seed,
            row_override: rows,
            scale,
            format,
            single_file,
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
