//! Zero-boilerplate CLI query runner (`dana q`) over files, globs, Hive partitions, stdin,
//! SQLite (`file.db::table`), and Postgres with full privacy enforcement and `--graduate`.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::base::FileId;
use crate::core::syntax::{LTy, Policy, ScalarTy, TableTy, TagSet, Ty};
use crate::ffi::tty::is_stdin_tty;
use crate::formats::csv::format_csv_table;
use crate::formats::glob::{
    InstantLoadOpts, LoadedSource, SourceKind, expand_glob, has_glob_meta, load_instant_source,
    split_db_table_spec,
};
use crate::formats::infer::{InferFormat, default_schema_name_from_path};
use crate::formats::json::{
    JsonValue, format_json_array_table, format_jsonl_table, to_json_compact,
};
use crate::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_bytes_with_options,
};
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{TableRow, TableVal, Val, redact_tags};
use crate::repl::format_repl_value;
use crate::runtime::{EvalProgramResult, RunConfig};
use crate::syntax::{TokenKind, format_module, lex, parse_module};
use crate::vm::instant::{InstantSource, compile_instant, eval_instant, load_rows_for};

const QUERY_USAGE: &str = "usage: dana q [--from SOURCE] [--with NAME=SOURCE]... [--format table|csv|jsonl|json|parquet] [--out PATH] [--policy FILE] [--show-sensitive TAGS] [--hive|--no-hive] [--union-by-name] [--graduate OUT.dana] [SOURCE] [\"<pipeline>\"]";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryOutputFormat {
    Table,
    Csv,
    Jsonl,
    Json,
    Parquet,
}

impl QueryOutputFormat {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "table" => Ok(Self::Table),
            "csv" => Ok(Self::Csv),
            "jsonl" | "ndjson" => Ok(Self::Jsonl),
            "json" => Ok(Self::Json),
            "parquet" => Ok(Self::Parquet),
            other => Err(format!(
                "unsupported format `{other}` (expected table, csv, jsonl, json, or parquet)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct QueryRequest {
    pub source_spec: String,
    pub with_sources: Vec<(String, String)>,
    pub pipeline: String,
    pub format: QueryOutputFormat,
    pub out_file: Option<PathBuf>,
    pub graduate_path: Option<PathBuf>,
    pub allowed_show: TagSet,
    pub load_opts: InstantLoadOpts,
}

#[derive(Clone, Debug)]
pub struct QueryOutcome {
    pub stdout: String,
    pub bytes: Option<Vec<u8>>,
    pub graduated: Option<PathBuf>,
}

pub(crate) fn cmd_query(args: &[String]) -> i32 {
    let mut from_spec: Option<String> = None;
    let mut with_specs: Vec<String> = Vec::new();
    let mut positionals: Vec<String> = Vec::new();
    let mut format = QueryOutputFormat::Table;
    let mut out_file: Option<PathBuf> = None;
    let mut graduate_path: Option<PathBuf> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut allowed_show = TagSet::empty();
    let mut load_opts = InstantLoadOpts::default();
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--from=") {
            from_spec = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--with=") {
            with_specs.push(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--format=") {
            match QueryOutputFormat::parse(v) {
                Ok(f) => format = f,
                Err(e) => {
                    eprintln!("dana q: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--input-format=") {
            load_opts.format = match parse_infer_fmt(v) {
                Ok(f) => Some(f),
                Err(e) => {
                    eprintln!("dana q: {e}");
                    return 2;
                }
            };
        } else if let Some(v) = arg.strip_prefix("--sheet=") {
            load_opts.sheet = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--out=") {
            out_file = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--graduate=") {
            graduate_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--show-sensitive=") {
            match parse_comma_tags(v) {
                Ok(t) => allowed_show = allowed_show.union(&t),
                Err(e) => {
                    eprintln!("dana q: invalid `--show-sensitive`: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--from" | "-f" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--from` requires a source");
                        return 2;
                    };
                    from_spec = Some(v.clone());
                }
                "--with" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--with` requires NAME=SOURCE");
                        return 2;
                    };
                    with_specs.push(v.clone());
                }
                "--format" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--format` requires table|csv|jsonl|json|parquet");
                        return 2;
                    };
                    match QueryOutputFormat::parse(v) {
                        Ok(f) => format = f,
                        Err(e) => {
                            eprintln!("dana q: {e}");
                            return 2;
                        }
                    }
                }
                "--input-format" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--input-format` requires csv|tsv|jsonl");
                        return 2;
                    };
                    match parse_infer_fmt(v) {
                        Ok(f) => load_opts.format = Some(f),
                        Err(e) => {
                            eprintln!("dana q: {e}");
                            return 2;
                        }
                    }
                }
                "--sheet" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--sheet` requires a sheet name");
                        return 2;
                    };
                    load_opts.sheet = Some(v.clone());
                }
                "--out" | "-o" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--out` requires a file path");
                        return 2;
                    };
                    out_file = Some(PathBuf::from(v));
                }
                "--graduate" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--graduate` requires an output `.dana` path");
                        return 2;
                    };
                    graduate_path = Some(PathBuf::from(v));
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--show-sensitive" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana q: `--show-sensitive` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(v) {
                        Ok(t) => allowed_show = allowed_show.union(&t),
                        Err(e) => {
                            eprintln!("dana q: invalid `--show-sensitive`: {e}");
                            return 2;
                        }
                    }
                }
                "--hive" => load_opts.hive_partitioning = Some(true),
                "--no-hive" => load_opts.hive_partitioning = Some(false),
                "--union-by-name" => load_opts.union_by_name = true,
                "--help" | "-h" => {
                    println!("{QUERY_USAGE}");
                    return 0;
                }
                flag if flag.starts_with('-') && flag != "-" => {
                    eprintln!("dana q: unknown flag `{flag}`");
                    return 2;
                }
                pos => positionals.push(pos.to_string()),
            }
        }
        i += 1;
    }

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let Some((source_spec, pipeline)) =
        map_query_args(from_spec, &positionals, &cwd, is_stdin_tty())
    else {
        eprintln!("{QUERY_USAGE}");
        return 2;
    };

    let with_sources: Vec<(String, String)> =
        match with_specs.iter().map(|w| parse_with(w)).collect() {
            Ok(w) => w,
            Err(e) => {
                eprintln!("dana q: {e}");
                return 2;
            }
        };
    for (i, (name, _)) in with_sources.iter().enumerate() {
        if with_sources[..i].iter().any(|(prev, _)| prev == name) {
            eprintln!("dana q: `--with` name `{name}` is given twice");
            return 2;
        }
    }

    let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana q: {}", d.message());
            return 1;
        }
    };

    let req = QueryRequest {
        source_spec,
        with_sources,
        pipeline,
        format,
        out_file,
        graduate_path,
        allowed_show,
        load_opts,
    };

    match execute_query(&req, &cwd, policy.as_ref()) {
        Ok(outcome) => {
            if let Some(ref out_p) = req.out_file {
                let write_res = if let Some(ref b) = outcome.bytes {
                    fs::write(out_p, b)
                } else {
                    fs::write(out_p, &outcome.stdout)
                };
                if let Err(e) = write_res {
                    eprintln!("dana q: failed to write `{}`: {e}", out_p.display());
                    return 1;
                }
            } else if !outcome.stdout.is_empty() {
                print!("{}", outcome.stdout);
                if !outcome.stdout.ends_with('\n') {
                    println!();
                }
            }
            0
        }
        Err(e) => {
            eprintln!("dana q: {e}");
            1
        }
    }
}

#[must_use]
pub fn map_query_args(
    from_spec: Option<String>,
    positionals: &[String],
    cwd: &Path,
    stdin_is_tty: bool,
) -> Option<(String, String)> {
    match (from_spec, positionals) {
        (Some(src), []) => Some((src, String::new())),
        (Some(src), [pipe]) => Some((src, pipe.clone())),
        (None, [src]) if is_source_arg(src, cwd) => Some((src.clone(), String::new())),
        (None, [pipe]) if !stdin_is_tty => Some(("-".to_string(), pipe.clone())),
        (None, [src, pipe]) => Some((src.clone(), pipe.clone())),
        _ => None,
    }
}

pub(super) fn is_source_arg(arg: &str, cwd: &Path) -> bool {
    if split_db_table_spec(arg).is_some() {
        true
    } else if has_glob_meta(arg) {
        !arg.contains(['(', '|']) && expand_glob(arg, cwd).is_ok()
    } else {
        !arg.is_empty() && cwd.join(arg).exists()
    }
}

fn parse_with(raw: &str) -> Result<(String, String), String> {
    let (name, spec) = raw
        .split_once('=')
        .ok_or_else(|| format!("`--with` expects NAME=SOURCE, got `{raw}`"))?;
    let is_name = lex(FileId(0), name).is_ok_and(|out| {
        out.tokens
            .first()
            .is_some_and(|t| t.kind == TokenKind::Name(name.to_string()))
    });
    if name == "rows" || !is_name {
        return Err(format!(
            "`--with` name `{name}` must be a lowercase identifier that is not `rows` or a keyword"
        ));
    }
    Ok((name.to_string(), spec.to_string()))
}

fn parse_infer_fmt(raw: &str) -> Result<InferFormat, String> {
    match raw.to_ascii_lowercase().as_str() {
        "csv" => Ok(InferFormat::Csv),
        "tsv" => Ok(InferFormat::Tsv),
        "jsonl" | "ndjson" => Ok(InferFormat::Jsonl),
        other => Err(format!("unsupported `--input-format` `{other}`")),
    }
}

/// Execute a `dana q` pipeline against a loaded source through the full Dana compiler & VM.
///
/// # Errors
/// Returns an error string on policy violation, load, compile, privacy, or runtime failure.
pub fn execute_query(
    req: &QueryRequest,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Result<QueryOutcome, String> {
    if !req.allowed_show.is_empty() && policy.is_some_and(|p| p.forbid_repl_sensitive) {
        return Err(format!(
            "`dana.policy` forbids `--show-sensitive` (requested tags: [{}])",
            req.allowed_show.elems().join(", ")
        ));
    }

    if req.graduate_path.is_some() && !req.with_sources.is_empty() {
        return Err(
            "`--graduate` cannot write a script for a query that uses `--with`".to_string(),
        );
    }

    let loaded = if req.graduate_path.is_none() && req.with_sources.is_empty() {
        load_rows_for(
            &req.pipeline,
            &req.source_spec,
            &req.load_opts,
            base_dir,
            policy,
            None,
        )?
    } else {
        load_instant_source(&req.source_spec, base_dir, &req.load_opts)?
    };
    let with_loaded = req
        .with_sources
        .iter()
        .map(|(_, spec)| load_instant_source(spec, base_dir, &InstantLoadOpts::default()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut sources = vec![InstantSource::rows(&loaded)];
    for ((name, _), with) in req.with_sources.iter().zip(&with_loaded) {
        sources.push(InstantSource::named(name, with));
    }
    let (val, ret_lty, struct_layouts) =
        eval_pipeline_on_sources(&sources, &req.pipeline, base_dir, policy)?;

    let graduated = if let Some(ref grad_p) = req.graduate_path {
        let script = generate_graduated_query_script(&loaded, &req.pipeline, grad_p);
        fs::write(grad_p, &script)
            .map_err(|e| format!("failed to write `{}`: {e}", grad_p.display()))?;
        Some(grad_p.clone())
    } else {
        None
    };

    let (stdout, bytes) = format_query_output(
        &val,
        &ret_lty,
        req.format,
        &req.allowed_show,
        &struct_layouts,
    )?;

    Ok(QueryOutcome {
        stdout,
        bytes,
        graduated,
    })
}

fn eval_pipeline_on_sources(
    sources: &[InstantSource<'_>],
    pipeline: &str,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Result<
    (
        Val,
        LTy,
        std::collections::HashMap<String, crate::runtime::StructLayout>,
    ),
    String,
> {
    let lowered = compile_instant(sources, pipeline, 0..pipeline.len(), base_dir, policy, None)?;
    let run_cfg = RunConfig {
        work_dir: Some(base_dir.to_path_buf()),
        ..RunConfig::default()
    };
    match eval_instant(&lowered, sources, &run_cfg) {
        EvalProgramResult::Ok { val, ret_lty, .. } => {
            Ok((*val, *ret_lty, lowered.exec.struct_layouts))
        }
        EvalProgramResult::Stopped { bug, .. } => {
            Err(format!("runtime stop ({:?}): {}", bug.kind, bug.message))
        }
        EvalProgramResult::Failed { message, .. } => Err(format!("runtime error: {message}")),
    }
}

fn format_query_output(
    val: &Val,
    lty: &LTy,
    fmt: QueryOutputFormat,
    allowed_show: &TagSet,
    struct_layouts: &std::collections::HashMap<String, crate::runtime::StructLayout>,
) -> Result<(String, Option<Vec<u8>>), String> {
    if fmt == QueryOutputFormat::Table {
        return Ok((
            format_repl_value(val, lty, allowed_show, struct_layouts),
            None,
        ));
    }

    let Some(raw_tv) = val.to_table_val() else {
        let rendered = format_repl_value(val, lty, allowed_show, struct_layouts);
        return match fmt {
            QueryOutputFormat::Json | QueryOutputFormat::Jsonl => {
                Ok((to_json_compact(&JsonValue::Str(rendered)), None))
            }
            QueryOutputFormat::Csv => Ok((format!("value\n{}\n", csv_escape(&rendered)), None)),
            QueryOutputFormat::Parquet => {
                Err("cannot write non-table result as Parquet".to_string())
            }
            QueryOutputFormat::Table => Ok((rendered, None)),
        };
    };

    let tt = match &lty.ty {
        Ty::Table(tt) => tt.clone(),
        _ => TableTy {
            cols: raw_tv.cols.clone(),
            ..TableTy::default()
        },
    };
    let safe_tv = redact_table_for_output(&raw_tv, &tt, &lty.tags, allowed_show);

    match fmt {
        QueryOutputFormat::Csv => Ok((format_csv_table(&safe_tv, b','), None)),
        QueryOutputFormat::Jsonl => Ok((format_jsonl_table(&safe_tv), None)),
        QueryOutputFormat::Json => Ok((format_json_array_table(&safe_tv), None)),
        QueryOutputFormat::Parquet => {
            let bytes = write_parquet_bytes_with_options(
                &safe_tv,
                ParquetWriteOptions {
                    compression: ParquetCompression::Uncompressed,
                    ..ParquetWriteOptions::default()
                },
            )?;
            Ok((String::new(), Some(bytes)))
        }
        QueryOutputFormat::Table => unreachable!(),
    }
}

pub(crate) fn redact_table_for_output(
    tv: &TableVal,
    tt: &TableTy,
    outer_tags: &TagSet,
    allowed_show: &TagSet,
) -> TableVal {
    let mut cols = tv.cols.clone();
    let mut redactions: Vec<Option<String>> = Vec::with_capacity(cols.len());
    for (i, c) in cols.iter_mut().enumerate() {
        let st_tags = tt
            .cols
            .get(i)
            .map_or_else(TagSet::empty, |sc| sc.tags.clone());
        let eff = c
            .tags
            .union(&st_tags)
            .union(&tt.row_tags)
            .union(&tt.order_tags)
            .union(outer_tags);
        let unallowed = eff.diff(allowed_show);
        if unallowed.is_empty() {
            redactions.push(None);
        } else {
            c.ty = ScalarTy::Text;
            c.tags = TagSet::empty();
            redactions.push(Some(redact_tags(&unallowed)));
        }
    }
    let rows: Vec<TableRow> = tv
        .rows
        .iter()
        .map(|row| TableRow {
            cells: row
                .cells
                .iter()
                .enumerate()
                .map(|(ci, cell)| match &redactions[ci] {
                    Some(marker) => Val::Text(marker.clone()),
                    None => cell.clone(),
                })
                .collect(),
            group_meta: None,
        })
        .collect();
    TableVal { cols, rows }
}

fn csv_escape(s: &str) -> String {
    if s.contains([',', '"', '\n', '\r']) {
        format!("\"{}\"", s.replace('"', "\"\""))
    } else {
        s.to_string()
    }
}

/// Generate a standalone, canonically formatted Dana script for `dana q --graduate`.
#[must_use]
pub fn generate_graduated_query_script(
    source: &LoadedSource,
    pipeline: &str,
    out_path: &Path,
) -> String {
    let mod_name = default_schema_name_from_path(out_path);
    let schema_name = &source.schema_name;
    let trimmed = pipeline.trim();
    let pipe_expr = if trimmed.is_empty() {
        "rows".to_string()
    } else if trimmed.starts_with("|>") {
        format!("rows {trimmed}")
    } else if trimmed.starts_with("rows") || trimmed.starts_with("(rows") {
        trimmed.to_string()
    } else {
        format!("rows |> {trimmed}")
    };

    let mut out = String::new();
    let _ = writeln!(out, "module {mod_name}\nuse Stats\n");
    out.push_str(&source.inferred.render_dana());
    out.push('\n');

    let (ret_ty, load_stmt, ret_ok) = match &source.kind {
        SourceKind::SingleFile(p) => {
            let lower = p.to_string_lossy().to_ascii_lowercase();
            let p_str = p.display().to_string();
            if lower.ends_with(".parquet") {
                (
                    "Result(Int, Text)",
                    format!("  rows = try files.read_parquet({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            } else if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") {
                (
                    "Result(Int, Text)",
                    format!(
                        "  (rows, _bad) = try files.read_jsonl({p_str:?}, as: {schema_name})\n"
                    ),
                    "  Ok(0)\n",
                )
            } else if lower.ends_with(".xlsx") {
                (
                    "Result(Int, Text)",
                    format!("  (rows, _bad) = try files.read_xlsx({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            } else {
                (
                    "Result(Int, Text)",
                    format!("  (rows, _bad) = try files.read_csv({p_str:?}, as: {schema_name})\n"),
                    "  Ok(0)\n",
                )
            }
        }
        SourceKind::SqliteTable { db_path, table } => (
            "Unit",
            format!(
                "  db = files.open_sqlite({:?})\n  rows = db.table({schema_name}, from: {table:?})\n",
                db_path.display().to_string()
            ),
            "",
        ),
        _ => (
            "Result(Int, Text)",
            format!(
                "  (rows, _bad) = try files.read_csv({:?}, as: {schema_name})\n",
                source.spec
            ),
            "  Ok(0)\n",
        ),
    };

    let _ = writeln!(
        out,
        "fn main(files: ReadFiles, console: Console) : {ret_ty}"
    );
    out.push_str(&load_stmt);
    let _ = writeln!(out, "  result = {pipe_expr}");
    out.push_str("  console.print(\"rows: #{result.count()}\")\n");
    out.push_str(ret_ok);
    out.push_str("end\n\n");
    out.push_str("test \"graduated query smoke\"\n");
    out.push_str("  assert 1 + 1 == 2\n");
    out.push_str("end\n");

    match parse_module(FileId(0), &out) {
        Ok(m) => format_module(&m),
        Err(_) => out,
    }
}
