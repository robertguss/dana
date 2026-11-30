//! Zero-boilerplate CLI query runner (`dana q`) over files, globs, Hive partitions, stdin,
//! SQLite (`file.db::table`), and Postgres with full privacy enforcement and `--graduate`.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::base::FileId;
use crate::core::syntax::{LTy, Policy, ScalarTy, TableTy, TagSet, Ty};
use crate::formats::glob::{InstantLoadOpts, LoadedSource, SourceKind, load_instant_source};
use crate::formats::infer::{InferFormat, default_schema_name_from_path};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::parquet::{
    ParquetCompression, ParquetWriteOptions, write_parquet_bytes_with_options,
};
use crate::lower::lower_program;
use crate::oracle::cli::parse_comma_tags;
use crate::oracle::value::{
    TableRow, TableVal, Val, redact_tags, render_decimal, render_public_val,
};
use crate::repl::{format_repl_value, render_table_ty_as_schema};
use crate::runtime::{EvalProgramResult, RunConfig};
use crate::syntax::{format_module, parse_module};
use crate::vm::{VmConfig, eval_exec_entry_vm};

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
                    println!(
                        "usage: dana q [--from SOURCE] [--format table|csv|jsonl|json|parquet] [--out PATH] [--policy FILE] [--show-sensitive TAGS] [--hive|--no-hive] [--union-by-name] [--graduate OUT.dana] [SOURCE] \"<pipeline>\""
                    );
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

    let (source_spec, pipeline) = match (from_spec, positionals.as_slice()) {
        (Some(src), []) => (src, String::new()),
        (Some(src), [pipe]) => (src, pipe.clone()),
        (None, [pipe]) => ("-".to_string(), pipe.clone()),
        (None, [src, pipe]) => (src.clone(), pipe.clone()),
        _ => {
            eprintln!(
                "dana q: expected `[SOURCE] \"<pipeline>\"` or `--from SOURCE \"<pipeline>\"`"
            );
            return 2;
        }
    };

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let policy = match super::load_policy_for_dir(&cwd, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana q: {}", d.message());
            return 1;
        }
    };

    let req = QueryRequest {
        source_spec,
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

    let loaded = load_instant_source(&req.source_spec, base_dir, &req.load_opts)?;
    let (val, ret_lty, struct_layouts) =
        eval_pipeline_on_source(&loaded, &req.pipeline, base_dir, policy)?;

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

fn eval_pipeline_on_source(
    loaded: &LoadedSource,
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
    let tt = TableTy {
        cols: loaded.table.cols.clone(),
        ..TableTy::default()
    };
    let schema_src = render_table_ty_as_schema(&loaded.schema_name, &tt);
    let trimmed = pipeline.trim();
    let body_expr = if trimmed.is_empty() {
        "rows".to_string()
    } else if trimmed.starts_with("|>") {
        format!("rows {trimmed}")
    } else if trimmed.starts_with("rows") || trimmed.starts_with("(rows") {
        trimmed.to_string()
    } else {
        format!("rows |> {trimmed}")
    };

    let mut module_src = String::new();
    module_src.push_str("module DanaQuery\nuse Stats\n\n");
    let mut custom_tags = Vec::new();
    for c in &tt.cols {
        for t in c.tags.elems() {
            if !crate::core::syntax::BUILT_IN_TAGS.contains(&t.as_str()) && !custom_tags.contains(t)
            {
                custom_tags.push(t.clone());
            }
        }
    }
    for t in &custom_tags {
        let _ = writeln!(module_src, "tag {t}");
    }
    module_src.push_str(&schema_src);
    module_src.push('\n');
    let _ = writeln!(
        module_src,
        "fn __query_entry(rows: Table({}))\n  {body_expr}\nend",
        loaded.schema_name
    );

    let mut sm = crate::base::SourceMap::new();
    let fid = sm.add_file("<dana-q>".to_string(), module_src.clone());
    let parsed =
        parse_module(fid, &module_src).map_err(|d| crate::base::render_diagnostic(&d, &sm))?;
    let resolved =
        crate::check::resolve_module_in_dir(fid, parsed, Some(base_dir), policy.cloned(), &mut sm)
            .map_err(|diags| {
                diags
                    .iter()
                    .map(|d| crate::base::render_diagnostic(d, &sm))
                    .collect::<Vec<_>>()
                    .join("\n")
            })?;
    let checked =
        crate::check::check_resolved_with_lock(&resolved, &sm, None).map_err(|diags| {
            diags
                .iter()
                .map(|d| crate::base::render_diagnostic(d, &sm))
                .collect::<Vec<_>>()
                .join("\n")
        })?;
    let lowered = lower_program(checked).map_err(|d| crate::base::render_diagnostic(&d, &sm))?;
    let prebound = vec![("rows".to_string(), Val::Table(loaded.table.clone()))];
    let run_cfg = RunConfig {
        work_dir: Some(base_dir.to_path_buf()),
        ..RunConfig::default()
    };
    match eval_exec_entry_vm(
        &lowered.exec,
        "__query_entry",
        &prebound,
        &run_cfg,
        &VmConfig::default(),
    ) {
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
        QueryOutputFormat::Csv => {
            let mut out = String::new();
            let header: Vec<String> = safe_tv.cols.iter().map(|c| csv_escape(&c.name)).collect();
            out.push_str(&header.join(","));
            out.push('\n');
            for row in &safe_tv.rows {
                let cells: Vec<String> = row
                    .cells
                    .iter()
                    .map(|v| csv_escape(&cell_to_plain_str(v)))
                    .collect();
                out.push_str(&cells.join(","));
                out.push('\n');
            }
            Ok((out, None))
        }
        QueryOutputFormat::Jsonl => {
            let mut out = String::new();
            for row in &safe_tv.rows {
                let obj = row_to_json(&safe_tv, row);
                out.push_str(&to_json_compact(&obj));
                out.push('\n');
            }
            Ok((out, None))
        }
        QueryOutputFormat::Json => {
            let arr: Vec<JsonValue> = safe_tv
                .rows
                .iter()
                .map(|r| row_to_json(&safe_tv, r))
                .collect();
            Ok((to_json_compact(&JsonValue::Array(arr)), None))
        }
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

fn cell_to_plain_str(v: &Val) -> String {
    match v {
        Val::OptNone => String::new(),
        Val::OptSome(inner) => cell_to_plain_str(inner),
        Val::Decimal(d) => render_decimal(d),
        Val::Text(s) => s.clone(),
        other => render_public_val(other),
    }
}

fn csv_escape(s: &str) -> String {
    if s.contains([',', '"', '\n', '\r']) {
        format!("\"{}\"", s.replace('"', "\"\""))
    } else {
        s.to_string()
    }
}

fn row_to_json(tv: &TableVal, row: &TableRow) -> JsonValue {
    let pairs = tv
        .cols
        .iter()
        .enumerate()
        .map(|(ci, c)| {
            let jv = row.cells.get(ci).map_or(JsonValue::Null, val_to_json);
            (c.name.clone(), jv)
        })
        .collect();
    JsonValue::Object(pairs)
}

fn val_to_json(v: &Val) -> JsonValue {
    match v {
        Val::OptNone | Val::Unit => JsonValue::Null,
        Val::OptSome(inner) => val_to_json(inner),
        Val::Bool(b) => JsonValue::Bool(*b),
        Val::Int(n) => JsonValue::Number(n.to_string()),
        Val::Decimal(d) => JsonValue::Number(render_decimal(d)),
        Val::Float(f) => {
            let x = f.to_f64();
            if x.is_finite() {
                JsonValue::Number(x.to_string())
            } else {
                JsonValue::Null
            }
        }
        Val::Text(s) => JsonValue::Str(s.clone()),
        other => JsonValue::Str(render_public_val(other)),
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
