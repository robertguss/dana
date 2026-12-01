use std::fmt::Write as _;
use std::path::Path;

use crate::base::{SourceMap, render_diagnostic};
use crate::core::syntax::{Policy, Ty};
use crate::db::redact_uri_credentials;
use crate::formats::compress::strip_compression_ext;
use crate::formats::fake::generate_example_table;
use crate::formats::glob::{LoadedSource, SourceKind, split_db_table_spec};
use crate::formats::infer::{InferredSchema, dana_string_literal, default_schema_name_from_path};
use crate::lower::LoweredProgram;
use crate::oracle::value::{TableVal, Val};
use crate::repl::format_public_cell;
use crate::runtime::{EvalProgramResult, RunConfig};
use crate::syntax::{format_module, parse_module};
use crate::vm::instant::{instant_expr_prefix, lower_module};
use crate::vm::{VmConfig, VmTable, eval_exec_entry_vm, run_program_tests_vm};

const QUERY_FN: &str = "query";
const EXAMPLE_ROWS: usize = 5;
const MAX_CHOICES: usize = 16;

#[derive(Clone, Debug)]
pub enum Reader {
    Csv,
    Jsonl,
    Parquet,
    Xlsx(Option<String>),
    Sqlite(String),
}

#[derive(Clone, Debug)]
pub struct GraduateSource {
    pub name: String,
    pub path: String,
    pub reader: Reader,
    pub schema: InferredSchema,
    pub choices: Vec<Vec<String>>,
}

impl GraduateSource {
    pub fn from_loaded(
        name: &str,
        loaded: &LoadedSource,
        sheet: Option<&str>,
    ) -> Result<Self, String> {
        let (path, reader) = match &loaded.kind {
            SourceKind::SingleFile(_) => {
                let lower = strip_compression_ext(&loaded.spec).to_ascii_lowercase();
                let reader = if lower.ends_with(".parquet") {
                    Reader::Parquet
                } else if lower.ends_with(".xlsx") {
                    Reader::Xlsx(sheet.map(str::to_string))
                } else if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") {
                    Reader::Jsonl
                } else {
                    Reader::Csv
                };
                (loaded.spec.clone(), reader)
            }
            SourceKind::SqliteTable { table, .. } => {
                let db = split_db_table_spec(&loaded.spec).map_or(loaded.spec.as_str(), |s| s.0);
                let path = db.strip_prefix("sqlite://").unwrap_or(db);
                (path.to_string(), Reader::Sqlite(table.clone()))
            }
            SourceKind::PostgresTable { uri, .. } => {
                let shown = redact_uri_credentials(uri);
                return Err(format!(
                    "cannot graduate a Postgres source: the script would hold the connection URI `{}`. Declare a schema, read it with `db.table(Schema)` on a `ReadDB(Name)` parameter of `main`, and pass `--db Name=URI` to `dana run`",
                    shown.split('?').next().unwrap_or_default()
                ));
            }
            SourceKind::Stdin => {
                return Err(
                    "cannot graduate a query on stdin: a script needs a path to read. Save the input to a file and query that file".to_string(),
                );
            }
            SourceKind::Glob { pattern, .. } => {
                return Err(format!(
                    "cannot graduate the glob `{pattern}`: a script reads one file per `files.read_*` call. Query one file to graduate it"
                ));
            }
        };
        let mut schema = loaded.inferred.clone();
        schema.name.clone_from(&loaded.schema_name);
        Ok(Self {
            name: name.to_string(),
            path,
            reader,
            schema,
            choices: text_choices(&loaded.table),
        })
    }
}

fn text_choices(table: &VmTable) -> Vec<Vec<String>> {
    let Some(batch) = table.batches.first() else {
        return Vec::new();
    };
    let mut choices = vec![Vec::new(); table.cols.len()];
    for (ci, seen) in choices.iter_mut().enumerate() {
        if !table.cols[ci].tags.is_empty() {
            continue;
        }
        for row in batch.active_indices() {
            let cell = batch.cols[ci].get_val(usize::from(row));
            let text = match &cell {
                Val::OptNone => continue,
                Val::OptSome(inner) => inner.as_ref(),
                other => other,
            };
            let Val::Text(text) = text else {
                break;
            };
            if !seen.contains(text) {
                seen.push(text.clone());
            }
            if seen.len() > MAX_CHOICES {
                seen.clear();
                break;
            }
        }
    }
    choices
}

#[derive(Debug)]
pub struct GraduateRequest<'a> {
    pub out_path: &'a Path,
    pub sources: Vec<GraduateSource>,
    pub uses: String,
    pub decls: String,
    pub body: String,
    pub base_dir: &'a Path,
    pub policy: Option<&'a Policy>,
}

pub fn graduate_pipeline(
    out_path: &Path,
    sources: Vec<GraduateSource>,
    pipeline: &str,
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Result<String, String> {
    let trimmed = pipeline.trim();
    let (prefix, at) = instant_expr_prefix(trimmed);
    let body = format!("{prefix}{}", &trimmed[at..]);
    let uses = if body.contains("Stats.") {
        "use Stats\n"
    } else {
        ""
    };
    graduate(&GraduateRequest {
        out_path,
        sources,
        uses: uses.to_string(),
        decls: String::new(),
        body,
        base_dir,
        policy,
    })
}

pub fn graduate(req: &GraduateRequest<'_>) -> Result<String, String> {
    for src in &req.sources {
        let renamed: Vec<String> = src
            .schema
            .cols
            .iter()
            .filter_map(|c| {
                Some(format!(
                    "`{}` (read as `{}`)",
                    c.renamed_from.as_ref()?,
                    c.name
                ))
            })
            .collect();
        if !renamed.is_empty() {
            return Err(format!(
                "cannot graduate `{}`: a typed read matches columns by their exact header, and inference renamed {}. Rename the headers in the file to the names it reads them as, then graduate again",
                src.path,
                renamed.join(", ")
            ));
        }
    }

    let mut schemas: Vec<InferredSchema> = Vec::with_capacity(req.sources.len());
    for src in &req.sources {
        let mut schema = src.schema.clone();
        let mut n = 1;
        while schemas.iter().any(|s| s.name == schema.name) {
            n += 1;
            schema.name = format!("{}{n}", src.schema.name);
        }
        schemas.push(schema);
    }

    let mut head = format!(
        "module {}\n{}\n",
        default_schema_name_from_path(req.out_path),
        req.uses
    );
    for schema in &schemas {
        head.push_str(&schema.render_dana());
        head.push('\n');
    }
    head.push_str(&req.decls);
    let params: Vec<String> = req
        .sources
        .iter()
        .zip(&schemas)
        .map(|(src, schema)| format!("{}: Table({})", src.name, schema.name))
        .collect();
    let _ = writeln!(head, "fn {QUERY_FN}({})", params.join(", "));
    let body: String = req.body.lines().map(|l| format!("  {l}\n")).collect();

    let script_name = req.out_path.display().to_string();
    let draft = compile(req, &script_name, &format!("{head}{body}end\n"))?;
    let mut inputs = Vec::with_capacity(schemas.len());
    for (src, schema) in req.sources.iter().zip(&schemas) {
        let compiled = draft
            .exec
            .find_schema(&schema.name)
            .ok_or_else(|| format!("internal error: schema `{}` did not compile", schema.name))?;
        let mut choices = src.choices.clone();
        for values in &mut choices {
            values.sort_by_key(|v| !req.body.contains(&dana_string_literal(v)));
        }
        inputs.push((
            src.name.clone(),
            generate_example_table(compiled, EXAMPLE_ROWS, &choices),
        ));
    }
    let prebound: Vec<(String, Val)> = inputs
        .iter()
        .map(|(name, tv)| (name.clone(), Val::Table(tv.clone())))
        .collect();
    let (out, ret) = match eval_exec_entry_vm(
        &draft.exec,
        QUERY_FN,
        &prebound,
        &RunConfig::default(),
        &VmConfig::default(),
    ) {
        EvalProgramResult::Ok { val, ret_lty, .. } => (*val, *ret_lty),
        EvalProgramResult::Stopped { bug, .. } => {
            return Err(format!(
                "cannot graduate: the pipeline stopped on the synthetic example rows ({:?}): {}",
                bug.kind, bug.message
            ));
        }
        EvalProgramResult::Failed { message, .. } => {
            return Err(format!(
                "cannot graduate: the pipeline failed on the synthetic example rows: {message}"
            ));
        }
    };

    let args: Vec<String> = inputs.iter().map(|(n, _)| format!("{n}_input")).collect();
    let mut script = format!("{head}  examples\n");
    for ((_, tv), arg) in inputs.iter().zip(&args) {
        let _ = writeln!(script, "    {arg} = {}", table_literal(tv)?);
    }
    let expected = match out.to_table_val() {
        Some(tv) => table_literal(&tv)?,
        None => literal(&out)?,
    };
    let _ = writeln!(script, "    {QUERY_FN}({}) == {expected}", args.join(", "));
    let _ = writeln!(script, "  end\n\n{body}end\n");

    let caps = if req.sources.is_empty() {
        "console: Console"
    } else {
        "files: ReadFiles, console: Console"
    };
    let _ = writeln!(script, "fn main({caps}) : Int");
    for (src, schema) in req.sources.iter().zip(&schemas) {
        script.push_str(&read_stmt(src, &schema.name));
    }
    let names: Vec<&str> = req.sources.iter().map(|s| s.name.as_str()).collect();
    let call = format!("{QUERY_FN}({})", names.join(", "));
    if let Ty::Table(tt) = &ret.ty {
        let redacted: String = tt
            .cols
            .iter()
            .filter(|c| !c.tags.is_empty())
            .map(|c| format!(" |> redact(.{})", c.name))
            .collect();
        let _ = writeln!(script, "  console.print_table({call}{redacted})");
    } else {
        let _ = writeln!(script, "  console.print(\"#{{{call}}}\")");
    }
    script.push_str("  0\nend\n");

    let mut sm = SourceMap::new();
    let fid = sm.add_file(script_name.as_str(), script.as_str());
    let parsed = parse_module(fid, &script).map_err(|d| render_diagnostic(&d, &sm))?;
    let script = format_module(&parsed);
    let checked = compile(req, &script_name, &script)?;
    let outcomes = run_program_tests_vm(
        &checked.exec,
        None,
        &RunConfig::default(),
        &VmConfig::default(),
    );
    if let Some(failed) = outcomes.iter().find(|o| !o.passed) {
        return Err(format!(
            "cannot graduate: the example the script would carry does not hold: {}",
            failed.message.as_deref().unwrap_or(&failed.name)
        ));
    }
    Ok(script)
}

fn compile(req: &GraduateRequest<'_>, name: &str, src: &str) -> Result<LoweredProgram, String> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file(name, src);
    lower_module(fid, src, req.base_dir, req.policy, None, &mut sm).map_err(|diags| {
        let rendered: Vec<String> = diags.iter().map(|d| render_diagnostic(d, &sm)).collect();
        format!(
            "cannot graduate: the script would not pass `dana check`:\n{}",
            rendered.join("\n")
        )
    })
}

fn read_stmt(src: &GraduateSource, schema: &str) -> String {
    let (name, path) = (&src.name, dana_string_literal(&src.path));
    let (binding, call) = match &src.reader {
        Reader::Sqlite(table) => {
            return format!(
                "  {name}_db = files.open_sqlite({path})\n  {name} = {name}_db.table({schema}, from: {})\n",
                dana_string_literal(table)
            );
        }
        Reader::Parquet => (name.clone(), format!("read_parquet({path}, as: {schema})")),
        Reader::Csv => (
            format!("({name}, _)"),
            format!("read_csv({path}, as: {schema})"),
        ),
        Reader::Jsonl => (
            format!("({name}, _)"),
            format!("read_jsonl({path}, as: {schema})"),
        ),
        Reader::Xlsx(sheet) => {
            let sheet = sheet
                .as_ref()
                .map(|s| format!("sheet: {}, ", dana_string_literal(s)))
                .unwrap_or_default();
            (
                format!("({name}, _)"),
                format!("read_xlsx({path}, {sheet}as: {schema})"),
            )
        }
    };
    format!(
        "  {binding} = case files.{call}\n    Ok(parsed): parsed\n    Error(failure):\n      console.error(failure)\n      return 1\n  end\n\n"
    )
}

fn table_literal(tv: &TableVal) -> Result<String, String> {
    let mut out = String::from("table\n      |");
    for col in &tv.cols {
        let _ = write!(out, " {} |", col.name);
    }
    for row in &tv.rows {
        out.push_str("\n      |");
        for cell in &row.cells {
            let _ = write!(out, " {} |", literal(cell)?);
        }
    }
    out.push_str("\n    end");
    Ok(out)
}

fn literal(val: &Val) -> Result<String, String> {
    match val {
        Val::Text(s) => Ok(dana_string_literal(s)),
        Val::Float(f) if f.to_f64().is_finite() => Ok(format!("{:e}", f.to_f64())),
        Val::OptSome(inner) => literal(inner),
        Val::Bool(_)
        | Val::Int(_)
        | Val::Decimal(_)
        | Val::Date(_)
        | Val::Timestamp(_)
        | Val::OptNone => Ok(format_public_cell(val)),
        _ => Err(
            "cannot graduate: the result is not a table or a plain scalar, so the example cannot state it".to_string(),
        ),
    }
}
