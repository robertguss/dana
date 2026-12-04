//! Incremental variable caching, Tab completion, and `:graduate` script synthesis for `dana repl`.

use std::collections::HashSet;
use std::path::Path;

use crate::cli::graduate::{GraduateRequest, GraduateSource, Reader, graduate};
use crate::core::syntax::{BUILT_IN_TAGS, LTy, Policy, TableTy, Ty};
use crate::formats::infer::InferredSchema;
use crate::oracle::value::Val;
use crate::repl::{TopDeclEntry, render_table_ty_as_schema};

#[derive(Clone, Debug)]
pub(crate) struct CachedVar {
    pub name: String,
    pub param_name: String,
    pub val: Val,
    pub type_src: String,
    pub helper_schemas: Vec<String>,
    pub custom_tags: Vec<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct BindingRecord {
    pub raw_source: String,
    pub exec_source: String,
    pub bound_names: Vec<String>,
    pub cacheable: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct GraduatedUntypedSource {
    pub raw_call_fragment: String,
    pub method: String,
    pub path: String,
    pub sheet: Option<String>,
    pub schema_name: String,
    pub inferred: InferredSchema,
}

pub(crate) fn build_cached_var(name: &str, id: usize, val: &Val, lty: &LTy) -> Option<CachedVar> {
    let mut helper_schemas = Vec::new();
    let mut custom_tags = Vec::new();
    let mut schema_idx = 0usize;
    let type_src = lty_to_param_src(
        lty,
        id,
        &mut schema_idx,
        &mut helper_schemas,
        &mut custom_tags,
    )?;
    Some(CachedVar {
        name: name.to_string(),
        param_name: format!("__repl_cv_{id}"),
        val: val.clone(),
        type_src,
        helper_schemas,
        custom_tags,
    })
}

fn collect_custom_tags(tags: &[String], out: &mut Vec<String>) {
    for t in tags {
        if !BUILT_IN_TAGS.contains(&t.as_str()) && !out.contains(t) {
            out.push(t.clone());
        }
    }
}

fn lty_to_param_src(
    lty: &LTy,
    var_id: usize,
    schema_idx: &mut usize,
    helper_schemas: &mut Vec<String>,
    custom_tags: &mut Vec<String>,
) -> Option<String> {
    let base = ty_to_param_src(&lty.ty, var_id, schema_idx, helper_schemas, custom_tags)?;
    if lty.tags.is_empty() {
        Some(base)
    } else {
        let elems = lty.tags.elems();
        collect_custom_tags(elems, custom_tags);
        Some(format!("{base} [{}]", elems.join(", ")))
    }
}

fn ty_to_param_src(
    ty: &Ty,
    var_id: usize,
    schema_idx: &mut usize,
    helper_schemas: &mut Vec<String>,
    custom_tags: &mut Vec<String>,
) -> Option<String> {
    match ty {
        Ty::Unit => Some("Unit".to_string()),
        Ty::Bool => Some("Bool".to_string()),
        Ty::Int => Some("Int".to_string()),
        Ty::Decimal => Some("Decimal".to_string()),
        Ty::Float => Some("Float".to_string()),
        Ty::Text => Some("Text".to_string()),
        Ty::Bytes => Some("Bytes".to_string()),
        Ty::Date => Some("Date".to_string()),
        Ty::Timestamp => Some("Timestamp".to_string()),
        Ty::Duration => Some("Duration".to_string()),
        Ty::Data(name) => Some(name.clone()),
        Ty::Option(inner) => {
            let s = ty_to_param_src(inner, var_id, schema_idx, helper_schemas, custom_tags)?;
            Some(format!("{s}?"))
        }
        Ty::Result { ok_ty, err_ty } => {
            let ok = ty_to_param_src(ok_ty, var_id, schema_idx, helper_schemas, custom_tags)?;
            let err = ty_to_param_src(err_ty, var_id, schema_idx, helper_schemas, custom_tags)?;
            Some(format!("Result({ok}, {err})"))
        }
        Ty::Tuple(elems) => {
            let mut parts = Vec::with_capacity(elems.len());
            for el in elems {
                parts.push(lty_to_param_src(
                    el,
                    var_id,
                    schema_idx,
                    helper_schemas,
                    custom_tags,
                )?);
            }
            Some(format!("({})", parts.join(", ")))
        }
        Ty::List(el) => {
            let inner = lty_to_param_src(el, var_id, schema_idx, helper_schemas, custom_tags)?;
            Some(format!("List({inner})"))
        }
        Ty::Map { key, val } => {
            let k = lty_to_param_src(key, var_id, schema_idx, helper_schemas, custom_tags)?;
            let v = lty_to_param_src(val, var_id, schema_idx, helper_schemas, custom_tags)?;
            Some(format!("Map({k}, {v})"))
        }
        Ty::Table(tt) => table_ty_to_param_src(tt, var_id, schema_idx, helper_schemas, custom_tags),
        _ => None,
    }
}

fn table_ty_to_param_src(
    tt: &TableTy,
    var_id: usize,
    schema_idx: &mut usize,
    helper_schemas: &mut Vec<String>,
    custom_tags: &mut Vec<String>,
) -> Option<String> {
    if !tt.order_tags.is_empty()
        || tt.grouped_by.is_some()
        || tt.summarized
        || tt.distinct_by.is_some()
        || tt.cols.iter().any(|c| c.bucketed)
    {
        return None;
    }
    collect_custom_tags(tt.row_tags.elems(), custom_tags);
    for c in &tt.cols {
        collect_custom_tags(c.tags.elems(), custom_tags);
    }
    let idx = *schema_idx;
    *schema_idx += 1;
    let schema_name = format!("ReplCachedTbl_{var_id}_{idx}");
    let schema_src = render_table_ty_as_schema(&schema_name, tt);
    helper_schemas.push(schema_src);
    Some(format!("Table({schema_name})"))
}

const META_COMMANDS: &[&str] = &[
    ":help",
    ":type",
    ":profile",
    ":explain",
    ":infer-schema",
    ":vars",
    ":reset",
    ":save",
    ":load",
    ":undo",
    ":time",
    ":rows",
    ":graduate",
    ":quit",
    ":q",
];

const PIPELINE_VERBS: &[&str] = &[
    "where",
    "select",
    "drop",
    "derive",
    "sort_by",
    "sort_desc",
    "limit",
    "distinct",
    "group_by",
    "summarize",
    "join_one",
    "join_many_to_one",
    "asof_join",
    "left_join_one",
    "semi_join",
    "anti_join",
    "window",
    "dedupe_by",
    "fill_gaps",
    "pivot_wider",
    "unnest_split",
    "unnest_json_array",
    "pivot_longer",
    "crosstab",
    "shuffle",
    "suppress_small_groups",
    "suppress_small_cells",
    "pseudonymize",
    "redact",
    "bucket",
    "profile",
];

pub(crate) fn complete_repl_input(
    line: &str,
    cursor: usize,
    var_types: &[(String, LTy)],
    top_decls: &[TopDeclEntry],
    db_names: &[String],
) -> Vec<String> {
    let byte_pos = line
        .char_indices()
        .nth(cursor)
        .map_or(line.len(), |(i, _)| i);
    let prefix_slice = &line[..byte_pos];
    let token_start = prefix_slice
        .rfind(|c: char| c.is_whitespace() || matches!(c, '(' | '[' | ',' | '|' | '>'))
        .map_or(0, |i| i + 1);
    let token = &prefix_slice[token_start..];
    let before = prefix_slice[..token_start].trim_end();

    let mut out: Vec<String> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    if token.starts_with(':') && before.is_empty() {
        for &cmd in META_COMMANDS {
            if cmd.starts_with(token) && seen.insert(cmd.to_string()) {
                out.push(cmd.to_string());
            }
        }
        out.sort();
        return out;
    }

    if let Some(col_prefix) = token.strip_prefix('.') {
        let target_var = find_pipe_receiver_var(prefix_slice);
        for (vname, lty) in var_types {
            if let Some(ref tv) = target_var
                && vname != tv
            {
                continue;
            }
            if let Ty::Table(tt) = &lty.ty {
                for c in &tt.cols {
                    if c.name.starts_with(col_prefix) {
                        let cand = format!(".{}", c.name);
                        if seen.insert(cand.clone()) {
                            out.push(cand);
                        }
                    }
                }
            }
        }
        if out.is_empty() && target_var.is_some() {
            for (_, lty) in var_types {
                if let Ty::Table(tt) = &lty.ty {
                    for c in &tt.cols {
                        if c.name.starts_with(col_prefix) {
                            let cand = format!(".{}", c.name);
                            if seen.insert(cand.clone()) {
                                out.push(cand);
                            }
                        }
                    }
                }
            }
        }
        out.sort();
        return out;
    }

    if before.ends_with("|>") {
        for &verb in PIPELINE_VERBS {
            if verb.starts_with(token) && seen.insert(verb.to_string()) {
                out.push(verb.to_string());
            }
        }
        out.sort();
        return out;
    }

    for &cap in &["files", "console", "untyped"] {
        if cap.starts_with(token) && seen.insert(cap.to_string()) {
            out.push(cap.to_string());
        }
    }
    for db in db_names {
        if db.starts_with(token) && seen.insert(db.clone()) {
            out.push(db.clone());
        }
        let lower = db.to_ascii_lowercase();
        if lower.starts_with(token) && seen.insert(lower.clone()) {
            out.push(lower);
        }
    }
    for (vname, _) in var_types {
        if vname.starts_with(token) && seen.insert(vname.clone()) {
            out.push(vname.clone());
        }
    }
    for d in top_decls {
        if d.name.starts_with(token) && seen.insert(d.name.clone()) {
            out.push(d.name.clone());
        }
    }
    out.sort();
    out
}

fn find_pipe_receiver_var(prefix: &str) -> Option<String> {
    let head = prefix.split("|>").next()?.trim();
    let ident = head
        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .find(|s| !s.is_empty())?;
    if ident
        .bytes()
        .next()
        .is_some_and(|b| b.is_ascii_lowercase() || b == b'_')
    {
        Some(ident.to_string())
    } else {
        None
    }
}

pub(crate) fn graduate_session(
    out_path: &Path,
    uses: &[String],
    top_decls: &[TopDeclEntry],
    bindings: &[BindingRecord],
    untyped_sources: &[GraduatedUntypedSource],
    base_dir: &Path,
    policy: Option<&Policy>,
) -> Result<String, String> {
    let Some(last) = bindings.last() else {
        return Err(
            "nothing to graduate: bind a value first, such as `orders = untyped.read_csv(\"orders.csv\")`"
                .to_string(),
        );
    };
    let result = match last.bound_names.as_slice() {
        [name] => name.clone(),
        names => format!("({})", names.join(", ")),
    };
    let mut lines: Vec<String> = bindings
        .iter()
        .map(|b| b.raw_source.trim().to_string())
        .collect();
    let mut sources = Vec::with_capacity(untyped_sources.len());
    for (i, src) in untyped_sources.iter().enumerate() {
        let direct = lines.iter().position(|line| {
            line.split_once('=')
                .is_some_and(|(_, rhs)| rhs.trim() == src.raw_call_fragment)
        });
        let name = match direct {
            Some(at) => {
                let line = lines.remove(at);
                let lhs = line.split('=').next().unwrap_or_default().trim();
                lhs.strip_prefix("var ").unwrap_or(lhs).trim().to_string()
            }
            None => format!("source_{}", i + 1),
        };
        for line in &mut lines {
            *line = line.replace(&src.raw_call_fragment, &name);
        }
        let mut schema = src.inferred.clone();
        schema.name.clone_from(&src.schema_name);
        sources.push(GraduateSource {
            name,
            path: src.path.clone(),
            reader: match src.method.as_str() {
                "read_jsonl" => Reader::Jsonl,
                "read_parquet" => Reader::Parquet,
                "read_xlsx" => Reader::Xlsx(src.sheet.clone()),
                _ => Reader::Csv,
            },
            choices: src
                .inferred
                .cols
                .iter()
                .map(|c| c.distinct_sample.clone())
                .collect(),
            schema,
        });
    }
    lines.push(result);
    graduate(&GraduateRequest {
        out_path,
        sources,
        uses: uses.iter().map(|u| format!("{}\n", u.trim())).collect(),
        decls: top_decls
            .iter()
            .map(|d| format!("{}\n\n", d.source.trim()))
            .collect(),
        body: lines.join("\n"),
        base_dir,
        policy,
    })
}
