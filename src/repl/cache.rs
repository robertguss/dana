//! Incremental variable caching, Tab completion, and `:graduate` script synthesis for `dana repl`.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::Path;

use crate::base::FileId;
use crate::core::syntax::{BUILT_IN_TAGS, LTy, TableTy, Ty};
use crate::formats::infer::{InferredSchema, default_schema_name_from_path};
use crate::oracle::value::Val;
use crate::repl::{TopDeclEntry, render_table_ty_as_schema};
use crate::syntax::{format_module, parse_module};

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
    "left_join_one",
    "semi_join",
    "anti_join",
    "window",
    "dedupe_by",
    "fill_gaps",
    "pivot_wider",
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

pub(crate) fn render_graduated_script(
    out_path: &Path,
    uses: &[String],
    top_decls: &[TopDeclEntry],
    raw_bindings: &[String],
    untyped_sources: &[GraduatedUntypedSource],
    db_bindings: &[(String, String)],
) -> String {
    let mod_name = default_schema_name_from_path(out_path);
    let mut out = String::new();
    let _ = writeln!(out, "module {mod_name}");
    for u in uses {
        let _ = writeln!(out, "{}", u.trim());
    }
    out.push('\n');

    let mut emitted_schemas: HashSet<String> = HashSet::new();
    let mut declared_tags: HashSet<String> =
        BUILT_IN_TAGS.iter().map(|t| (*t).to_string()).collect();
    for d in top_decls {
        if d.kind == "tag" {
            declared_tags.insert(d.name.clone());
        }
        if d.kind == "schema" {
            emitted_schemas.insert(d.name.clone());
        }
    }
    for src in untyped_sources {
        for c in &src.inferred.cols {
            for t in &c.tags {
                if declared_tags.insert(t.clone()) {
                    let _ = writeln!(out, "tag {t}");
                }
            }
        }
    }

    for src in untyped_sources {
        if emitted_schemas.insert(src.schema_name.clone()) {
            let mut renamed = src.inferred.clone();
            renamed.name.clone_from(&src.schema_name);
            out.push_str(&renamed.render_dana());
            out.push('\n');
        }
    }

    for d in top_decls {
        out.push_str(d.source.trim());
        out.push_str("\n\n");
    }

    let mut params = vec![
        "files: ReadFiles".to_string(),
        "console: Console".to_string(),
    ];
    for (db_name, _) in db_bindings {
        let lower = db_name.to_ascii_lowercase();
        params.push(format!("{lower}: ReadDB({db_name})"));
    }

    let returns_result = !untyped_sources.is_empty();
    let ret_ty = if returns_result {
        "Result(Int, Text)"
    } else {
        "Unit"
    };
    let _ = writeln!(out, "fn main({}) : {ret_ty}", params.join(", "));
    if raw_bindings.is_empty() {
        out.push_str("  console.print(\"ok\")\n");
    } else {
        let mut hoist_idx = 0usize;
        for b in raw_bindings {
            let mut line_src = b.clone();
            let mut hoisted = Vec::new();
            for src in untyped_sources {
                if !line_src.contains(&src.raw_call_fragment) {
                    continue;
                }
                let call = match src.method.as_str() {
                    "read_csv" => {
                        format!(
                            "try files.read_csv({:?}, as: {})",
                            src.path, src.schema_name
                        )
                    }
                    "read_jsonl" => {
                        format!(
                            "try files.read_jsonl({:?}, as: {})",
                            src.path, src.schema_name
                        )
                    }
                    "read_parquet" => {
                        let repl = format!(
                            "try files.read_parquet({:?}, as: {})",
                            src.path, src.schema_name
                        );
                        line_src = line_src.replace(&src.raw_call_fragment, &repl);
                        continue;
                    }
                    "read_xlsx" => match &src.sheet {
                        Some(sh) => format!(
                            "try files.read_xlsx({:?}, as: {}, sheet: {:?})",
                            src.path, src.schema_name, sh
                        ),
                        None => format!(
                            "try files.read_xlsx({:?}, as: {})",
                            src.path, src.schema_name
                        ),
                    },
                    _ => continue,
                };
                if let Some((lhs, rhs)) = line_src.split_once('=')
                    && rhs.trim() == src.raw_call_fragment
                {
                    let lhs_trim = lhs.trim();
                    let var_name = lhs_trim.strip_prefix("var ").unwrap_or(lhs_trim).trim();
                    line_src = format!("({var_name}, _bad_{var_name}) = {call}");
                } else {
                    hoist_idx += 1;
                    let tmp = format!("__src_{hoist_idx}");
                    hoisted.push(format!("({tmp}, _bad_{hoist_idx}) = {call}"));
                    line_src = line_src.replace(&src.raw_call_fragment, &tmp);
                }
            }
            for (db_name, _) in db_bindings {
                let lower = db_name.to_ascii_lowercase();
                line_src = line_src.replace(&format!("{db_name}."), &format!("{lower}."));
            }
            for h in hoisted {
                out.push_str("  ");
                out.push_str(&h);
                out.push('\n');
            }
            for line in line_src.lines() {
                out.push_str("  ");
                out.push_str(line);
                out.push('\n');
            }
        }
    }
    if returns_result {
        out.push_str("  Ok(0)\n");
    }
    out.push_str("end\n\n");
    out.push_str("test \"graduated smoke\"\n");
    out.push_str("  assert 1 + 1 == 2\n");
    out.push_str("end\n");

    match parse_module(FileId(0), &out) {
        Ok(m) => format_module(&m),
        Err(_) => out,
    }
}
