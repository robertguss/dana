//! Verified `.dana`, redacted HTML5, and redacted Markdown notebook exporters.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::fs;

use crate::base::{SourceMap, render_diagnostic};
use crate::check::{check_resolved_with_lock, resolve_module_in_dir};
use crate::core::check::{is_safe_relative_path, policy_allows_export};
use crate::core::syntax::{AggKind, ColSpec, LTy, ScalarTy, TagSet, Ty};
use crate::oracle::value::{ReportVal, TableRow, TableVal, Val, redact_tags, render_public_val};
use crate::syntax::{format_module, parse_fragment, parse_module};
use crate::viz::report::{render_html_report, render_markdown_report};

use super::dag::{CellKind, CellState, KernelEngine, KernelErr, split_use_lines};
use super::protocol::{check_chart_export_allowed, unallowed_tags};

/// Export format supported by `POST /v1/export`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportFormat {
    Dana,
    Html,
    Markdown,
}

impl ExportFormat {
    /// Parse `"dana"`, `"html"`, or `"markdown"` / `"md"`.
    ///
    /// # Errors
    /// Returns an error string on unsupported format names.
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "dana" => Ok(Self::Dana),
            "html" => Ok(Self::Html),
            "markdown" | "md" => Ok(Self::Markdown),
            other => Err(format!("unsupported export format `{other}`")),
        }
    }
}

/// Export result payload returned by [`export_notebook`].
#[derive(Clone, Debug)]
pub struct ExportResult {
    pub format: ExportFormat,
    pub content: String,
    pub written_path: Option<String>,
    pub checked_ok: bool,
}

/// Export the active notebook DAG into a canonically formatted & verified `.dana` module
/// or a strictly redacted self-contained HTML5 / Markdown report.
///
/// # Errors
/// Returns [`KernelErr`] on cycle errors, Dana module verification failure, or unsafe `write_path`.
pub fn export_notebook(
    engine: &KernelEngine,
    format: ExportFormat,
    module_name: Option<&str>,
    write_path: Option<&str>,
) -> Result<ExportResult, KernelErr> {
    let order = engine.topo_order()?;
    let (content, checked_ok) = match format {
        ExportFormat::Dana => (export_dana_module(engine, &order, module_name)?, true),
        ExportFormat::Html => {
            let rep =
                build_redacted_report(engine, &order, module_name.unwrap_or("DanaBook Report"));
            (render_html_report(&rep), true)
        }
        ExportFormat::Markdown => {
            let rep =
                build_redacted_report(engine, &order, module_name.unwrap_or("DanaBook Report"));
            (render_markdown_report(&rep), true)
        }
    };

    let written_path = if let Some(raw) = write_path {
        if !is_safe_relative_path(raw) {
            return Err(KernelErr::Forbidden(format!(
                "export path `{raw}` is not a safe relative path"
            )));
        }
        if let Some(pol) = engine.policy()
            && !policy_allows_export(pol, raw, &TagSet::empty())
        {
            return Err(KernelErr::Forbidden(format!(
                "dana.policy forbids export write path `{raw}`"
            )));
        }
        let confined = engine.confine_work_dir_path(raw)?;
        if let Some(parent) = confined.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| KernelErr::BadRequest(format!("create export dir failed: {e}")))?;
        }
        fs::write(&confined, &content)
            .map_err(|e| KernelErr::BadRequest(format!("write export `{raw}` failed: {e}")))?;
        Some(confined.display().to_string())
    } else {
        None
    };

    Ok(ExportResult {
        format,
        content,
        written_path,
        checked_ok,
    })
}

fn valid_module_cap_name(raw: Option<&str>) -> String {
    let candidate = raw.unwrap_or("DanaBookExport").trim();
    if !candidate.is_empty()
        && candidate.as_bytes()[0].is_ascii_uppercase()
        && candidate
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        candidate.to_string()
    } else {
        "DanaBookExport".to_string()
    }
}

fn export_dana_module(
    engine: &KernelEngine,
    order: &[String],
    module_name: Option<&str>,
) -> Result<String, KernelErr> {
    let mod_name = valid_module_cap_name(module_name);
    let mut uses: Vec<String> = vec!["use Stats".to_string()];
    let mut top_decls = Vec::new();
    let mut untyped_schemas: Vec<String> = Vec::new();
    let mut seen_schema_names = HashSet::new();
    let mut body_stmts: Vec<String> = Vec::new();
    let mut last_table_var: Option<String> = None;
    let mut uses_files = false;
    let mut used_dbs: Vec<String> = Vec::new();

    for cid in order {
        let Some(c) = engine.cells.get(cid) else {
            continue;
        };
        if c.kind == CellKind::Markdown {
            for line in c.source.lines() {
                body_stmts.push(format!("# {}", line.trim()));
            }
            continue;
        }
        if c.kind == CellKind::Sql {
            body_stmts.push(format!("# [SQL cell `{}`]", c.id));
            for line in c.source.lines() {
                body_stmts.push(format!("# {}", line.trim()));
            }
            continue;
        }

        for u in &c.uses {
            if !uses.contains(u) {
                uses.push(u.clone());
            }
        }
        for td in &c.top_decls {
            if matches!(td.kind, "schema" | "struct" | "enum") {
                seen_schema_names.insert(td.name.clone());
            }
            top_decls.push(td.source.trim().to_string());
        }

        let (_, body) = split_use_lines(&c.source);
        if body.trim().is_empty() {
            continue;
        }
        let mut next_lock_id = untyped_schemas.len() + 1;
        let body = engine
            .rewrite_locked_db_table_calls(&body, &mut untyped_schemas, &mut next_lock_id)
            .map_err(KernelErr::BadRequest)?;
        let mut sm = SourceMap::new();
        let fid = sm.add_file(format!("<export:{}>", c.id), format!("{body}\n"));
        let frag = parse_fragment(fid, &format!("{body}\n"))
            .map_err(|d| KernelErr::BadRequest(render_diagnostic(&d, &sm)))?;

        let mut cell_stmt_lines = Vec::new();
        for item in &frag.items {
            if let crate::syntax::FragmentItem::Stmt(st) = item {
                let raw = body
                    .get(st.span.start as usize..st.span.end as usize)
                    .unwrap_or("")
                    .trim()
                    .to_string();
                if !raw.is_empty() {
                    let rewritten = rewrite_untyped_for_export(
                        &raw,
                        c,
                        &mut untyped_schemas,
                        &mut seen_schema_names,
                        &mut uses_files,
                    );
                    cell_stmt_lines.push(rewritten);
                }
            }
        }
        for (db_name, _) in &engine.db_bindings {
            if body.contains(db_name) && !used_dbs.contains(db_name) {
                used_dbs.push(db_name.clone());
            }
        }
        if body.contains("files.") || body.contains("ReadFiles") {
            uses_files = true;
        }

        if let Some(v) = c.defines_vars.last() {
            last_table_var = Some(v.clone());
        }
        body_stmts.extend(cell_stmt_lines);
    }

    let mut params = Vec::new();
    if uses_files {
        params.push("files: ReadFiles".to_string());
    }
    params.push("console: Console".to_string());
    let mut db_param_map: Vec<(String, String)> = Vec::new();
    for db_name in &used_dbs {
        let param_name = format!("db_{}", db_name.to_ascii_lowercase());
        params.push(format!("{param_name}: ReadDB({db_name})"));
        db_param_map.push((db_name.clone(), param_name));
    }

    let mut raw_mod = String::new();
    let _ = writeln!(raw_mod, "module {mod_name}\n");
    for u in &uses {
        let _ = writeln!(raw_mod, "{u}");
    }
    raw_mod.push('\n');
    for s in &untyped_schemas {
        raw_mod.push_str(s);
        raw_mod.push('\n');
    }
    for td in &top_decls {
        raw_mod.push_str(td);
        raw_mod.push_str("\n\n");
    }
    let _ = writeln!(raw_mod, "fn main({}) : Int", params.join(", "));
    for st in &body_stmts {
        let mut stmt_line = st.clone();
        for (db_cap, db_param) in &db_param_map {
            stmt_line = stmt_line.replace(&format!("{db_cap}."), &format!("{db_param}."));
        }
        for line in stmt_line.lines() {
            let _ = writeln!(raw_mod, "  {line}");
        }
    }
    if let Some(v) = &last_table_var {
        let _ = writeln!(raw_mod, "  console.print(\"Export `{v}` ready\")");
    }
    raw_mod.push_str("  0\nend\n");

    let mut sm = SourceMap::new();
    let fid = sm.add_file("<export.dana>".to_string(), raw_mod.clone());
    let parsed = parse_module(fid, &raw_mod).map_err(|d| {
        KernelErr::BadRequest(format!(
            "export parse error:\n{}",
            render_diagnostic(&d, &sm)
        ))
    })?;
    let formatted = format_module(&parsed);

    // Type- and privacy-check the formatted module to guarantee it passes `dana check`.
    let mut check_sm = SourceMap::new();
    let cfid = check_sm.add_file("<export.dana>".to_string(), formatted.clone());
    let reparsed = parse_module(cfid, &formatted)
        .map_err(|d| KernelErr::Internal(render_diagnostic(&d, &check_sm)))?;
    let resolved = resolve_module_in_dir(
        cfid,
        reparsed,
        Some(&engine.canon_work_dir),
        engine.cfg.policy.clone(),
        &mut check_sm,
    )
    .map_err(|ds| {
        KernelErr::BadRequest(
            ds.iter()
                .map(|d| render_diagnostic(d, &check_sm))
                .collect::<String>(),
        )
    })?;
    let _ = check_resolved_with_lock(&resolved, &check_sm, engine.schema_lock.as_ref()).map_err(
        |ds| {
            KernelErr::BadRequest(
                ds.iter()
                    .map(|d| render_diagnostic(d, &check_sm))
                    .collect::<String>(),
            )
        },
    )?;

    Ok(formatted)
}

fn rewrite_untyped_for_export(
    stmt_src: &str,
    cell: &CellState,
    untyped_schemas: &mut Vec<String>,
    seen_schema_names: &mut HashSet<String>,
    uses_files: &mut bool,
) -> String {
    if !stmt_src.contains("untyped.") {
        return stmt_src.to_string();
    }
    let Some(inferred) = cell.untyped_schemas.first() else {
        return stmt_src.to_string();
    };
    *uses_files = true;
    let schema_name = format!("Exported{}", inferred.name);
    if seen_schema_names.insert(schema_name.clone()) {
        untyped_schemas.push(crate::repl::render_untyped_public_schema(
            &schema_name,
            inferred,
        ));
    }

    // Rewrite `var = untyped.read_csv("file.csv")` -> `(var, _) = try files.read_csv("file.csv", as: Schema)`
    for method in ["read_csv", "read_jsonl", "read_xlsx", "read_parquet"] {
        let needle = format!("untyped.{method}(");
        if let Some(pos) = stmt_src.find(&needle) {
            let lhs = stmt_src[..pos].trim().trim_end_matches('=').trim();
            let rest = &stmt_src[pos + needle.len()..];
            if let Some(end_paren) = rest.rfind(')') {
                let inner_args = rest[..end_paren].trim();
                if method == "read_parquet" {
                    return format!(
                        "{lhs} = try files.read_parquet({inner_args}, as: {schema_name})"
                    );
                }
                return format!("({lhs}, _) = try files.{method}({inner_args}, as: {schema_name})");
            }
        }
    }
    stmt_src.to_string()
}

fn build_redacted_report(engine: &KernelEngine, order: &[String], title: &str) -> ReportVal {
    let reveal = engine.reveal_tags();
    let mut rep = ReportVal {
        title: title.to_string(),
        ..ReportVal::default()
    };

    for cid in order {
        let Some(c) = engine.cells.get(cid) else {
            continue;
        };
        if c.kind == CellKind::Markdown {
            rep.push_markdown(c.source.clone());
            continue;
        }
        let Some((lty, val)) = &c.primary_val else {
            continue;
        };
        match (val, &lty.ty) {
            (Val::Table(_) | Val::Columnar(_), _) => {
                let tv = match val {
                    Val::Table(tv) => tv.clone(),
                    Val::Columnar(vm) => vm.to_table_val(),
                    _ => unreachable!(),
                };
                let sanitized = sanitize_table_for_report(&tv, lty, &reveal);
                let headers = sanitized.cols.iter().map(|col| col.name.clone()).collect();
                let rows = sanitized
                    .rows
                    .into_iter()
                    .take(200)
                    .map(|r| r.cells)
                    .collect();
                rep.push_table(headers, rows);
            }
            (Val::Chart(cv), _) => {
                if let Err(marker) = check_chart_export_allowed(lty, &reveal) {
                    rep.push_summary(format!("Cell `{}` chart omitted ({marker})", c.id));
                } else {
                    rep.push_chart((**cv).clone());
                }
            }
            (Val::Report(sub), Ty::Report(rtags)) => {
                let unauth = unallowed_tags(&lty.tags.union(rtags), &reveal);
                if !unauth.is_empty() {
                    rep.push_summary(format!(
                        "Cell `{}` report omitted ({})",
                        c.id,
                        redact_tags(&unauth)
                    ));
                } else {
                    for blk in sub.ordered_blocks() {
                        rep.items.push(blk);
                    }
                    rep.summaries.extend(sub.summaries.iter().cloned());
                    rep.charts.extend(sub.charts.iter().cloned());
                    rep.tables.extend(sub.tables.iter().cloned());
                }
            }
            _ => {
                let rendered = crate::repl::format_repl_value(val, lty, &reveal, &c.struct_layouts);
                if !rendered.is_empty() {
                    rep.summaries.push(format!("{}: {}", c.id, rendered));
                } else {
                    let _ = render_public_val(val);
                }
            }
        }
    }
    rep
}

fn sanitize_table_for_report(tv: &TableVal, lty: &LTy, reveal: &TagSet) -> TableVal {
    let metas = super::protocol::build_column_metas(&tv.cols, lty, reveal);
    let cols = tv
        .cols
        .iter()
        .zip(&metas)
        .map(|(col, meta)| ColSpec {
            name: col.name.clone(),
            ty: if meta.redacted {
                ScalarTy::Text
            } else {
                col.ty.clone()
            },
            tags: col.tags.clone(),
            bucketed: col.bucketed,
            agg_kind: AggKind::Raw,
        })
        .collect();
    let rows = tv
        .rows
        .iter()
        .map(|r| {
            let cells = r
                .cells
                .iter()
                .zip(&metas)
                .map(|(cell, meta)| {
                    if let Some(marker) = &meta.redacted_marker {
                        Val::Text(marker.clone())
                    } else {
                        cell.clone()
                    }
                })
                .collect();
            TableRow {
                cells,
                group_meta: None,
            }
        })
        .collect();
    TableVal { cols, rows }
}
