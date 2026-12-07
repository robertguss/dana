#![forbid(unsafe_code)]
use super::{Diagnostic, Span, ast::*, literal::parse_pos_usize};
use crate::host::{
    has_no_controls, is_supported_file_path, is_valid_https_host, is_valid_https_path,
};
use std::collections::{BTreeMap, BTreeSet};

#[path = "resolve_scope.rs"]
mod resolve_scope;
use resolve_scope::{
    FieldScope, check_expr_scope, check_flow_scope, check_fn_cycles, check_pipeline_cycles,
    check_test,
};

pub const BUILTIN_TAGS: [&str; 5] = ["ferpa", "financial", "health", "pii", "secret"];
const MAX_DECLARATIONS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Tag(usize),
    Schema(usize),
    Source(usize),
    Pipeline(usize),
    Fn(usize),
    Sink(usize),
}

#[derive(Clone, Debug)]
pub struct ResolvedProgram {
    pub tags: Vec<String>,
    pub decls: BTreeMap<String, DeclKind>,
    pub fn_map: BTreeMap<String, usize>,
    pub pipeline_map: BTreeMap<String, usize>,
    pub source_map: BTreeMap<String, usize>,
    pub schema_map: BTreeMap<String, usize>,
    pub closed_pipelines: Vec<usize>,
}

pub fn resolve(program: &Program) -> Result<ResolvedProgram, Diagnostic> {
    if program.decls.len() > MAX_DECLARATIONS {
        return Err(Diagnostic::new(
            "E0101",
            None,
            format!("program exceeds maximum declaration count ({MAX_DECLARATIONS})"),
        ));
    }
    let mut tags: BTreeSet<String> = BUILTIN_TAGS.iter().map(|s| (*s).to_owned()).collect();
    let mut decls = BTreeMap::new();
    let mut decl_spans: BTreeMap<String, Span> = BTreeMap::new();
    let mut fn_map = BTreeMap::new();
    let mut pipeline_map = BTreeMap::new();
    let mut source_map = BTreeMap::new();
    let mut schema_map = BTreeMap::new();
    let mut closed_pipelines = Vec::new();
    let mut test_titles = BTreeSet::new();

    for (idx, decl) in program.decls.iter().enumerate() {
        let (name, span, kind) = match decl {
            Decl::Tag(id, sp) => {
                if BUILTIN_TAGS.contains(&id.name.as_str()) || id.name == "untrusted" {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(id.span),
                        format!(
                            "tag '{}' cannot redeclare built-in tag or untrusted",
                            id.name
                        ),
                    ));
                }
                tags.insert(id.name.clone());
                (id.name.clone(), *sp, DeclKind::Tag(idx))
            }
            Decl::Schema(s) => {
                schema_map.insert(s.name.name.clone(), idx);
                (s.name.name.clone(), s.name.span, DeclKind::Schema(idx))
            }
            Decl::Source(s) => {
                source_map.insert(s.name.name.clone(), idx);
                (s.name.name.clone(), s.name.span, DeclKind::Source(idx))
            }
            Decl::Pipeline(p) => {
                pipeline_map.insert(p.name.name.clone(), idx);
                if p.params.is_empty() {
                    closed_pipelines.push(idx);
                }
                (p.name.name.clone(), p.name.span, DeclKind::Pipeline(idx))
            }
            Decl::Fn(f) => {
                fn_map.insert(f.name.name.clone(), idx);
                (f.name.name.clone(), f.name.span, DeclKind::Fn(idx))
            }
            Decl::Sink(s) => (s.name.name.clone(), s.name.span, DeclKind::Sink(idx)),
            Decl::Test(t) => {
                if !test_titles.insert(t.title.clone()) {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(t.span),
                        "duplicate test title in file",
                    ));
                }
                continue;
            }
        };
        if let Some(prev) = decl_spans.insert(name.clone(), span) {
            return Err(Diagnostic::new(
                "E0101",
                Some(span),
                format!("duplicate top-level declaration '{name}'"),
            )
            .with_hint(format!(
                "previously declared at byte {}..{}",
                prev.start, prev.end
            )));
        }
        decls.insert(name, kind);
    }

    let tag_vec: Vec<String> = tags.into_iter().collect();
    let ctx = ResolveCtx {
        program,
        tags: &tag_vec,
        fn_map: &fn_map,
        pipeline_map: &pipeline_map,
        source_map: &source_map,
        schema_map: &schema_map,
    };

    for decl in &program.decls {
        match decl {
            Decl::Tag(..) => (),
            Decl::Schema(s) => check_schema(&ctx, s)?,
            Decl::Source(s) => check_source(&ctx, s)?,
            Decl::Fn(f) => check_fn(&ctx, f)?,
            Decl::Pipeline(p) => check_pipeline(&ctx, p)?,
            Decl::Sink(s) => check_sink(&ctx, s)?,
            Decl::Test(t) => check_test(&ctx, t)?,
        }
    }

    check_fn_cycles(&ctx)?;
    check_pipeline_cycles(&ctx)?;

    Ok(ResolvedProgram {
        tags: tag_vec,
        decls,
        fn_map,
        pipeline_map,
        source_map,
        schema_map,
        closed_pipelines,
    })
}

pub(crate) struct ResolveCtx<'a> {
    pub(crate) program: &'a Program,
    pub(crate) tags: &'a [String],
    pub(crate) fn_map: &'a BTreeMap<String, usize>,
    pub(crate) pipeline_map: &'a BTreeMap<String, usize>,
    pub(crate) source_map: &'a BTreeMap<String, usize>,
    pub(crate) schema_map: &'a BTreeMap<String, usize>,
}

impl<'a> ResolveCtx<'a> {
    pub(crate) fn get_schema(&self, name: &str) -> Option<&'a SchemaDecl> {
        self.schema_map
            .get(name)
            .and_then(|&i| match &self.program.decls[i] {
                Decl::Schema(s) => Some(s),
                _ => None,
            })
    }

    pub(crate) fn get_source(&self, name: &str) -> Option<&'a SourceDecl> {
        self.source_map
            .get(name)
            .and_then(|&i| match &self.program.decls[i] {
                Decl::Source(s) => Some(s),
                _ => None,
            })
    }

    pub(crate) fn get_pipeline(&self, name: &str) -> Option<&'a PipelineDecl> {
        self.pipeline_map
            .get(name)
            .and_then(|&i| match &self.program.decls[i] {
                Decl::Pipeline(p) => Some(p),
                _ => None,
            })
    }

    pub(crate) fn get_fn(&self, name: &str) -> Option<&'a FnDecl> {
        self.fn_map
            .get(name)
            .and_then(|&i| match &self.program.decls[i] {
                Decl::Fn(f) => Some(f),
                _ => None,
            })
    }
}

fn check_schema(ctx: &ResolveCtx<'_>, s: &SchemaDecl) -> Result<(), Diagnostic> {
    let mut names = BTreeSet::new();
    let mut raws = BTreeSet::new();
    let mut field_info = BTreeMap::new();
    for f in &s.fields {
        if !names.insert(f.name.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(f.name.span),
                format!(
                    "duplicate field '{}' in schema '{}'",
                    f.name.name, s.name.name
                ),
            ));
        }
        let raw = f.alias.as_deref().unwrap_or(&f.name.name).to_owned();
        if !has_no_controls(&raw) {
            return Err(Diagnostic::new(
                "E0101",
                Some(f.span),
                format!(
                    "invalid raw column alias on field '{}' in schema '{}'",
                    f.name.name, s.name.name
                ),
            ));
        }
        if !raws.insert(raw.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(f.span),
                format!("duplicate raw header '{raw}' in schema '{}'", s.name.name),
            ));
        }
        let mut seen_ann = BTreeSet::new();
        for lbl in &f.labels {
            if !seen_ann.insert(lbl.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(lbl.span),
                    format!(
                        "duplicate annotation '{}' on field '{}'",
                        lbl.name, f.name.name
                    ),
                ));
            }
            if lbl.name != "untrusted" && !ctx.tags.contains(&lbl.name) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(lbl.span),
                    format!("undeclared tag '{}' on field '{}'", lbl.name, f.name.name),
                ));
            }
        }
        field_info.insert(f.name.name.clone(), f.ty.1);
    }
    let mut seen_keys = BTreeSet::new();
    for (key, span) in &s.keys {
        let mut cols = BTreeSet::new();
        for k in key {
            if !cols.insert(k.name.clone()) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(k.span),
                    format!("duplicate column '.{}' in schema key", k.name),
                ));
            }
            let Some(&nullable) = field_info.get(&k.name) else {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(k.span),
                    format!("unknown column '.{}' in schema key", k.name),
                ));
            };
            if nullable {
                return Err(Diagnostic::new(
                    "E0102",
                    Some(k.span),
                    format!("schema key column '.{}' cannot be nullable", k.name),
                ));
            }
        }
        let norm: Vec<String> = cols.into_iter().collect();
        if !seen_keys.insert(norm) {
            return Err(Diagnostic::new(
                "E0101",
                Some(*span),
                format!("duplicate key tuple in schema '{}'", s.name.name),
            ));
        }
    }
    let empty = BTreeSet::new();
    for f in &s.fields {
        if let Some(cond) = &f.constraint {
            check_expr_scope(ctx, cond, &empty, FieldScope::Exact(&names))?;
        }
    }
    Ok(())
}

fn check_allows(ctx: &ResolveCtx<'_>, allows: &[Ident]) -> Result<(), Diagnostic> {
    let mut seen = BTreeSet::new();
    for id in allows {
        if id.name == "untrusted" {
            return Err(Diagnostic::new(
                "E0101",
                Some(id.span),
                "'untrusted' is not valid in allows list",
            ));
        }
        if !ctx.tags.contains(&id.name) {
            return Err(Diagnostic::new(
                "E0101",
                Some(id.span),
                format!("undeclared tag '{}' in allows list", id.name),
            ));
        }
        if !seen.insert(id.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(id.span),
                format!("duplicate tag '{}' in allows list", id.name),
            ));
        }
    }
    Ok(())
}

fn check_source(ctx: &ResolveCtx<'_>, s: &SourceDecl) -> Result<(), Diagnostic> {
    if ctx.get_schema(&s.schema.name).is_none() {
        return Err(Diagnostic::new(
            "E0101",
            Some(s.schema.span),
            format!(
                "unknown schema '{}' on source '{}'",
                s.schema.name, s.name.name
            ),
        ));
    }
    match &s.input {
        InputSpec::Db { table, span, .. } => {
            if !has_no_controls(table) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*span),
                    "database table name cannot be empty or contain control characters",
                ));
            }
        }
        InputSpec::File { path, span } => {
            if !is_supported_file_path(path) {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*span),
                    "invalid or unsupported relative file path in source",
                ));
            }
        }
        InputSpec::Https {
            host,
            path,
            auth_secret,
            paginate,
            allows,
            span,
        } => {
            if !is_valid_https_host(host) {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*span),
                    "invalid https host in source",
                ));
            }
            if !is_valid_https_path(path) {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*span),
                    "invalid https path in source",
                ));
            }
            if let Some(sec) = auth_secret
                && !has_no_controls(sec)
            {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*span),
                    "secret name cannot be empty or contain control characters",
                ));
            }
            match paginate {
                PagesSpec::Single { items, .. } if !has_no_controls(items) => {
                    return Err(Diagnostic::new(
                        "E0101",
                        Some(*span),
                        "items key cannot be empty or contain control characters",
                    ));
                }
                PagesSpec::PageNumber {
                    param,
                    per_page,
                    items,
                    has_more,
                    max_pages,
                    ..
                } => {
                    parse_pos_usize(&per_page.raw, Some(per_page.span))?;
                    parse_pos_usize(&max_pages.raw, Some(max_pages.span))?;
                    if !has_no_controls(param)
                        || !has_no_controls(items)
                        || !has_no_controls(has_more)
                    {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(*span),
                            "pagination field name cannot be empty or contain control characters",
                        ));
                    }
                }
                PagesSpec::Cursor {
                    param,
                    items,
                    next,
                    max_pages,
                    ..
                } => {
                    parse_pos_usize(&max_pages.raw, Some(max_pages.span))?;
                    if !has_no_controls(param) || !has_no_controls(items) || !has_no_controls(next)
                    {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(*span),
                            "pagination field name cannot be empty or contain control characters",
                        ));
                    }
                }
                PagesSpec::LinkHeader {
                    items, max_pages, ..
                } => {
                    parse_pos_usize(&max_pages.raw, Some(max_pages.span))?;
                    if !has_no_controls(items) {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(*span),
                            "items key cannot be empty or contain control characters",
                        ));
                    }
                }
                _ => (),
            }
            if let Some(tags) = allows {
                check_allows(ctx, tags)?;
            }
        }
    }
    Ok(())
}

fn check_fn(ctx: &ResolveCtx<'_>, f: &FnDecl) -> Result<(), Diagnostic> {
    let mut params = BTreeSet::new();
    for p in &f.params {
        if !params.insert(p.name.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(p.name.span),
                format!(
                    "duplicate parameter '{}' in fn '{}'",
                    p.name.name, f.name.name
                ),
            ));
        }
    }
    check_expr_scope(ctx, &f.body, &params, FieldScope::None)
}

fn check_pipeline(ctx: &ResolveCtx<'_>, p: &PipelineDecl) -> Result<(), Diagnostic> {
    let mut params = BTreeSet::new();
    for param in &p.params {
        if !params.insert(param.name.name.clone()) {
            return Err(Diagnostic::new(
                "E0101",
                Some(param.name.span),
                format!(
                    "duplicate parameter '{}' in pipeline '{}'",
                    param.name.name, p.name.name
                ),
            ));
        }
        if ctx.get_schema(&param.schema.name).is_none() {
            return Err(Diagnostic::new(
                "E0101",
                Some(param.schema.span),
                format!(
                    "unknown schema '{}' in pipeline parameter",
                    param.schema.name
                ),
            ));
        }
    }
    check_flow_scope(ctx, &p.flow, &params)
}

fn check_sink(ctx: &ResolveCtx<'_>, s: &SinkDecl) -> Result<(), Diagnostic> {
    match &s.dest {
        DestSpec::Stdout { .. } => (),
        DestSpec::File {
            path, allows, span, ..
        } => {
            if !is_supported_file_path(path) {
                return Err(Diagnostic::new(
                    "E0202",
                    Some(*span),
                    "invalid or unsupported relative sink file path",
                ));
            }
            if let Some(tags) = allows {
                check_allows(ctx, tags)?;
            }
        }
        DestSpec::DbUpsert {
            table,
            allows,
            span,
            ..
        } => {
            if !has_no_controls(table) {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(*span),
                    "destination table name cannot be empty or contain control characters",
                ));
            }
            if let Some(tags) = allows {
                check_allows(ctx, tags)?;
            }
        }
    }
    check_flow_scope(ctx, &s.flow, &BTreeSet::new())
}
