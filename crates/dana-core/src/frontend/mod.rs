#![forbid(unsafe_code)]
pub mod ast;
mod doubles;
pub mod format;
pub mod grain;
pub mod imports;
pub mod json;
pub mod lexer;
pub mod literal;
pub mod lower;
pub mod params;
pub mod parser;
pub mod policy;
mod policy_diag;
pub mod privacy;
pub mod resolve;
pub mod sources;
pub mod types;

pub use sources::{FileId, SourceBundle, SourceFile, SourceMap, Span, line_col};

use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{Context, Environment, Program, Request},
};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
    pub detail: Option<Box<String>>,
    pub hint: Option<Box<String>>,
}

impl Diagnostic {
    pub fn new(code: &'static str, span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            code,
            span,
            message: message.into(),
            detail: None,
            hint: None,
        }
    }

    pub fn with_detail(mut self, detail: impl Into<String>) -> Self {
        self.detail = Some(Box::new(detail.into()));
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(Box::new(hint.into()));
        self
    }

    pub fn render(&self, src: Option<&str>) -> String {
        sources::render_diagnostic(self, None, src)
    }

    pub fn render_in(&self, map: &SourceMap) -> String {
        sources::render_diagnostic(self, Some(map), None)
    }

    pub fn render_in_without_excerpt(&self, map: &SourceMap) -> String {
        sources::render_diagnostic_without_excerpt(self, Some(map), None)
    }
}

#[derive(Clone, Debug)]
pub struct BundleDiagnostic {
    pub diagnostic: Diagnostic,
    pub sources: SourceMap,
}

impl BundleDiagnostic {
    pub fn render(&self) -> String {
        self.diagnostic.render_in(&self.sources)
    }

    pub fn render_without_excerpt(&self) -> String {
        sources::render_diagnostic_without_excerpt(&self.diagnostic, Some(&self.sources), None)
    }
}

#[derive(Clone, Debug)]
pub struct CheckedUnit {
    pub program: Program,
    pub context: Context,
    pub meta: lower::PlanMeta,
    pub digest: crate::ir::Digest,
    pub sources: SourceMap,
}

impl CheckedUnit {
    pub fn fixture_environments(&self) -> Vec<Environment> {
        doubles::build_test_envs(&self.program)
    }

    pub fn to_request(&self, live_env: Environment, allow_export: bool) -> Request {
        let mut ctx = self.context.clone();
        ctx.export_enabled = allow_export;
        Request {
            program: self.program.clone(),
            context: ctx,
            live: live_env,
            tests: self.fixture_environments(),
        }
    }
}

pub fn parse_source(bytes: &[u8]) -> Result<ast::Program, Diagnostic> {
    let text = decode_source(bytes)?;
    let tokens = lexer::lex(text)?;
    parser::parse(tokens)
}

fn decode_source(bytes: &[u8]) -> Result<&str, Diagnostic> {
    crate::host::validate_source_utf8(bytes).map_err(|off| {
        Diagnostic::new(
            "E0001",
            Some(Span::new(off, off)),
            format!("invalid UTF-8 or forbidden Unicode scalar at byte {off}"),
        )
    })
}

pub fn format_source(bytes: &[u8]) -> Result<String, Diagnostic> {
    let ast = parse_source(bytes)?;
    Ok(format::format_program(&ast))
}

pub fn check_source(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<CheckedUnit, Diagnostic> {
    let mut unit = check_source_with_export(bytes, policy, lock, true)?;
    unit.context.export_enabled = false;
    Ok(unit)
}

pub fn check_source_with_export(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
    allow_export: bool,
) -> Result<CheckedUnit, Diagnostic> {
    let bundle = SourceBundle::unnamed(bytes.to_vec());
    let params = BTreeMap::new();
    check_bundle_with_export(&bundle, &params, policy, lock, allow_export)
        .map_err(|err| err.diagnostic)
}

pub fn check_bundle(
    bundle: &SourceBundle,
    cli_params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<CheckedUnit, BundleDiagnostic> {
    let mut unit = check_bundle_with_export(bundle, cli_params, policy, lock, true)?;
    unit.context.export_enabled = false;
    Ok(unit)
}

pub fn check_bundle_with_export(
    bundle: &SourceBundle,
    cli_params: &BTreeMap<String, String>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
    allow_export: bool,
) -> Result<CheckedUnit, BundleDiagnostic> {
    let (sources, merged) = imports::load_and_merge_bundle(bundle);
    let wrap = |diagnostic: Diagnostic| BundleDiagnostic {
        diagnostic,
        sources: sources.clone(),
    };
    let mut ast = merged.map_err(wrap)?;
    let resolved = resolve::resolve(&ast).map_err(wrap)?;
    let bound = params::resolve_params(&ast, cli_params).map_err(wrap)?;
    params::try_substitute_params(&mut ast, &bound).map_err(wrap)?;
    let pre = lower::lower_pre_clearance(&sources, &ast, &resolved, policy, lock).map_err(wrap)?;
    let mut checked = privacy::apply_releases(pre, policy).map_err(wrap)?;
    checked.context.export_enabled = allow_export;
    crate::ir::check::check_detailed(&checked.program, Some(&checked.context))
        .map_err(|(node, err)| wrap(policy::check_diagnostic(&checked, node, err)))?;
    policy::verify_destination_locks(&checked, lock).map_err(wrap)?;
    Ok(CheckedUnit {
        program: checked.program,
        context: checked.context,
        meta: checked.meta,
        digest: checked.digest,
        sources,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TestSummary {
    pub passed: usize,
    pub protected: bool,
}
