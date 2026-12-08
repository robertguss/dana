#![forbid(unsafe_code)]
pub mod ast;
mod doubles;
pub mod format;
pub mod grain;
pub mod json;
pub mod lexer;
pub mod literal;
pub mod lower;
pub mod parser;
pub mod policy;
pub mod privacy;
pub mod resolve;
pub mod types;

use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{Context, Environment, Program, Request},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
    pub hint: Option<String>,
}

impl Diagnostic {
    pub fn new(code: &'static str, span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            code,
            span,
            message: message.into(),
            hint: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn render(&self, src: Option<&str>) -> String {
        let loc = match (self.span, src) {
            (Some(sp), Some(text)) => {
                let (line, col) = line_col(text, sp.start);
                format!("{line}:{col}: ")
            }
            _ => String::new(),
        };
        let msg = crate::host::sanitize_display(&self.message);
        let mut out = format!("error[{}]: {}{msg}", self.code, loc);
        if let Some(hint) = &self.hint {
            let clean_hint = crate::host::sanitize_display(hint);
            out.push_str(&format!("\nhint: {clean_hint}"));
        }
        out
    }
}

pub fn line_col(text: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(text.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, ch) in text.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

#[derive(Clone, Debug)]
pub struct CheckedUnit {
    pub program: Program,
    pub context: Context,
    pub digest: crate::ir::Digest,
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
    let text = decode_source(bytes)?;
    let ast = parser::parse(lexer::lex(text)?)?;
    let resolved = resolve::resolve(&ast)?;
    let pre = lower::lower_pre_clearance(text, &ast, &resolved, policy, lock)?;
    let mut checked = privacy::apply_releases(pre, policy)?;
    checked.context.export_enabled = allow_export;
    crate::ir::check::check_detailed(&checked.program, Some(&checked.context))
        .map_err(|(node, err)| policy::check_diagnostic(&checked, node, err))?;
    policy::verify_destination_locks(&checked, lock)?;
    Ok(CheckedUnit {
        program: checked.program,
        context: checked.context,
        digest: checked.digest,
    })
}

pub fn run_tests(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<TestSummary, Diagnostic> {
    let unit = check_source(bytes, policy, lock)?;
    let p = &unit.program;
    let protected = !crate::ir::integrity::job_outcome(p).within(&vec![]);
    for test in &p.tests {
        crate::vm::fixtures::run_fixture(p, test, None, crate::vm::batch::DEFAULT_BATCH_SIZE)
            .map_err(|code| {
                let message = if protected {
                    "test execution failed (protected transcript withheld)".to_owned()
                } else {
                    format!("test execution failed ({})", crate::ir::Wire::render(&code))
                };
                Diagnostic::new("E0301", None, message)
            })?;
    }
    Ok(TestSummary {
        passed: p.tests.len(),
        protected,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TestSummary {
    pub passed: usize,
    pub protected: bool,
}
