//! Final lowering from [`CheckedProgram`] into a verified [`ExecProgram`], with
//! mandatory Core IR v1.0 lowering and `core::check_program` verification.

use crate::base::{DiagCode, Diagnostic, Span};
use crate::check::CheckedProgram;
use crate::core::check::{CheckError, check_program};
use crate::core::syntax::{Ident, Program as CoreProgram};
use crate::runtime::ir::ExecProgram;

/// Lowered output ready for execution (on `--oracle` or the Slice 2C vectorized VM)
/// and canonical `(dana-core 1.0 ...)` emission.
#[derive(Clone, Debug)]
pub struct LoweredProgram {
    pub root_name: String,
    pub exec: ExecProgram,
    /// Verified Core IR v1.0 program accepted by `core::check_program`.
    pub verified_core: Option<CoreProgram>,
    pub outside_core_reason: Option<String>,
}

impl LoweredProgram {
    #[must_use]
    pub fn formal_tier(&self) -> &'static str {
        if self.verified_core.is_some() {
            "core-v1.0-lean-verified"
        } else {
            "core-v1.0-error"
        }
    }

    #[must_use]
    pub fn tier_summary(&self) -> String {
        match &self.outside_core_reason {
            Some(reason) => format!("{} (Core IR v1.0 error: {reason})", self.formal_tier()),
            None => self.formal_tier().to_string(),
        }
    }
}

/// Lower a [`CheckedProgram`] into a [`LoweredProgram`], enforcing total Core IR v1.0
/// conversion and mandatory `core::check_program` verification.
///
/// # Errors
/// Returns a [`Diagnostic`] with [`DiagCode::CoreVerifyError`] if Core IR v1.0 lowering
/// or `core::check_program` verification fails (indicating a compiler defect).
pub fn lower_program(mut checked: CheckedProgram) -> Result<LoweredProgram, Diagnostic> {
    let core_prog = checked
        .exec
        .try_to_core_program()
        .map_err(|reason| core_lowering_defect(&reason, &checked.spans))?;
    check_program(&core_prog).map_err(|err| {
        crate::check::types::grain_diagnostic(&err, &checked.spans, None)
            .unwrap_or_else(|| core_defect(&err, &checked.spans))
    })?;

    for metric in &mut checked.exec.metrics {
        let schema_names: Vec<_> = metric.param_schemas.iter().flatten().cloned().collect();
        let (wire, reachable) =
            crate::core::text::metric_dependency_wire(&core_prog, &metric.function, &schema_names);
        let mut hash = crate::formats::crypto::Sha256::new();
        hash.update(b"dana.metric.v1\0");
        hash.update(metric.metric_sha256.as_bytes());
        hash.update(wire.as_bytes());
        for schema in &checked.exec.schemas {
            if reachable.contains(&schema.decl.name) {
                hash.update(
                    format!("{:?}{:?}", schema.source_names, schema.constraints).as_bytes(),
                );
            }
        }
        metric.metric_sha256 = crate::formats::crypto::to_hex_lower(&hash.finalize());
    }
    Ok(LoweredProgram {
        root_name: checked.root_name,
        exec: checked.exec,
        verified_core: Some(core_prog),
        outside_core_reason: None,
    })
}

fn core_lowering_defect(reason: &str, _spans: &[(Ident, String, Span)]) -> Diagnostic {
    Diagnostic::error(
        DiagCode::CoreVerifyError,
        format!(
            "internal Core IR v1.0 lowering failed: {reason}; this is a compiler defect, not an error in your program"
        ),
    )
}

fn core_defect(err: &CheckError, spans: &[(Ident, String, Span)]) -> Diagnostic {
    let place = err
        .function
        .as_ref()
        .map(|name| format!(" in function `{name}`"))
        .unwrap_or_default();
    let diag = Diagnostic::error(
        DiagCode::CoreVerifyError,
        format!(
            "internal Core IR v1.0 verification failed{place}: {err}; this is a compiler defect, not an error in your program"
        ),
    );
    let span = err
        .function
        .as_ref()
        .and_then(|name| spans.iter().find(|(id, _, _)| id == name));
    match span {
        Some((_, _, span)) => diag.with_span(*span),
        None => diag,
    }
}
