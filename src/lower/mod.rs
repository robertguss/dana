//! Final lowering from [`CheckedProgram`] into a verified [`ExecProgram`], with
//! automatic Core IR v0.1 extraction and `core::check_program` sanity verification
//! whenever the program stays within the Lean-verified Core IR v0.1 subset.

use crate::base::{DiagCode, Diagnostic, Span};
use crate::check::CheckedProgram;
use crate::core::check::{CheckError, CheckErrorKind, check_program};
use crate::core::syntax::{Ident, Program as CoreProgram};
use crate::runtime::ir::ExecProgram;

/// Lowered output ready for execution (on `--oracle` or the Slice 2C vectorized VM)
/// and optional canonical `(dana-core 0.1 ...)` emission.
#[derive(Clone, Debug)]
pub struct LoweredProgram {
    pub root_name: String,
    pub exec: ExecProgram,
    /// Present when the entire lowered program lies within the Lean-verified Core IR v0.1
    /// subset and has passed `core::check_program` verification.
    pub verified_core: Option<CoreProgram>,
    pub outside_core_reason: Option<String>,
}

impl LoweredProgram {
    #[must_use]
    pub fn formal_tier(&self) -> &'static str {
        if self.verified_core.is_some() {
            "core-v0.1-lean-verified"
        } else {
            "surface-checked"
        }
    }

    #[must_use]
    pub fn tier_summary(&self) -> String {
        match &self.outside_core_reason {
            Some(reason) => format!("{} (outside Core IR v0.1: {reason})", self.formal_tier()),
            None => self.formal_tier().to_string(),
        }
    }
}

/// Lower a [`CheckedProgram`] into a [`LoweredProgram`], verifying the Core IR v0.1
/// representation via `core::check_program` whenever expressible in Core IR v0.1.
///
/// # Errors
/// Returns a [`Diagnostic`] with [`DiagCode::CoreVerifyError`] if a pure Core IR v0.1
/// lowered program fails the internal Core IR verifier (indicating a compiler lowering bug),
/// unless the failure is a flow rejection in a function that branches on a tagged payload.
pub fn lower_program(checked: CheckedProgram) -> Result<LoweredProgram, Diagnostic> {
    let (verified_core, outside_core_reason) = match checked.exec.try_to_core_program() {
        Ok(core_prog) => match check_program(&core_prog) {
            Ok(()) => (Some(core_prog), None),
            Err(err) => {
                if let Some(reason) =
                    tagged_payload_branch_reason(&err, &checked.tagged_payload_branch_fns)
                {
                    (None, Some(reason))
                } else if let Some(reason) = tagged_ctor_reason(&err, &checked.tagged_ctor_fns) {
                    // The whole program must pass with only the constructor rule
                    // changed. Do not classify an unrelated failure by function name.
                    if let Err(other) = crate::core::check::check_surface_ctor_labels(&core_prog) {
                        return Err(core_defect(&other, &checked.spans));
                    }
                    (None, Some(reason))
                } else {
                    return Err(core_defect(&err, &checked.spans));
                }
            }
        },
        Err(reason) => (None, Some(reason)),
    };

    Ok(LoweredProgram {
        root_name: checked.root_name,
        exec: checked.exec,
        verified_core,
        outside_core_reason,
    })
}

fn tagged_payload_branch_reason(err: &CheckError, branch_fns: &[Ident]) -> Option<String> {
    let name = err.function.as_ref()?;
    (err.kind == CheckErrorKind::Flow && branch_fns.contains(name)).then(|| {
        format!(
            "a `try` or `case` branch in function `{name}` on a value that carries tagged columns; Core IR v0.1 taints the code after that branch"
        )
    })
}

fn tagged_ctor_reason(err: &CheckError, ctor_fns: &[Ident]) -> Option<String> {
    let name = err.function.as_ref()?;
    ctor_fns.contains(name).then(|| {
        format!(
            "a struct or enum constructor in function `{name}` carrying a tagged field; Core IR v0.1 taints the whole data value"
        )
    })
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
            "internal Core IR v0.1 verification failed{place}: {err}; this is a compiler defect, not an error in your program"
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
