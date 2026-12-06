#![forbid(unsafe_code)]
use super::{Diagnostic, privacy::CheckedProgram};
use crate::{
    host::policy::Policy,
    ir::{
        Base, Destination, Trust, hex,
        integrity::{delimited, job_outcome, sink as ir_sink},
    },
};

pub fn check(checked: &CheckedProgram, _policy: &Policy) -> Result<(), Diagnostic> {
    let p = &checked.program;
    let outcome = job_outcome(p);
    for (idx, s) in p.3.iter().enumerate() {
        let span = checked.meta.sink_spans.get(idx).copied();
        let dest_span = checked.meta.sink_dest_spans.get(idx).copied();
        let t = &s.1.1;
        let l = t.all().join(&outcome);

        if let Destination::File(path, private, sanitize) = &s.1.0 {
            if *sanitize && !delimited(path) {
                return Err(Diagnostic::new(
                    "E0202",
                    dest_span.or(span),
                    format!(
                        "sanitize_formulas: true is only valid on delimited CSV/TSV files, got '{path}'"
                    ),
                ));
            }
            if delimited(path)
                && !*sanitize
                && t.0
                    .iter()
                    .any(|f| f.1.0 == Base::Text && (f.2.join(&t.axes()).1 == Trust::Untrusted))
            {
                return Err(Diagnostic::new(
                    "E0202",
                    dest_span.or(span),
                    format!("unsanitized delimited sink '{path}' cannot write untrusted Text values"),
                )
                .with_hint("set sanitize_formulas: true on the sink or discharge scalar tokens with validate_token(...)"));
            }
            if ir_sink(p, s, None).is_err() {
                if !l.within(&s.1.2) {
                    return Err(Diagnostic::new(
                        "E0201",
                        dest_span.or(span),
                        format!("sink '{}' output tags exceed its allows list", s.0),
                    )
                    .with_hint(format!("current plan digest is {}", hex(&checked.digest))));
                }
                if !l.0.is_empty() && !*private {
                    return Err(Diagnostic::new(
                        "E0201",
                        dest_span.or(span),
                        format!("protected file sink '{path}' requires private: true"),
                    ));
                }
                return Err(Diagnostic::new(
                    "E0202",
                    dest_span.or(span),
                    format!(
                        "unsanitized delimited sink '{path}' depends on untrusted control flow or unvalidated failures"
                    ),
                )
                .with_hint("add sanitize_formulas: true on the delimited file sink"));
            }
        } else if ir_sink(p, s, None).is_err() {
            if !l.within(&s.1.2) {
                return Err(Diagnostic::new(
                    "E0201",
                    dest_span.or(span),
                    format!("sink '{}' output tags exceed its allows list", s.0),
                )
                .with_hint(format!("current plan digest is {}", hex(&checked.digest))));
            }
            return Err(Diagnostic::new(
                "E0202",
                dest_span.or(span),
                format!("sink '{}' failed integrity/destination check", s.0),
            ));
        }
    }
    Ok(())
}
