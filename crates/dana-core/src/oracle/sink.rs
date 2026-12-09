#![forbid(unsafe_code)]
use super::plan::*;
use crate::ir::*;
use std::collections::BTreeSet;

#[must_use]
pub fn sanitize_formula_cell(s: &str, trust: Trust) -> (String, bool) {
    let after_non_tab_cr = s.trim_start_matches(|c: char| {
        !matches!(c, '\t' | '\r' | '\n') && (c.is_whitespace() || c.is_control())
    });
    let hazardous = s.starts_with(['\t', '\r', '\n'])
        || after_non_tab_cr.starts_with(['\t', '\r', '\n'])
        || s.trim_start_matches(|c: char| c.is_whitespace() || c.is_control())
            .starts_with(['=', '+', '-', '@']);
    if trust == Trust::Untrusted || hazardous {
        (format!("'{s}"), true)
    } else {
        (s.to_owned(), false)
    }
}

#[must_use]
pub fn sanitize_formula_text(s: &str, trust: Trust) -> String {
    sanitize_formula_cell(s, trust).0
}

pub fn intent(i: usize, s: &Sink, rows: &Rows) -> Parsed<Intent> {
    let mut result = rows.clone();
    match &s.ty.0 {
        Destination::DbUpsert(_, _, keys) => {
            let idx = indices(&s.ty.1, keys)?;
            let mut seen = BTreeSet::new();
            if !rows.iter().all(|r| seen.insert(project(r, &idx))) {
                return Err(Code::Duplicate);
            }
        }
        Destination::File(_, _, true) => {
            for r in &mut result {
                for (f, v) in s.ty.1.fields.iter().zip(r) {
                    if let Payload::Text(x) = &mut v.1 {
                        *x = sanitize_formula_text(x, f.label.trust)
                    }
                }
            }
        }
        _ => (),
    }
    Ok(Intent(i, result))
}
