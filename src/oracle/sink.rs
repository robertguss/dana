#![forbid(unsafe_code)]
use super::plan::*;
use crate::formats::csv_write::sanitize_formula_text;
use crate::ir::*;
use std::collections::BTreeSet;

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
