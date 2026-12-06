#![forbid(unsafe_code)]
use super::plan::*;
use crate::ir::*;
use std::collections::BTreeSet;

fn sanitize(s: &str, trust: Trust) -> String {
    let hazardous = s.starts_with(['\t', '\r', '\n'])
        || s.trim_start_matches(|c: char| c.is_whitespace() || c.is_control())
            .starts_with(['=', '+', '-', '@']);
    if trust == Trust::Untrusted || hazardous {
        format!("'{s}")
    } else {
        s.into()
    }
}
pub fn intent(i: usize, s: &Sink, rows: &Rows) -> Parsed<Intent> {
    let mut result = rows.clone();
    match &s.1.0 {
        Destination::DbUpsert(_, _, keys) => {
            let idx = indices(&s.1.1, keys)?;
            let mut seen = BTreeSet::new();
            if !rows.iter().all(|r| seen.insert(project(r, &idx))) {
                return Err(Code::Duplicate);
            }
        }
        Destination::File(_, _, true) => {
            for r in &mut result {
                for (f, v) in s.1.1.0.iter().zip(r) {
                    if let Payload::Text(x) = &mut v.1 {
                        *x = sanitize(x, f.2.1)
                    }
                }
            }
        }
        _ => (),
    }
    Ok(Intent(i, result))
}
