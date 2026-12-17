#![forbid(unsafe_code)]

use crate::db::postgres::catalog::PgTableIdentity;
use crate::db::{quote_pg_table_ref, quote_sql_ident};
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::ir::Source;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PgSqlAdmissionPlan {
    CatalogProven,
    SqlCheck(String),
    NeedsFullScan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    DoubleColon,
    Neq,
    And,
    Or,
    Ident(String),
    QuotedIdent(String),
    StrLit(String),
    Other,
}

fn tokenize_pg_check(input: &str) -> Option<Vec<Tok>> {
    let bytes = input.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            b':' if bytes.get(i + 1) == Some(&b':') => {
                out.push(Tok::DoubleColon);
                i += 2;
            }
            b'<' if bytes.get(i + 1) == Some(&b'>') => {
                out.push(Tok::Neq);
                i += 2;
            }
            b'!' if bytes.get(i + 1) == Some(&b'=') => {
                out.push(Tok::Neq);
                i += 2;
            }
            b'\'' => {
                i += 1;
                let mut lit = String::new();
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'\'' {
                        if bytes.get(i + 1) == Some(&b'\'') {
                            lit.push('\'');
                            i += 2;
                        } else {
                            i += 1;
                            closed = true;
                            break;
                        }
                    } else {
                        let ch = input[i..].chars().next()?;
                        lit.push(ch);
                        i += ch.len_utf8();
                    }
                }
                if !closed {
                    return None;
                }
                out.push(Tok::StrLit(lit));
            }
            b'"' => {
                i += 1;
                let mut ident = String::new();
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'"' {
                        if bytes.get(i + 1) == Some(&b'"') {
                            ident.push('"');
                            i += 2;
                        } else {
                            i += 1;
                            closed = true;
                            break;
                        }
                    } else {
                        let ch = input[i..].chars().next()?;
                        ident.push(ch);
                        i += ch.len_utf8();
                    }
                }
                if !closed {
                    return None;
                }
                out.push(Tok::QuotedIdent(ident));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                i += 1;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
                {
                    i += 1;
                }
                let word = input[start..i].to_ascii_lowercase();
                match word.as_str() {
                    "and" => out.push(Tok::And),
                    "or" => out.push(Tok::Or),
                    _ => out.push(Tok::Ident(word)),
                }
            }
            _ => {
                out.push(Tok::Other);
                i += 1;
            }
        }
    }
    Some(out)
}

fn strip_outer_parens(mut slice: &[Tok]) -> Option<&[Tok]> {
    loop {
        if slice.len() < 2
            || slice.first() != Some(&Tok::LParen)
            || slice.last() != Some(&Tok::RParen)
        {
            return Some(slice);
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, tok) in slice.iter().enumerate() {
            match tok {
                Tok::LParen => depth += 1,
                Tok::RParen => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                    if depth == 0 && idx + 1 < slice.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        if wraps_all {
            slice = &slice[1..slice.len() - 1];
        } else {
            return Some(slice);
        }
    }
}

fn collect_top_level_and_conjuncts<'a>(slice: &'a [Tok], out: &mut Vec<&'a [Tok]>) -> bool {
    let Some(inner) = strip_outer_parens(slice) else {
        return false;
    };
    if inner.is_empty() {
        return false;
    }
    let mut depth = 0usize;
    let mut split_points = Vec::new();
    for (idx, tok) in inner.iter().enumerate() {
        match tok {
            Tok::LParen => depth += 1,
            Tok::RParen => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            Tok::Or if depth == 0 => return false,
            Tok::Ident(w)
                if depth == 0
                    && matches!(
                        w.as_str(),
                        "case" | "when" | "then" | "else" | "end" | "between"
                    ) =>
            {
                return false;
            }
            Tok::And if depth == 0 => split_points.push(idx),
            _ => {}
        }
    }
    if depth != 0 {
        return false;
    }
    if split_points.is_empty() {
        out.push(inner);
        return true;
    }
    let mut start = 0;
    for pt in split_points {
        if pt == start || !collect_top_level_and_conjuncts(&inner[start..pt], out) {
            return false;
        }
        start = pt + 1;
    }
    if start >= inner.len() {
        return false;
    }
    collect_top_level_and_conjuncts(&inner[start..], out)
}

fn is_float_type_cast(toks: &[Tok]) -> bool {
    match toks {
        [] => true,
        [Tok::DoubleColon, Tok::Ident(t)] => matches!(t.as_str(), "float8" | "float4" | "real"),
        [Tok::DoubleColon, Tok::Ident(a), Tok::Ident(b)] => a == "double" && b == "precision",
        _ => false,
    }
}

fn matches_col_expr(expr: &[Tok], col: &str) -> bool {
    let Some(inner) = strip_outer_parens(expr) else {
        return false;
    };
    let Some((first, rest)) = inner.split_first() else {
        return false;
    };
    let ident_ok = match first {
        Tok::QuotedIdent(q) => q == col,
        Tok::Ident(u) => u == col && col.bytes().all(|b| !b.is_ascii_uppercase()),
        _ => false,
    };
    ident_ok && is_float_type_cast(rest)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NonFiniteLit {
    Nan,
    PosInf,
    NegInf,
}

fn matches_nonfinite_lit(expr: &[Tok]) -> Option<NonFiniteLit> {
    let inner = strip_outer_parens(expr)?;
    let (Tok::StrLit(raw), rest) = inner.split_first()? else {
        return None;
    };
    if !is_float_type_cast(rest) {
        return None;
    }
    match raw.trim().to_ascii_lowercase().as_str() {
        "nan" => Some(NonFiniteLit::Nan),
        "infinity" | "+infinity" | "inf" | "+inf" => Some(NonFiniteLit::PosInf),
        "-infinity" | "-inf" => Some(NonFiniteLit::NegInf),
        _ => None,
    }
}

fn check_atom_proves_nonfinite(atom: &[Tok], col: &str) -> Option<NonFiniteLit> {
    let inner = strip_outer_parens(atom)?;
    let mut depth = 0usize;
    let mut neq_pos = None;
    for (idx, tok) in inner.iter().enumerate() {
        match tok {
            Tok::LParen => depth += 1,
            Tok::RParen => {
                depth = depth.checked_sub(1)?;
            }
            Tok::Neq if depth == 0 => {
                if neq_pos.is_some() {
                    return None;
                }
                neq_pos = Some(idx);
            }
            _ => {}
        }
    }
    let pos = neq_pos?;
    let lhs = &inner[..pos];
    let rhs = &inner[pos + 1..];
    if matches_col_expr(lhs, col) {
        matches_nonfinite_lit(rhs)
    } else if matches_col_expr(rhs, col) {
        matches_nonfinite_lit(lhs)
    } else {
        None
    }
}

fn single_check_proves_float_finite(def: &str, col: &str) -> bool {
    let Some(toks) = tokenize_pg_check(def) else {
        return false;
    };
    let Some((Tok::Ident(kw), rest)) = toks.split_first() else {
        return false;
    };
    if kw != "check" || rest.first() != Some(&Tok::LParen) || rest.last() != Some(&Tok::RParen) {
        return false;
    }
    let Some(body) = strip_outer_parens(rest) else {
        return false;
    };
    if body.len() == rest.len() {
        return false;
    }
    let mut conjuncts = Vec::new();
    if !collect_top_level_and_conjuncts(body, &mut conjuncts) {
        return false;
    }
    let mut has_nan = false;
    let mut has_pos_inf = false;
    let mut has_neg_inf = false;
    for atom in conjuncts {
        match check_atom_proves_nonfinite(atom, col) {
            Some(NonFiniteLit::Nan) => has_nan = true,
            Some(NonFiniteLit::PosInf) => has_pos_inf = true,
            Some(NonFiniteLit::NegInf) => has_neg_inf = true,
            None => {}
        }
    }
    has_nan && has_pos_inf && has_neg_inf
}

#[must_use]
pub fn pg_check_proves_float_finite(col: &str, checks: &BTreeSet<String>) -> bool {
    checks
        .iter()
        .any(|def| single_check_proves_float_finite(def, col))
}

pub fn plan_pg_sql_admission(
    table: &str,
    lock: &EntryLock,
    identity: &PgTableIdentity,
    source: &Source,
) -> Result<PgSqlAdmissionPlan, String> {
    for col in &source.columns {
        if col.predicate.is_some() {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
    }
    if !source.keys.is_empty() && identity.has_inherited_children {
        return Ok(PgSqlAdmissionPlan::NeedsFullScan);
    }
    for key in &source.keys {
        let raw_cols: BTreeSet<&str> = key
            .iter()
            .filter_map(|name| {
                source
                    .columns
                    .iter()
                    .find(|c| c.name == *name)
                    .map(|c| c.raw.as_str())
            })
            .collect();
        if raw_cols.len() != key.len() {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
        let covered = lock
            .keys
            .iter()
            .any(|lk| lk.iter().all(|c| raw_cols.contains(c.as_str())));
        if !covered {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        }
    }

    let mut bad_preds = Vec::new();
    for col in &source.columns {
        let Some(col_lock) = lock.col(&col.raw) else {
            return Ok(PgSqlAdmissionPlan::NeedsFullScan);
        };
        let q = quote_sql_ident(&col.raw)?;
        let domain_pred = match col_lock.native_type {
            NativeType::Bigint
            | NativeType::Integer
            | NativeType::Smallint
            | NativeType::Boolean
            | NativeType::Text
            | NativeType::TextSized(_)
            | NativeType::Bpchar
            | NativeType::BpcharSized(_)
            | NativeType::Uuid
            | NativeType::Bytea => None,
            NativeType::DurationUs => {
                if identity.interval_cols.contains(&col.raw) {
                    return Ok(PgSqlAdmissionPlan::NeedsFullScan);
                }
                None
            }
            NativeType::Double | NativeType::Real => {
                if pg_check_proves_float_finite(&col.raw, &identity.validated_checks) {
                    None
                } else {
                    Some(format!(
                        "({q} IS NOT NULL AND ({q}::float8 = 'NaN'::float8 OR {q}::float8 = 'Infinity'::float8 OR {q}::float8 = '-Infinity'::float8))"
                    ))
                }
            }
            NativeType::Numeric | NativeType::NumericSized { .. } => Some(format!(
                "(CASE WHEN {q} IS NULL THEN FALSE WHEN {q} = 'NaN'::numeric OR {q} = 'Infinity'::numeric OR {q} = '-Infinity'::numeric THEN TRUE ELSE {q} <> trunc({q}, 18) OR abs({q}) > 170141183460469231731.687303715884105727::numeric END)"
            )),
            NativeType::Date => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::date OR {q} = '-infinity'::date OR {q} < DATE '0001-01-01' OR {q} > DATE '9999-12-31'))"
            )),
            NativeType::Timestamptz | NativeType::TimestamptzSized(_) => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::timestamptz OR {q} = '-infinity'::timestamptz OR {q} < TIMESTAMPTZ '0001-01-01 00:00:00+00' OR {q} > TIMESTAMPTZ '9999-12-31 23:59:59.999999+00'))"
            )),
            NativeType::Timestamp | NativeType::TimestampSized(_) => Some(format!(
                "({q} IS NOT NULL AND ({q} = 'infinity'::timestamp OR {q} = '-infinity'::timestamp OR {q} < TIMESTAMP '0001-01-01 00:00:00' OR {q} > TIMESTAMP '9999-12-31 23:59:59.999999'))"
            )),
            NativeType::Blob => return Ok(PgSqlAdmissionPlan::NeedsFullScan),
        };
        if let Some(pred) = domain_pred {
            bad_preds.push(pred);
        }
    }

    if bad_preds.is_empty() {
        return Ok(PgSqlAdmissionPlan::CatalogProven);
    }
    let quoted_table = quote_pg_table_ref(table)?;
    Ok(PgSqlAdmissionPlan::SqlCheck(format!(
        "SELECT 1 FROM {quoted_table} WHERE {} LIMIT 1",
        bad_preds.join(" OR ")
    )))
}

#[cfg(test)]
mod tests {
    use super::pg_check_proves_float_finite;
    use std::collections::BTreeSet;

    fn set(items: &[&str]) -> BTreeSet<String> {
        items.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn pg_check_proves_float_finite_accepts_valid_and_rejects_bypasses() {
        assert!(pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (((x <> 'NaN'::double precision) AND (x <> 'Infinity'::double precision) AND (x <> '-Infinity'::double precision)))",
            ]),
        ));
        assert!(pg_check_proves_float_finite(
            "MixedCol",
            &set(&[
                "CHECK (((\"MixedCol\" <> 'NaN'::real) AND (\"MixedCol\" <> 'Infinity'::real) AND (\"MixedCol\" <> '-Infinity'::real)))",
            ]),
        ));
        assert!(pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (x > 0 AND x <> 'NaN'::float8 AND x <> 'Infinity'::float8 AND x <> '-Infinity'::float8)",
            ]),
        ));

        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (x_clean <> 'NaN'::float8 AND x_clean <> 'Infinity'::float8 AND x_clean <> '-Infinity'::float8)",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (x > 0 AND other <> 'NaN'::float8 AND other <> 'Infinity'::float8 AND other <> '-Infinity'::float8)",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (NOT (x <> 'NaN'::float8 AND x <> 'Infinity'::float8 AND x <> '-Infinity'::float8))",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK ((x <> 'NaN'::float8 AND x <> 'Infinity'::float8 AND x <> '-Infinity'::float8) IS NOT TRUE)",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (x <> 'NaN'::float8 AND x <> 'Infinity'::float8 AND x <> '-Infinity'::float8 OR flag)",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "MixedCol",
            &set(&[
                "CHECK (mixedcol <> 'NaN'::float8 AND mixedcol <> 'Infinity'::float8 AND mixedcol <> '-Infinity'::float8)",
            ]),
        ));
        assert!(!pg_check_proves_float_finite(
            "x",
            &set(&[
                "CHECK (CASE WHEN false THEN true AND x <> 'NaN'::float8 AND x <> 'Infinity'::float8 AND x <> '-Infinity'::float8 AND true ELSE true END)",
            ]),
        ));
    }
}
