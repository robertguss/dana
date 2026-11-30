//! Self-healing quarantine sidecar format (`*.quarantine.jsonl`) and incremental `dana replay`.
//!
//! Sensitive columns are redacted (`"[REDACTED]"`) when persisting quarantine sidecars.
//! `dana replay` applies targeted column/row fixes and re-validates ONLY the quarantined rows
//! against the target schema without re-scanning already-clean records.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::core::syntax::ColSpec;
use crate::formats::csv::render_csv_cell;
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::oracle::value::{TableRow, TableVal, Val};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuarantineRecord {
    pub row_number: usize,
    pub reason: String,
    pub fields: BTreeMap<String, String>,
    pub redacted_cols: Vec<String>,
}

/// Write quarantined rows to a JSONL sidecar, redacting any sensitive column listed in `sensitive_cols`.
///
/// # Errors
/// Returns an error string on I/O failure.
pub fn write_quarantine_jsonl(
    path: &Path,
    records: &[QuarantineRecord],
    sensitive_cols: &[String],
) -> Result<(), String> {
    let mut out = String::new();
    for rec in records {
        let mut safe_fields = Vec::new();
        let mut redacted = rec.redacted_cols.clone();
        for (k, v) in &rec.fields {
            if sensitive_cols.iter().any(|s| s == k) {
                safe_fields.push((k.clone(), JsonValue::Str("[REDACTED]".to_string())));
                if !redacted.contains(k) {
                    redacted.push(k.clone());
                }
            } else {
                safe_fields.push((k.clone(), JsonValue::Str(v.clone())));
            }
        }
        redacted.sort();
        redacted.dedup();
        let obj = JsonValue::Object(vec![
            (
                "row_number".to_string(),
                JsonValue::Number(rec.row_number.to_string()),
            ),
            ("reason".to_string(), JsonValue::Str(rec.reason.clone())),
            ("fields".to_string(), JsonValue::Object(safe_fields)),
            (
                "redacted_cols".to_string(),
                JsonValue::Array(redacted.into_iter().map(JsonValue::Str).collect()),
            ),
        ]);
        out.push_str(&to_json_compact(&obj));
        out.push('\n');
    }
    fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))
}

/// Read quarantine records back from a `.quarantine.jsonl` sidecar.
///
/// # Errors
/// Returns an error string on I/O or JSON parse failure.
pub fn read_quarantine_jsonl(path: &Path) -> Result<Vec<QuarantineRecord>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json(trimmed)
            .map_err(|e| format!("{}:{}: invalid JSON: {e}", path.display(), idx + 1))?;
        let row_number = val
            .get("row_number")
            .and_then(JsonValue::as_i64)
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or(idx + 1);
        let reason = val
            .get("reason")
            .and_then(JsonValue::as_str)
            .unwrap_or("malformed")
            .to_string();
        let mut fields = BTreeMap::new();
        if let Some(JsonValue::Object(entries)) = val.get("fields") {
            for (k, v) in entries {
                let s = match v {
                    JsonValue::Str(s) => s.clone(),
                    JsonValue::Number(n) => n.clone(),
                    JsonValue::Bool(b) => b.to_string(),
                    JsonValue::Null => String::new(),
                    other => to_json_compact(other),
                };
                fields.insert(k.clone(), s);
            }
        }
        let mut redacted_cols = Vec::new();
        if let Some(JsonValue::Array(arr)) = val.get("redacted_cols") {
            for item in arr {
                if let Some(s) = item.as_str() {
                    redacted_cols.push(s.to_string());
                }
            }
        }
        out.push(QuarantineRecord {
            row_number,
            reason,
            fields,
            redacted_cols,
        });
    }
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct ReplayFix {
    pub row_number: Option<usize>,
    pub column: String,
    pub value: String,
}

#[derive(Clone, Debug)]
pub struct ReplayOutcome {
    pub healed: TableVal,
    pub remaining: Vec<QuarantineRecord>,
}

/// Apply `fixes` to `records` and re-parse ONLY the quarantined rows against `cols`, returning
/// `(healed_table, still_bad_records)`.
#[must_use]
pub fn replay_quarantine_records(
    records: &[QuarantineRecord],
    cols: &[ColSpec],
    fixes: &[ReplayFix],
) -> ReplayOutcome {
    let mut healed_rows = Vec::new();
    let mut remaining = Vec::new();

    for rec in records {
        let mut patched = rec.fields.clone();
        for fix in fixes {
            if fix.row_number.is_none() || fix.row_number == Some(rec.row_number) {
                patched.insert(fix.column.clone(), fix.value.clone());
            }
        }
        let mut cells = Vec::with_capacity(cols.len());
        let mut err: Option<String> = None;
        for c in cols {
            let raw = patched.get(&c.name).map_or("", String::as_str);
            match parse_cell_for_col(raw, &c.ty) {
                Ok(v) => cells.push(v),
                Err(msg) => {
                    err = Some(format!("column `{}`: {msg}", c.name));
                    break;
                }
            }
        }
        if let Some(reason) = err {
            remaining.push(QuarantineRecord {
                row_number: rec.row_number,
                reason,
                fields: patched,
                redacted_cols: rec.redacted_cols.clone(),
            });
        } else {
            healed_rows.push(TableRow {
                cells,
                group_meta: None,
            });
        }
    }

    ReplayOutcome {
        healed: TableVal {
            cols: cols.to_vec(),
            rows: healed_rows,
        },
        remaining,
    }
}

fn parse_cell_for_col(raw: &str, ty: &crate::core::syntax::ScalarTy) -> Result<Val, String> {
    use crate::core::bigint::BigInt;
    use crate::core::syntax::{Float64, ScalarTy};
    use crate::formats::time::{parse_decimal_bigint_strict, parse_iso_date, parse_iso_timestamp};

    let trimmed = raw.trim();
    if let ScalarTy::Option(inner) = ty {
        if trimmed.is_empty()
            || trimmed.eq_ignore_ascii_case("null")
            || trimmed.eq_ignore_ascii_case("none")
        {
            return Ok(Val::OptNone);
        }
        return parse_cell_for_col(trimmed, inner).map(|v| Val::OptSome(Box::new(v)));
    }
    match ty {
        ScalarTy::Int => trimmed
            .parse::<i64>()
            .map(|n| Val::Int(BigInt::from(n)))
            .map_err(|_| format!("invalid Int `{trimmed}`")),
        ScalarTy::Float => trimmed
            .parse::<f64>()
            .ok()
            .filter(|f| f.is_finite())
            .map(|f| Val::Float(Float64::from_f64(f)))
            .ok_or_else(|| format!("invalid Float `{trimmed}`")),
        ScalarTy::Decimal => parse_decimal_bigint_strict(trimmed)
            .map(Val::Decimal)
            .map_err(|_| format!("invalid Decimal `{trimmed}`")),
        ScalarTy::Bool => match trimmed.to_ascii_lowercase().as_str() {
            "true" | "1" | "yes" => Ok(Val::Bool(true)),
            "false" | "0" | "no" => Ok(Val::Bool(false)),
            _ => Err(format!("invalid Bool `{trimmed}`")),
        },
        ScalarTy::Date => parse_iso_date(trimmed)
            .map(|d| Val::Date(BigInt::from(d)))
            .map_err(|_| format!("invalid Date `{trimmed}`")),
        ScalarTy::Timestamp => parse_iso_timestamp(trimmed)
            .map(|ts| Val::Timestamp(BigInt::from(ts)))
            .map_err(|_| format!("invalid Timestamp `{trimmed}`")),
        ScalarTy::Text => Ok(Val::Text(raw.to_string())),
        _ => Ok(Val::Text(raw.to_string())),
    }
}

/// Render healed rows as CSV text.
#[must_use]
pub fn render_healed_csv(tv: &TableVal) -> String {
    let mut out = String::new();
    let hdr: Vec<&str> = tv.cols.iter().map(|c| c.name.as_str()).collect();
    out.push_str(&hdr.join(","));
    out.push('\n');
    for r in &tv.rows {
        let cells: Vec<String> = r.cells.iter().map(render_csv_cell).collect();
        out.push_str(&cells.join(","));
        out.push('\n');
    }
    out
}
