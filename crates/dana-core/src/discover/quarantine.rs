#![forbid(unsafe_code)]

use super::string_array;
use crate::frontend::{CheckedUnit, json::Json};
use crate::host::lock_fmt::format_dana_string;
use crate::ir::integrity::residual_outcome;
use crate::ir::{Adapter, Base, Column, Expr, Payload, Record, Source, Term, Value, hex};
use crate::oracle::{admission::admit, scalar::display, scalar::eval_expr};
use std::collections::BTreeSet;
use std::fmt::Write as _;

pub fn quarantine_stub(unit: &CheckedUnit, source_filter: Option<&str>) -> Result<Json, String> {
    let sources: Vec<&Source> = if let Some(name) = source_filter {
        let Some(src) = unit.program.sources.iter().find(|s| s.name == name) else {
            return Err(format!("unknown source '{name}'"));
        };
        vec![src]
    } else {
        unit.program.sources.iter().collect()
    };

    let res_out = residual_outcome(&unit.program, Some(&unit.context));
    let mut used_names: BTreeSet<String> = unit
        .program
        .sources
        .iter()
        .map(|s| s.name.clone())
        .chain(unit.program.sinks.iter().map(|s| s.name.clone()))
        .collect();

    let mut entries = Vec::with_capacity(sources.len());
    for src in sources {
        entries.push(build_source_stub(src, &res_out, &mut used_names));
    }

    Ok(Json::Object(vec![
        ("digest".into(), Json::String(hex(&unit.digest))),
        ("sources".into(), Json::Array(entries)),
    ]))
}

pub fn quarantine_stub_json(
    unit: &CheckedUnit,
    source_filter: Option<&str>,
) -> Result<String, String> {
    Ok(quarantine_stub(unit, source_filter)?.to_json_string())
}

fn build_source_stub(
    src: &Source,
    res_out: &crate::ir::Label,
    used_names: &mut BTreeSet<String>,
) -> Json {
    let (adapter_kind, target_desc, is_file) = match &src.ty.0 {
        Adapter::File(path, _) => ("file", path.clone(), true),
        Adapter::Db(conn, table) => ("db", format!("{conn}.{table}"), false),
    };

    let valid_row = synthesize_valid_row(src, 0);
    let mut rows = vec![valid_row.clone()];
    let mut has_violation_row = false;
    let mut violation_sample: Option<Vec<Value>> = None;

    if let Some(bad_row) = synthesize_violation_row(src, &valid_row) {
        if is_file {
            rows.push(bad_row);
            has_violation_row = true;
        } else {
            violation_sample = Some(bad_row);
        }
    }

    let headers: Vec<&str> = src.columns.iter().map(|c| c.name.as_str()).collect();
    let fake_kw = if is_file { "fake_file" } else { "fake_db" };
    let fixture_dana = render_fake_block(fake_kw, &src.name, &headers, &rows);

    let (required_allows, handler_dana, expected_bad_dana, policy_snippet) = if let Some(bad_ty) =
        &src.ty.2
    {
        let allows = bad_ty.all().join(res_out).tags;
        let pipe_name = fresh_name(&format!("{}_quarantine", src.name), used_names);
        let sink_name = fresh_name(&format!("{}_quarantine_out", src.name), used_names);
        let out_path = format!("{}_quarantine.csv", src.name);
        let allows_str = allows.join(", ");
        let handler = format!(
            "pipeline {pipe_name} = {}.bad |> select(.line, .column, .error_kind)\n\
                 sink {sink_name} = file({}, private: true, sanitize_formulas: true, allows: [{allows_str}]) from {pipe_name}\n",
            src.name,
            format_dana_string(&out_path),
        );
        let expected_bad = compute_expected_bad_assert(src, &rows);
        let pol = format!(
            "allow write file {} [{allows_str}]\nallow export file {} [{allows_str}]\n",
            format_dana_string(&out_path),
            format_dana_string(&out_path),
        );
        (
            allows,
            Json::String(handler),
            expected_bad,
            Json::String(pol),
        )
    } else {
        (Vec::new(), Json::Null, Json::Null, Json::Null)
    };

    let mut obj = vec![
        ("source".into(), Json::String(src.name.clone())),
        ("adapter".into(), Json::String(adapter_kind.into())),
        ("target".into(), Json::String(target_desc)),
        ("has_quarantine_arm".into(), Json::Bool(src.ty.2.is_some())),
        (
            "includes_constraint_violation".into(),
            Json::Bool(has_violation_row),
        ),
        ("required_allows".into(), string_array(&required_allows)),
        ("fixture_dana".into(), Json::String(fixture_dana)),
        ("quarantine_handler_dana".into(), handler_dana),
        ("expected_bad_assert_dana".into(), expected_bad_dana),
        ("policy_snippet".into(), policy_snippet),
    ];
    if let Some(viol) = violation_sample {
        let viol_table = render_table_literal(&headers, &[viol]);
        obj.push((
            "db_constraint_violation_sample".into(),
            Json::String(viol_table),
        ));
    }
    Json::Object(obj)
}

fn compute_expected_bad_assert(src: &Source, rows: &[Vec<Value>]) -> Json {
    let records = rows.iter().cloned().map(Record::Row);
    let Ok([_, bad_rows]) = admit(src, records) else {
        return Json::Null;
    };
    let table_lit = render_table_literal(&["line", "column", "error_kind"], &bad_rows);
    Json::String(format!("assert table({}.bad) == {table_lit}", src.name))
}

fn fresh_name(base: &str, used: &mut BTreeSet<String>) -> String {
    if used.insert(base.to_owned()) {
        return base.to_owned();
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{base}_{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

fn synthesize_valid_row(src: &Source, row_idx: usize) -> Vec<Value> {
    let mut row: Vec<Value> = src
        .columns
        .iter()
        .map(|col| default_valid_value(col, row_idx))
        .collect();
    for (ci, col) in src.columns.iter().enumerate() {
        let Some(pred) = &col.predicate else {
            continue;
        };
        if predicate_passes(src, pred, &row) {
            continue;
        }
        let candidates = candidate_values(col, Some(pred), row_idx);
        for cand in candidates {
            row[ci] = cand;
            if predicate_passes(src, pred, &row) {
                break;
            }
        }
    }
    row
}

fn synthesize_violation_row(src: &Source, valid_row: &[Value]) -> Option<Vec<Value>> {
    for (ci, col) in src.columns.iter().enumerate() {
        let Some(pred) = &col.predicate else {
            continue;
        };
        let mut bad_row = valid_row.to_vec();
        bump_key_columns(src, &mut bad_row, ci);
        let candidates = violation_candidates(col, pred);
        for cand in candidates {
            bad_row[ci] = cand;
            if predicate_is_false(src, pred, &bad_row) {
                return Some(bad_row);
            }
        }
    }
    None
}

fn bump_key_columns(src: &Source, row: &mut [Value], skip_idx: usize) {
    let mut key_cols = BTreeSet::new();
    for key in &src.keys {
        for col_name in key {
            if let Some(pos) = src.columns.iter().position(|c| c.name == *col_name) {
                key_cols.insert(pos);
            }
        }
    }
    for ci in key_cols {
        if ci != skip_idx {
            row[ci] = default_valid_value(&src.columns[ci], 1);
        }
    }
}

fn predicate_passes(src: &Source, pred: &Expr, row: &[Value]) -> bool {
    eval_expr(pred, &src.ty.1.fields, row).is_ok_and(|v| v.1 == Payload::Bool(true))
}

fn predicate_is_false(src: &Source, pred: &Expr, row: &[Value]) -> bool {
    eval_expr(pred, &src.ty.1.fields, row).is_ok_and(|v| v.1 == Payload::Bool(false))
}

fn default_valid_value(col: &Column, row_idx: usize) -> Value {
    let n = (row_idx as i64) + 1;
    let payload = match col.ty.base {
        Base::Int => Payload::Int(n),
        Base::Decimal => Payload::Decimal((n as i128) * 10 * crate::oracle::scalar::SCALE),
        Base::Float => Payload::Float((n as f64 + 0.5).to_bits()),
        Base::Bool => Payload::Bool(row_idx.is_multiple_of(2)),
        Base::Text => Payload::Text(format!("sample_{n}")),
        Base::Bytes => Payload::Bytes(vec![0, n as u8]),
        Base::Date => Payload::Date(20_454 + (row_idx as i32)),
        Base::Timestamp => Payload::Timestamp(1_767_225_600_000_000 + n * 1_000_000),
        Base::Duration => Payload::Duration(n * 1_000_000),
    };
    Value(col.ty, payload)
}

fn candidate_values(col: &Column, pred: Option<&Expr>, row_idx: usize) -> Vec<Value> {
    let mut vals = vec![default_valid_value(col, row_idx)];
    let lits = pred.map(collect_literals).unwrap_or_default();
    match col.ty.base {
        Base::Int => {
            for p in &lits {
                if let Payload::Int(k) = p {
                    vals.push(Value(col.ty, Payload::Int(*k)));
                    if let Some(up) = k.checked_add(1) {
                        vals.push(Value(col.ty, Payload::Int(up)));
                    }
                    if let Some(dn) = k.checked_sub(1) {
                        vals.push(Value(col.ty, Payload::Int(dn)));
                    }
                }
            }
            for k in [0, 1, 10, 100, -1, -10] {
                vals.push(Value(col.ty, Payload::Int(k)));
            }
        }
        Base::Decimal => {
            let s = crate::oracle::scalar::SCALE;
            for p in &lits {
                if let Payload::Decimal(d) = p {
                    vals.push(Value(col.ty, Payload::Decimal(*d)));
                    if let Some(up) = d.checked_add(s) {
                        vals.push(Value(col.ty, Payload::Decimal(up)));
                    }
                    if let Some(dn) = d.checked_sub(s) {
                        vals.push(Value(col.ty, Payload::Decimal(dn)));
                    }
                }
            }
            for d in [0, s, 10 * s, 100 * s, -s] {
                vals.push(Value(col.ty, Payload::Decimal(d)));
            }
        }
        Base::Float => {
            for p in &lits {
                if let Payload::Float(bits) = p {
                    let f = f64::from_bits(*bits);
                    vals.push(Value(col.ty, Payload::Float(*bits)));
                    for delta in [1.0, -1.0] {
                        let cand = f + delta;
                        if cand.is_finite() {
                            let norm = if cand == 0.0 { 0 } else { cand.to_bits() };
                            vals.push(Value(col.ty, Payload::Float(norm)));
                        }
                    }
                }
            }
            for f in [0.0f64, 1.0, 10.0, -1.0] {
                vals.push(Value(col.ty, Payload::Float(f.to_bits())));
            }
        }
        Base::Bool => {
            vals.push(Value(col.ty, Payload::Bool(true)));
            vals.push(Value(col.ty, Payload::Bool(false)));
        }
        Base::Text => {
            for p in &lits {
                if let Payload::Text(t) = p {
                    vals.push(Value(col.ty, Payload::Text(t.clone())));
                    if t == "@" {
                        vals.push(Value(
                            col.ty,
                            Payload::Text(format!("sample_{}@example.test", row_idx + 1)),
                        ));
                    } else if !t.is_empty() {
                        vals.push(Value(col.ty, Payload::Text(format!("sample_{t}_ok"))));
                    }
                }
            }
            for t in ["sample_1", "valid_token", "sample@example.test", "a", ""] {
                vals.push(Value(col.ty, Payload::Text(t.to_owned())));
            }
        }
        Base::Bytes => {
            vals.push(Value(col.ty, Payload::Bytes(vec![])));
            vals.push(Value(col.ty, Payload::Bytes(vec![0x01, 0x02])));
        }
        Base::Date => {
            for p in &lits {
                if let Payload::Date(d) = p {
                    vals.push(Value(col.ty, Payload::Date(*d)));
                    vals.push(Value(col.ty, Payload::Date(*d + 1)));
                    vals.push(Value(col.ty, Payload::Date(*d - 1)));
                }
            }
            vals.push(Value(col.ty, Payload::Date(0)));
        }
        Base::Timestamp => {
            for p in &lits {
                if let Payload::Timestamp(t) = p {
                    vals.push(Value(col.ty, Payload::Timestamp(*t)));
                    vals.push(Value(col.ty, Payload::Timestamp(*t + 1_000_000)));
                    vals.push(Value(col.ty, Payload::Timestamp(*t - 1_000_000)));
                }
            }
            vals.push(Value(col.ty, Payload::Timestamp(0)));
        }
        Base::Duration => {
            for p in &lits {
                if let Payload::Duration(t) = p {
                    vals.push(Value(col.ty, Payload::Duration(*t)));
                    vals.push(Value(col.ty, Payload::Duration(*t + 1_000_000)));
                    vals.push(Value(col.ty, Payload::Duration(*t - 1_000_000)));
                }
            }
            vals.push(Value(col.ty, Payload::Duration(0)));
            vals.push(Value(col.ty, Payload::Duration(-1_000_000)));
        }
    }
    if col.ty.nullable {
        vals.push(Value(col.ty, Payload::None));
    }
    vals.retain(Value::valid);
    vals
}

fn violation_candidates(col: &Column, pred: &Expr) -> Vec<Value> {
    let mut vals = Vec::new();
    match col.ty.base {
        Base::Int => {
            vals.push(Value(col.ty, Payload::Int(-1)));
            vals.push(Value(col.ty, Payload::Int(0)));
        }
        Base::Decimal => {
            vals.push(Value(
                col.ty,
                Payload::Decimal(-crate::oracle::scalar::SCALE),
            ));
            vals.push(Value(col.ty, Payload::Decimal(0)));
        }
        Base::Float => {
            vals.push(Value(col.ty, Payload::Float((-1.0f64).to_bits())));
            vals.push(Value(col.ty, Payload::Float(0)));
        }
        Base::Bool => {
            vals.push(Value(col.ty, Payload::Bool(false)));
            vals.push(Value(col.ty, Payload::Bool(true)));
        }
        Base::Text => {
            vals.push(Value(col.ty, Payload::Text("invalid_sample".to_owned())));
            vals.push(Value(col.ty, Payload::Text(String::new())));
        }
        Base::Bytes => {
            vals.push(Value(col.ty, Payload::Bytes(Vec::new())));
        }
        Base::Date => {
            vals.push(Value(col.ty, Payload::Date(0)));
        }
        Base::Timestamp => {
            vals.push(Value(col.ty, Payload::Timestamp(0)));
        }
        Base::Duration => {
            vals.push(Value(col.ty, Payload::Duration(-1_000_000)));
        }
    }
    vals.extend(candidate_values(col, Some(pred), 2));
    vals.retain(Value::valid);
    vals
}

fn collect_literals(expr: &Expr) -> Vec<Payload> {
    let mut out = Vec::new();
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.term {
            Term::Lit(v) => out.push(v.1.clone()),
            Term::Field(_) => {}
            Term::Un(_, x) | Term::Bucket(x, _) | Term::Round(x, _) => stack.push(x),
            Term::Bin(_, a, b) => {
                stack.push(b);
                stack.push(a);
            }
            Term::If(c, a, b) | Term::Ter(_, c, a, b) => {
                stack.push(b);
                stack.push(a);
                stack.push(c);
            }
            Term::Interpolate(_, parts) => {
                for (x, _) in parts {
                    stack.push(x);
                }
            }
        }
    }
    out
}

fn render_fake_block(
    fake_kw: &str,
    source_name: &str,
    headers: &[&str],
    rows: &[Vec<Value>],
) -> String {
    let tbl = render_table_literal(headers, rows);
    format!("{fake_kw}({source_name}, {tbl})")
}

fn render_table_literal(headers: &[&str], rows: &[Vec<Value>]) -> String {
    let mut out = String::new();
    out.push_str("table {\n");
    let _ = writeln!(out, "  | {} |", headers.join(" | "));
    let dashes: Vec<&str> = headers.iter().map(|_| "---").collect();
    let _ = writeln!(out, "  | {} |", dashes.join(" | "));
    for row in rows {
        let cells: Vec<String> = row.iter().map(format_dana_value).collect();
        let _ = writeln!(out, "  | {} |", cells.join(" | "));
    }
    out.push('}');
    out
}

fn format_dana_value(v: &Value) -> String {
    match &v.1 {
        Payload::None => "none".to_owned(),
        Payload::Text(s) => format_dana_string(s),
        Payload::Float(bits) => {
            let f = f64::from_bits(*bits);
            if f == 0.0 {
                "0.0f".to_owned()
            } else {
                display(&v.1)
            }
        }
        _ => display(&v.1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::check_source;
    use crate::host::{lock::parse_lock, policy::parse_policy};

    #[test]
    fn generates_valid_and_violating_rows_and_compiling_quarantine_handler() -> Result<(), String> {
        let src = r#"
schema Pay {
  id: Int [pii]
  email: Text [pii, untrusted] where .email.contains("@")
  amount: Decimal [financial] where .amount >= 0.00
  key(.id)
}
source wages = file("pay.csv") as Pay
pipeline clean = wages.ok
sink out = file("out.csv", private: true, sanitize_formulas: true, allows: [pii, financial]) from clean
"#;
        let lock = parse_lock(
            b"file \"pay.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  email: text [pii, untrusted]\n  amount: numeric [financial]\n  key(.id)\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let policy = parse_policy(
            b"allow read file \"pay.csv\" [pii, financial]\n\
              allow write file \"out.csv\" [pii, financial]\n\
              allow export file \"out.csv\" [pii, financial]\n\
              allow write file \"wages_quarantine.csv\" [pii, financial]\n\
              allow export file \"wages_quarantine.csv\" [pii, financial]\n",
        )
        .map_err(|e| e.to_string())?;

        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(src)))?;
        let json = quarantine_stub(&unit, Some("wages"))?;
        let Some(Json::Array(sources)) = json.obj_get("sources") else {
            return Err("missing sources".into());
        };
        assert_eq!(sources.len(), 1);
        let entry = &sources[0];
        let Some(Json::String(handler)) = entry.obj_get("quarantine_handler_dana") else {
            return Err("missing quarantine_handler_dana".into());
        };
        let Some(Json::String(fixture)) = entry.obj_get("fixture_dana") else {
            return Err("missing fixture_dana".into());
        };
        let Some(Json::String(bad_assert)) = entry.obj_get("expected_bad_assert_dana") else {
            return Err("missing expected_bad_assert_dana".into());
        };
        assert!(handler.contains("private: true"));
        assert!(handler.contains("sanitize_formulas: true"));
        assert!(bad_assert.contains("\"constraint\""));

        let combined = format!(
            "{src}\n{handler}\ntest \"generated stub\" {{\n  {fixture}\n  {bad_assert}\n}}\n"
        );
        check_source(combined.as_bytes(), &policy, Some(&lock))
            .map_err(|d| d.render(Some(&combined)))?;
        Ok(())
    }
}
