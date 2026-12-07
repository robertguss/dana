#![forbid(unsafe_code)]

use crate::formats::{
    format_date_iso, format_decimal_canonical, format_duration_iso, format_float_canonical,
    format_timestamp_iso,
};
use crate::ir::{Field, Trust, hex};
use crate::vm::batch::{Column, ColumnBatch, ColumnData};
use std::fmt::Write as _;
use std::io::{self, Write};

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

pub fn push_csv_quoted(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        if ch == '"' {
            out.push('"');
        }
        out.push(ch);
    }
    out.push('"');
}

pub fn push_csv_field(out: &mut String, text: &str, delimiter: u8, force_quote_empty: bool) {
    let needs_quote = (force_quote_empty && text.is_empty())
        || text
            .bytes()
            .any(|b| b == delimiter || b == b'"' || b == b'\n' || b == b'\r');
    if needs_quote {
        push_csv_quoted(out, text);
    } else {
        out.push_str(text);
    }
}

pub fn write_csv_header<W: Write>(
    writer: &mut W,
    fields: &[Field],
    delimiter: u8,
) -> io::Result<()> {
    let delim = delimiter as char;
    let mut line = String::with_capacity(fields.len() * 16);
    for (i, f) in fields.iter().enumerate() {
        if i > 0 {
            line.push(delim);
        }
        push_csv_field(&mut line, &f.name, delimiter, true);
    }
    line.push('\n');
    writer.write_all(line.as_bytes())
}

pub fn write_csv_batch<W: Write>(
    writer: &mut W,
    fields: &[Field],
    batch: &ColumnBatch,
    delimiter: u8,
    sanitize_formulas: bool,
) -> io::Result<()> {
    let delim = delimiter as char;
    let mut line = String::with_capacity(256);
    for row in 0..batch.len {
        line.clear();
        for (ci, (col, field)) in batch.cols.iter().zip(fields).enumerate() {
            if ci > 0 {
                line.push(delim);
            }
            push_col_cell(
                &mut line,
                col,
                row,
                field.label.trust,
                delimiter,
                sanitize_formulas,
            );
        }
        line.push('\n');
        writer.write_all(line.as_bytes())?;
    }
    Ok(())
}

fn push_col_cell(
    out: &mut String,
    col: &Column,
    row: usize,
    trust: Trust,
    delimiter: u8,
    sanitize_formulas: bool,
) {
    if !col.is_valid(row) {
        return;
    }
    match &col.data {
        ColumnData::Int(v) => {
            let _ = write!(out, "{}", v[row]);
        }
        ColumnData::Decimal(v) => {
            out.push_str(&format_decimal_canonical(v[row]));
        }
        ColumnData::Float(v) => {
            out.push_str(&format_float_canonical(v[row]));
        }
        ColumnData::Bool(v) => {
            out.push_str(if v[row] != 0 { "true" } else { "false" });
        }
        ColumnData::Text { .. } => {
            if let Some(s) = col.data.text_at(row) {
                if sanitize_formulas {
                    let (san, prefixed) = sanitize_formula_cell(s, trust);
                    if prefixed {
                        push_csv_quoted(out, &san);
                    } else {
                        push_csv_field(out, &san, delimiter, true);
                    }
                } else {
                    push_csv_field(out, s, delimiter, true);
                }
            }
        }
        ColumnData::Bytes { .. } => {
            if let Some(bs) = col.data.bytes_at(row) {
                let h = hex(bs);
                push_csv_field(out, &h, delimiter, true);
            }
        }
        ColumnData::Date(v) => {
            out.push_str(&format_date_iso(v[row]));
        }
        ColumnData::Timestamp(v) => {
            out.push_str(&format_timestamp_iso(v[row]));
        }
        ColumnData::Duration(v) => {
            out.push_str(&format_duration_iso(v[row]));
        }
    }
}
