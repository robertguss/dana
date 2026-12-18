#![forbid(unsafe_code)]

use crate::formats::{
    AdmissionState, RowOutcome, StreamSinks, format_date_iso, format_decimal_canonical,
    format_duration_iso, format_float_canonical, format_timestamp_iso, source_extra_columns,
};
use crate::vm::batch::{Column, ColumnBatch, ColumnData};
use crate::vm::budget::VmMemoryBudget;
use crate::vm::stream::IntoPushFlow;
use dana_core::frontend::json::{self, Json};
use dana_core::ir::{ExtraColumns, Field, Payload, Source, hex};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::{self, BufRead, BufReader, Read, Write};

const MAX_JSON_DEPTH: usize = 48;
const MAX_JSON_RECORD_BYTES: usize = 32 * 1024 * 1024;

fn read_bounded_jsonl_line<R: BufRead>(
    br: &mut R,
    out: &mut Vec<u8>,
    max_bytes: usize,
) -> Result<usize, String> {
    let mut total = 0usize;
    loop {
        let buf = br.fill_buf().map_err(|e| e.to_string())?;
        if buf.is_empty() {
            return Ok(total);
        }
        if let Some(nl_pos) = buf.iter().position(|&b| b == b'\n') {
            let take = nl_pos + 1;
            if total.saturating_add(take) > max_bytes {
                return Err("JSONL record exceeds maximum size".into());
            }
            out.extend_from_slice(&buf[..take]);
            br.consume(take);
            return Ok(total + take);
        }
        let len = buf.len();
        if total.saturating_add(len) > max_bytes {
            return Err("JSONL record exceeds maximum size".into());
        }
        out.extend_from_slice(buf);
        br.consume(len);
        total += len;
    }
}

pub fn stream_jsonl_source<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    batch_size: usize,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    stream_jsonl_source_budgeted(reader, source, batch_size, None, sinks)
}

pub fn stream_jsonl_source_budgeted<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    batch_size: usize,
    budget: Option<&VmMemoryBudget>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let mut br = BufReader::with_capacity(64 * 1024, reader);
    let mut admit = AdmissionState::new(source, sinks.collect_ok, sinks.collect_bad, batch_size);
    if let Some(b) = budget {
        admit = admit.with_budget(b);
    }
    let expected_raw: BTreeSet<&str> = source.columns.iter().map(|c| c.raw.as_str()).collect();
    let mut payloads = vec![Payload::None; source.columns.len()];
    let mut line_buf = Vec::with_capacity(512);
    let mut rec_line = 0usize;

    loop {
        line_buf.clear();
        let n = read_bounded_jsonl_line(&mut br, &mut line_buf, MAX_JSON_RECORD_BYTES)?;
        if n == 0 {
            break;
        }
        let line_str = std::str::from_utf8(&line_buf)
            .map_err(|e| format!("invalid UTF-8 in JSONL line {}: {e}", rec_line + 1))?;
        let trimmed = line_str.trim_end_matches(['\r', '\n']);
        if trimmed.trim().is_empty() {
            return Err(format!(
                "blank line at JSONL record {} violates one-object-per-line framing",
                rec_line + 1
            ));
        }
        rec_line += 1;
        let val = json::parse(trimmed)
            .map_err(|msg| format!("invalid JSON at line {rec_line}: {msg}"))?;
        if process_json_record(
            rec_line,
            &val,
            source,
            &expected_raw,
            &mut payloads,
            &mut admit,
            sinks,
        )? == RowOutcome::Done
        {
            return Ok(());
        }
    }

    admit.finish(sinks.on_ok, sinks.on_bad)
}

pub fn stream_json_array_source<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    batch_size: usize,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    stream_json_array_source_budgeted(reader, source, batch_size, None, sinks)
}

pub fn stream_json_array_source_budgeted<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    batch_size: usize,
    budget: Option<&VmMemoryBudget>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let mut scanner = JsonStreamScanner::new(BufReader::with_capacity(64 * 1024, reader));
    scanner.skip_ws()?;
    if scanner.next_byte()? != Some(b'[') {
        return Err("JSON file source must be a top-level JSON array".into());
    }
    scanner.skip_ws()?;

    let mut admit = AdmissionState::new(source, sinks.collect_ok, sinks.collect_bad, batch_size);
    if let Some(b) = budget {
        admit = admit.with_budget(b);
    }
    let expected_raw: BTreeSet<&str> = source.columns.iter().map(|c| c.raw.as_str()).collect();
    let mut payloads = vec![Payload::None; source.columns.len()];

    if scanner.peek_byte()? == Some(b']') {
        let _ = scanner.next_byte()?;
        scanner.skip_ws()?;
        if scanner.next_byte()?.is_some() {
            return Err("trailing tokens after JSON array".into());
        }
        return admit.finish(sinks.on_ok, sinks.on_bad);
    }

    let mut elem_buf = String::with_capacity(512);
    let mut rec_line = 0usize;
    loop {
        rec_line += 1;
        elem_buf.clear();
        scanner.read_next_element(&mut elem_buf)?;
        let val = json::parse(&elem_buf)
            .map_err(|msg| format!("invalid JSON element {rec_line}: {msg}"))?;
        if process_json_record(
            rec_line,
            &val,
            source,
            &expected_raw,
            &mut payloads,
            &mut admit,
            sinks,
        )? == RowOutcome::Done
        {
            return Ok(());
        }
        scanner.skip_ws()?;
        match scanner.next_byte()? {
            Some(b',') => scanner.skip_ws()?,
            Some(b']') => break,
            _ => return Err("expected ',' or ']' in JSON array".into()),
        }
    }
    scanner.skip_ws()?;
    if scanner.next_byte()?.is_some() {
        return Err("trailing tokens after JSON array".into());
    }
    admit.finish(sinks.on_ok, sinks.on_bad)
}

pub(crate) fn process_json_record<FOk, FBad, ROk>(
    rec_line: usize,
    val: &Json,
    source: &Source,
    expected_raw: &BTreeSet<&str>,
    payloads: &mut [Payload],
    admit: &mut AdmissionState<'_>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<RowOutcome, String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let Json::Object(pairs) = val else {
        admit.push_shape_error(rec_line, sinks.on_bad)?;
        return Ok(RowOutcome::Bad);
    };
    let actual_keys: BTreeSet<&str> = pairs.iter().map(|(k, _)| k.as_str()).collect();
    let has_extra = !actual_keys.is_subset(expected_raw);
    let has_missing = !expected_raw.is_subset(&actual_keys);
    if has_extra {
        match source_extra_columns(source) {
            ExtraColumns::Reject => {
                return Err(format!("unexpected extra column in JSON record {rec_line}"));
            }
            ExtraColumns::Quarantine => {
                admit.push_shape_error(rec_line, sinks.on_bad)?;
                return Ok(RowOutcome::Bad);
            }
            ExtraColumns::Ignore => {}
        }
    }
    if has_missing {
        admit.push_shape_error(rec_line, sinks.on_bad)?;
        return Ok(RowOutcome::Bad);
    }
    for (ci, col) in source.columns.iter().enumerate() {
        let Some((_, jv)) = pairs.iter().find(|(k, _)| *k == col.raw) else {
            admit.push_decode_error(rec_line, &col.name, sinks.on_bad)?;
            return Ok(RowOutcome::Bad);
        };
        match json::decode_scalar(jv, col.ty) {
            Ok(v) => payloads[ci] = v.1,
            Err(_) => {
                admit.push_decode_error(rec_line, &col.name, sinks.on_bad)?;
                return Ok(RowOutcome::Bad);
            }
        }
    }
    admit.admit_decoded_row(rec_line, payloads, sinks.on_ok, sinks.on_bad)
}

struct JsonStreamScanner<R: BufRead> {
    reader: R,
    peeked: Option<u8>,
}

impl<R: BufRead> JsonStreamScanner<R> {
    fn new(reader: R) -> Self {
        Self {
            reader,
            peeked: None,
        }
    }

    fn peek_byte(&mut self) -> Result<Option<u8>, String> {
        if let Some(b) = self.peeked {
            return Ok(Some(b));
        }
        let buf = self.reader.fill_buf().map_err(|e| e.to_string())?;
        Ok(buf.first().copied())
    }

    fn next_byte(&mut self) -> Result<Option<u8>, String> {
        if let Some(b) = self.peeked.take() {
            return Ok(Some(b));
        }
        let buf = self.reader.fill_buf().map_err(|e| e.to_string())?;
        if buf.is_empty() {
            return Ok(None);
        }
        let b = buf[0];
        self.reader.consume(1);
        Ok(Some(b))
    }

    fn skip_ws(&mut self) -> Result<(), String> {
        while let Some(b) = self.peek_byte()? {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                let _ = self.next_byte()?;
            } else {
                break;
            }
        }
        Ok(())
    }

    fn read_next_element(&mut self, out: &mut String) -> Result<(), String> {
        self.skip_ws()?;
        let mut raw = Vec::new();
        let mut depth = 0usize;
        let mut in_str = false;
        let mut escape = false;
        while let Some(b) = self.next_byte()? {
            if raw.len() >= MAX_JSON_RECORD_BYTES {
                return Err("JSON array element exceeds maximum size".into());
            }
            raw.push(b);
            if in_str {
                if escape {
                    escape = false;
                } else if b == b'\\' {
                    escape = true;
                } else if b == b'"' {
                    in_str = false;
                }
                if depth == 0 && !in_str {
                    break;
                }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'{' | b'[' => {
                    depth += 1;
                    if depth > MAX_JSON_DEPTH {
                        return Err("JSON nesting exceeds maximum depth".into());
                    }
                }
                b'}' | b']' => {
                    if depth == 0 {
                        return Err("unexpected closing delimiter in JSON array".into());
                    }
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ if depth == 0 => {
                    if matches!(b, b',' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
                        raw.pop();
                        self.peeked = Some(b);
                        break;
                    }
                }
                _ => {}
            }
            if depth == 0 && !in_str && raw.len() == 1 && !b.is_ascii_alphanumeric() && b != b'-' {
                break;
            }
            if depth == 0 && !in_str {
                while let Some(nb) = self.peek_byte()? {
                    if matches!(nb, b',' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
                        break;
                    }
                    if raw.len() >= MAX_JSON_RECORD_BYTES {
                        return Err("JSON array element exceeds maximum size".into());
                    }
                    raw.push(nb);
                    let _ = self.next_byte()?;
                }
                break;
            }
        }
        if raw.is_empty() || in_str || depth != 0 {
            return Err("unexpected end of JSON array element".into());
        }
        let s = std::str::from_utf8(&raw).map_err(|e| format!("invalid UTF-8 in JSON: {e}"))?;
        out.push_str(s);
        Ok(())
    }
}

pub fn write_jsonl_batch<W: Write>(
    writer: &mut W,
    fields: &[Field],
    batch: &ColumnBatch,
) -> io::Result<()> {
    let mut line = String::with_capacity(256);
    for row in 0..batch.len {
        line.clear();
        push_json_row(&mut line, fields, batch, row);
        line.push('\n');
        writer.write_all(line.as_bytes())?;
    }
    Ok(())
}

pub fn write_json_array_batch<W: Write>(
    writer: &mut W,
    fields: &[Field],
    batch: &ColumnBatch,
    first_row: &mut bool,
) -> io::Result<()> {
    let mut buf = String::with_capacity(256);
    for row in 0..batch.len {
        buf.clear();
        if *first_row {
            *first_row = false;
        } else {
            buf.push_str(",\n");
        }
        push_json_row(&mut buf, fields, batch, row);
        writer.write_all(buf.as_bytes())?;
    }
    Ok(())
}

fn push_json_row(out: &mut String, fields: &[Field], batch: &ColumnBatch, row: usize) {
    out.push('{');
    for (ci, (col, field)) in batch.cols.iter().zip(fields).enumerate() {
        if ci > 0 {
            out.push(',');
        }
        json::write_string(out, &field.name, false);
        out.push(':');
        push_json_cell(out, col, row);
    }
    out.push('}');
}

fn push_json_cell(out: &mut String, col: &Column, row: usize) {
    if !col.is_valid(row) {
        out.push_str("null");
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
                json::write_string(out, s, false);
            }
        }
        ColumnData::Bytes { .. } => {
            if let Some(bs) = col.data.bytes_at(row) {
                json::write_string(out, &hex(bs), false);
            }
        }
        ColumnData::Date(v) => {
            json::write_string(out, &format_date_iso(v[row]), false);
        }
        ColumnData::Timestamp(v) => {
            json::write_string(out, &format_timestamp_iso(v[row]), false);
        }
        ColumnData::Duration(v) => {
            json::write_string(out, &format_duration_iso(v[row]), false);
        }
    }
}
