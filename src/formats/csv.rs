//! Streaming RFC 4180 CSV/TSV parser, writer, and schema-validated quarantine loader (`(valid_rows, bad_rows)`).
//!
//! Reads arbitrarily large plain, `.gz`, or `.zst` CSV/TSV files in bounded 2,048-row batches
//! over any [`BufRead`], preserving exact 1-based line numbers across multiline quoted fields
//! and enforcing `quarantine_bad_row_table_ty` sensitivity tag propagation on `bad_rows`.

use std::borrow::Cow;
use std::fmt::{self, Write as _};
use std::io::{self, BufRead, BufReader, Cursor, Read, Write};

use crate::core::bigint::BigInt;
use crate::core::check::quarantine_bad_row_table_ty;
use crate::core::syntax::{ColSpec, Float64, ScalarTy, TableTy};
use crate::formats::constraint::{FastColConstraint, UnboxedCell};
use crate::formats::crypto::to_hex_lower;
use crate::formats::infer::{InferredTy, classify_text_cell, fitting_slot};
use crate::formats::time::{
    format_iso_date, format_iso_timestamp, parse_decimal_bigint_strict, parse_decimal_i128,
    parse_iso_date, parse_iso_timestamp,
};
use crate::oracle::value::{TableRow, TableVal, Val, render_decimal_i128_into};
use crate::vm::batch::{Batch, Column, ColumnData, MutableColumnData, NullBitmapBuilder};
use crate::vm::ops::VmTable;

/// Default streaming batch size for CSV/TSV record iteration (matches the Phase 2C VM batch size).
pub const CSV_BATCH_SIZE: usize = 2048;

/// A single parsed RFC 4180 CSV/TSV record with its 1-based starting line number and raw line text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CsvRecord {
    pub line: usize,
    pub raw_line: String,
    pub fields: Vec<String>,
}

/// Streaming RFC 4180 CSV/TSV record reader over any [`BufRead`].
///
/// Handles UTF-8 BOM, `\r\n` and `\n` line endings, multiline quoted fields, and doubled `""` quotes
/// without slurping the entire file into memory.
pub struct CsvBatchReader<R: BufRead> {
    reader: R,
    delimiter: u8,
    line_no: usize,
    started: bool,
    eof: bool,
    preserve_empty_lines: bool,
    pending: [u8; 3],
    pending_pos: usize,
    pending_len: usize,
}

impl<R: BufRead> fmt::Debug for CsvBatchReader<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CsvBatchReader")
            .field("delimiter", &(self.delimiter as char))
            .field("line_no", &self.line_no)
            .field("eof", &self.eof)
            .finish_non_exhaustive()
    }
}

impl<R: BufRead> CsvBatchReader<R> {
    #[must_use]
    pub fn new(reader: R, delimiter: u8) -> Self {
        Self {
            reader,
            delimiter,
            line_no: 1,
            started: false,
            eof: false,
            preserve_empty_lines: false,
            pending: [0; 3],
            pending_pos: 0,
            pending_len: 0,
        }
    }

    /// When enabled (used for single-column schemas), empty lines represent a valid 1-field empty row
    /// rather than being skipped, preserving `Option(T)` `none` rows across write/read round-trips.
    pub fn set_preserve_empty_lines(&mut self, preserve: bool) {
        self.preserve_empty_lines = preserve;
    }

    fn push_pending(&mut self, byte: u8) {
        self.pending[0] = byte;
        self.pending_pos = 0;
        self.pending_len = 1;
    }

    fn next_byte(&mut self) -> io::Result<Option<u8>> {
        if self.pending_pos < self.pending_len {
            let b = self.pending[self.pending_pos];
            self.pending_pos += 1;
            return Ok(Some(b));
        }
        let buf = self.reader.fill_buf()?;
        if buf.is_empty() {
            self.eof = true;
            return Ok(None);
        }
        let b = buf[0];
        self.reader.consume(1);
        Ok(Some(b))
    }

    fn skip_utf8_bom(&mut self) -> io::Result<()> {
        if self.started {
            return Ok(());
        }
        self.started = true;
        let buf = self.reader.fill_buf()?;
        if buf.len() >= 3 && buf[0] == 0xEF && buf[1] == 0xBB && buf[2] == 0xBF {
            self.reader.consume(3);
            return Ok(());
        }
        if buf.first() == Some(&0xEF) && buf.len() < 3 {
            // Tiny underlying buffer splitting a potential 3-byte BOM: read up to 3 bytes and
            // replay them losslessly via `self.pending` if they are not `[EF, BB, BF]`.
            let mut probe = [0u8; 3];
            let mut got = 0usize;
            while got < 3 {
                let Some(b) = self.next_byte()? else {
                    break;
                };
                probe[got] = b;
                got += 1;
            }
            if !(got == 3 && probe == [0xEF, 0xBB, 0xBF]) {
                self.pending = probe;
                self.pending_pos = 0;
                self.pending_len = got;
            }
        }
        Ok(())
    }

    /// Read the next non-blank RFC 4180 CSV record, or `Ok(None)` at EOF.
    ///
    /// # Errors
    /// Returns an `io::Error` on underlying I/O or invalid UTF-8 errors.
    pub fn next_record(&mut self) -> io::Result<Option<CsvRecord>> {
        self.skip_utf8_bom()?;
        loop {
            if self.eof && self.pending_pos >= self.pending_len {
                return Ok(None);
            }
            let Some(first) = self.next_byte()? else {
                return Ok(None);
            };
            // Skip pure blank lines (`\n` or `\r\n`), unless preserving empty rows for 1-column schemas.
            if first == b'\n' {
                let rec_line = self.line_no;
                self.line_no += 1;
                if self.preserve_empty_lines {
                    return Ok(Some(CsvRecord {
                        line: rec_line,
                        raw_line: String::new(),
                        fields: vec![String::new()],
                    }));
                }
                continue;
            }
            if first == b'\r' {
                let rec_line = self.line_no;
                if let Some(next) = self.next_byte()?
                    && next != b'\n'
                {
                    self.push_pending(next);
                }
                self.line_no += 1;
                if self.preserve_empty_lines {
                    return Ok(Some(CsvRecord {
                        line: rec_line,
                        raw_line: String::new(),
                        fields: vec![String::new()],
                    }));
                }
                continue;
            }

            let rec_line = self.line_no;
            let mut raw_bytes = Vec::new();
            let mut fields = Vec::new();
            let mut cur_byte = Some(first);

            loop {
                let mut field_bytes = Vec::new();
                if cur_byte == Some(b'"') {
                    raw_bytes.push(b'"');
                    let mut closed = false;
                    loop {
                        match self.next_byte()? {
                            None => {
                                break;
                            }
                            Some(b'"') => {
                                raw_bytes.push(b'"');
                                match self.next_byte()? {
                                    Some(b'"') => {
                                        raw_bytes.push(b'"');
                                        field_bytes.push(b'"');
                                    }
                                    other => {
                                        closed = true;
                                        cur_byte = other;
                                        break;
                                    }
                                }
                            }
                            Some(b) => {
                                if b == b'\n' {
                                    self.line_no += 1;
                                }
                                raw_bytes.push(b);
                                field_bytes.push(b);
                            }
                        }
                    }
                    if !closed {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("unterminated quoted field starting at CSV line {rec_line}"),
                        ));
                    }
                    // Consume any stray characters after closing quote up to delimiter or newline.
                    while let Some(b) = cur_byte {
                        if b == self.delimiter || b == b'\n' || b == b'\r' {
                            break;
                        }
                        raw_bytes.push(b);
                        field_bytes.push(b);
                        cur_byte = self.next_byte()?;
                    }
                } else {
                    while let Some(b) = cur_byte {
                        if b == self.delimiter || b == b'\n' || b == b'\r' {
                            break;
                        }
                        raw_bytes.push(b);
                        field_bytes.push(b);
                        cur_byte = self.next_byte()?;
                    }
                }

                let field = String::from_utf8(field_bytes).map_err(|e| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid UTF-8 in CSV line {rec_line}: {e}"),
                    )
                })?;
                fields.push(field);

                match cur_byte {
                    Some(b) if b == self.delimiter => {
                        raw_bytes.push(b);
                        cur_byte = self.next_byte()?;
                        // Trailing delimiter before EOL/EOF produces a final empty field.
                        if cur_byte.is_none() || cur_byte == Some(b'\n') || cur_byte == Some(b'\r')
                        {
                            fields.push(String::new());
                            if cur_byte == Some(b'\r') {
                                if let Some(next) = self.next_byte()?
                                    && next != b'\n'
                                {
                                    self.push_pending(next);
                                }
                                self.line_no += 1;
                            } else if cur_byte == Some(b'\n') {
                                self.line_no += 1;
                            }
                            break;
                        }
                    }
                    Some(b'\r') => {
                        if let Some(next) = self.next_byte()?
                            && next != b'\n'
                        {
                            self.push_pending(next);
                        }
                        self.line_no += 1;
                        break;
                    }
                    Some(b'\n') => {
                        self.line_no += 1;
                        break;
                    }
                    None => break,
                    Some(_) => break,
                }
            }

            let raw_line = String::from_utf8(raw_bytes).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid UTF-8 in CSV line {rec_line}: {e}"),
                )
            })?;
            return Ok(Some(CsvRecord {
                line: rec_line,
                raw_line,
                fields,
            }));
        }
    }

    /// Read up to `max_rows` records into a batch. Returns an empty `Vec` at EOF.
    ///
    /// # Errors
    /// Returns any I/O or UTF-8 error encountered while reading the batch.
    pub fn next_batch(&mut self, max_rows: usize) -> io::Result<Vec<CsvRecord>> {
        let mut batch = Vec::with_capacity(max_rows.min(CSV_BATCH_SIZE));
        for _ in 0..max_rows {
            match self.next_record()? {
                Some(rec) => batch.push(rec),
                None => break,
            }
        }
        Ok(batch)
    }

    /// Zero-allocation fast path for unquoted single-line CSV records residing inside the
    /// underlying `BufRead` buffer; falls back to full RFC 4180 `next_record` on quotes,
    /// cross-buffer lines, bare `\r`, or EOF lines without trailing newline.
    fn next_record_fast(
        &mut self,
        scratch_line: &mut String,
        scratch_ranges: &mut Vec<(usize, usize)>,
        scratch_fallback: &mut Option<CsvRecord>,
    ) -> io::Result<Option<usize>> {
        self.skip_utf8_bom()?;
        loop {
            if self.eof && self.pending_pos >= self.pending_len {
                return Ok(None);
            }
            if self.pending_pos == self.pending_len {
                let buf = self.reader.fill_buf()?;
                if buf.is_empty() {
                    self.eof = true;
                    return Ok(None);
                }
                if let Some(nl) = buf.iter().position(|&b| b == b'\n') {
                    let raw = &buf[..nl];
                    let clean = raw.strip_suffix(b"\r").unwrap_or(raw);
                    // Single pass: split on `delimiter` while checking for `"` or bare `\r`.
                    scratch_ranges.clear();
                    let delim = self.delimiter;
                    let mut start = 0usize;
                    let mut special = false;
                    for (idx, &b) in clean.iter().enumerate() {
                        if b == delim {
                            scratch_ranges.push((start, idx));
                            start = idx + 1;
                        } else if b == b'"' || b == b'\r' {
                            special = true;
                            break;
                        }
                    }
                    if !special {
                        let rec_line = self.line_no;
                        self.line_no += 1;
                        if clean.is_empty() {
                            self.reader.consume(nl + 1);
                            if self.preserve_empty_lines {
                                scratch_line.clear();
                                scratch_ranges.clear();
                                scratch_ranges.push((0, 0));
                                *scratch_fallback = None;
                                return Ok(Some(rec_line));
                            }
                            continue;
                        }
                        let line_str = std::str::from_utf8(clean).map_err(|e| {
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!("invalid UTF-8 in CSV line {rec_line}: {e}"),
                            )
                        })?;
                        scratch_line.clear();
                        scratch_line.push_str(line_str);
                        scratch_ranges.push((start, clean.len()));
                        self.reader.consume(nl + 1);
                        *scratch_fallback = None;
                        return Ok(Some(rec_line));
                    }
                }
            }
            match self.next_record()? {
                Some(rec) => {
                    let line = rec.line;
                    *scratch_fallback = Some(rec);
                    return Ok(Some(line));
                }
                None => return Ok(None),
            }
        }
    }
}

/// Parse UTF-8 CSV/TSV text into RFC 4180 records with 1-based line numbers.
#[must_use]
pub fn parse_csv_records(input: &str, delimiter: u8) -> Vec<CsvRecord> {
    let mut reader = CsvBatchReader::new(Cursor::new(input.as_bytes()), delimiter);
    let mut records = Vec::new();
    while let Ok(Some(rec)) = reader.next_record() {
        records.push(rec);
    }
    records
}

/// CSV/TSV stream parsing options.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CsvReadOptions {
    /// When `true`, accept exact integral decimal strings such as `"5.0"` or `"-42.00"` as `Int`
    /// while rejecting non-integral values like `"5.5"`.
    pub coerce_integral_floats: bool,
}

fn parse_csv_int_i64(trimmed: &str, coerce_integral_floats: bool) -> Result<i64, &'static str> {
    if trimmed.is_empty() {
        return Err("MissingRequired");
    }
    if let Ok(n) = trimmed.parse::<i64>() {
        return Ok(n);
    }
    if !coerce_integral_floats {
        return Err("BadInt");
    }
    let Some((int_part, frac_part)) = trimmed.split_once('.') else {
        return Err("BadInt");
    };
    if frac_part.is_empty() || !frac_part.bytes().all(|b| b == b'0') {
        return Err("BadInt");
    }
    let digits = int_part.strip_prefix(['+', '-']).unwrap_or(int_part);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err("BadInt");
    }
    int_part.parse::<i64>().map_err(|_| "BadInt")
}

/// Parse a single cell string according to a [`ScalarTy`], returning `(error_kind, val)`.
pub fn parse_csv_cell(raw: &str, ty: &ScalarTy) -> Result<Val, &'static str> {
    parse_csv_cell_with_options(raw, ty, CsvReadOptions::default())
}

/// Parse a single cell string according to a [`ScalarTy`] and [`CsvReadOptions`].
pub fn parse_csv_cell_with_options(
    raw: &str,
    ty: &ScalarTy,
    opts: CsvReadOptions,
) -> Result<Val, &'static str> {
    let trimmed = raw.trim();
    match ty {
        ScalarTy::Option(inner) => {
            if trimmed.is_empty() {
                Ok(Val::OptNone)
            } else {
                let v = parse_csv_cell_with_options(raw, inner, opts)?;
                Ok(Val::OptSome(Box::new(v)))
            }
        }
        ScalarTy::Text => Ok(Val::Text(raw.to_string())),
        ScalarTy::Bool => match trimmed.to_ascii_lowercase().as_str() {
            "true" | "1" | "yes" => Ok(Val::Bool(true)),
            "false" | "0" | "no" => Ok(Val::Bool(false)),
            "" => Err("MissingRequired"),
            _ => Err("BadBool"),
        },
        ScalarTy::Int => parse_csv_int_i64(trimmed, opts.coerce_integral_floats)
            .map(BigInt::from)
            .map(Val::Int),
        ScalarTy::Decimal => {
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let d = parse_decimal_bigint_strict(trimmed).map_err(|_| "BadDecimal")?;
            Ok(Val::Decimal(d))
        }
        ScalarTy::Float => {
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let f: f64 = trimmed.parse().map_err(|_| "BadFloat")?;
            if f.is_nan() || f.is_infinite() {
                return Err("BadFloat");
            }
            Ok(Val::Float(Float64::from_f64(f)))
        }
        ScalarTy::Date => {
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let days = parse_iso_date(trimmed).map_err(|_| "BadDate")?;
            Ok(Val::Date(BigInt::from(days)))
        }
        ScalarTy::Timestamp => {
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let us = parse_iso_timestamp(trimmed).map_err(|_| "BadTimestamp")?;
            Ok(Val::Timestamp(BigInt::from(us)))
        }
        ScalarTy::Duration => {
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let us: i64 = trimmed.parse().map_err(|_| "BadDuration")?;
            Ok(Val::Duration(BigInt::from(us)))
        }
        ScalarTy::Bytes => Ok(Val::Bytes(raw.as_bytes().to_vec())),
        ScalarTy::Unit => Ok(Val::Unit),
        ScalarTy::Data(_) => Err("UnsupportedCellType"),
    }
}

/// Stream CSV/TSV bytes from any [`Read`] in 2,048-row batches into `(valid_rows, bad_rows)`
/// against a [`TableTy`] schema and optional per-column constraint evaluator callback.
///
/// # Errors
/// Returns an error string on I/O, UTF-8, or missing required header column errors.
pub fn read_csv_stream_with_schema<R, F>(
    reader: R,
    schema: &TableTy,
    delimiter: u8,
    check_constraint: F,
) -> Result<(TableVal, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    read_csv_stream_with_options(
        reader,
        schema,
        delimiter,
        CsvReadOptions::default(),
        check_constraint,
    )
}

/// Streaming RFC 4180 CSV/TSV parser accepting [`CsvReadOptions`] and validating each row
/// against a [`TableTy`] schema and optional per-column constraint evaluator callback.
///
/// # Errors
/// Returns an error string on I/O, UTF-8, or missing required header column errors.
pub fn read_csv_stream_with_options<R, F>(
    reader: R,
    schema: &TableTy,
    delimiter: u8,
    opts: CsvReadOptions,
    check_constraint: F,
) -> Result<(TableVal, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    read_csv_stream_with_input_schema(reader, schema.into(), delimiter, opts, check_constraint)
}

pub(crate) fn read_csv_stream_with_input_schema<R, F>(
    reader: R,
    input: super::InputSchema<'_>,
    delimiter: u8,
    opts: CsvReadOptions,
    mut check_constraint: F,
) -> Result<(TableVal, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    let schema = input.table;
    let mut batch_reader =
        CsvBatchReader::new(BufReader::with_capacity(64 * 1024, reader), delimiter);
    let bad_tt = quarantine_bad_row_table_ty(schema);

    let Some(header) = batch_reader.next_record().map_err(|e| e.to_string())? else {
        return Ok((
            TableVal {
                cols: schema.cols.clone(),
                rows: Vec::new(),
            },
            TableVal {
                cols: bad_tt.cols,
                rows: Vec::new(),
            },
        ));
    };

    let col_indices = csv_column_indices(input, &header)?;
    if header.fields.len() == 1 {
        batch_reader.set_preserve_empty_lines(true);
    }

    let mut good_rows = Vec::new();
    let mut bad_rows = Vec::new();
    let mut scratch_line = String::with_capacity(256);
    let mut scratch_ranges: Vec<(usize, usize)> = Vec::with_capacity(header.fields.len().max(8));
    let mut scratch_fallback: Option<CsvRecord> = None;

    while let Some(rec_line) = batch_reader
        .next_record_fast(
            &mut scratch_line,
            &mut scratch_ranges,
            &mut scratch_fallback,
        )
        .map_err(|e| e.to_string())?
    {
        let mut cells = Vec::with_capacity(schema.cols.len());
        let mut bad_hit: Option<(&str, &str, String)> = None;

        for (ci, col) in schema.cols.iter().enumerate() {
            let field_idx = col_indices[ci];
            let raw_opt: Option<&str> = match &scratch_fallback {
                Some(rec) => rec.fields.get(field_idx).map(String::as_str),
                None => scratch_ranges
                    .get(field_idx)
                    .map(|&(s, e)| &scratch_line[s..e]),
            };
            let Some(raw_val) = raw_opt else {
                bad_hit = Some((col.name.as_str(), "MissingColumn", String::new()));
                break;
            };
            match parse_csv_cell_with_options(raw_val, &col.ty, opts) {
                Ok(val) => {
                    let inner_ok = match &val {
                        Val::OptNone => true,
                        Val::OptSome(inner) => check_constraint(ci, inner),
                        other => check_constraint(ci, other),
                    };
                    if !inner_ok {
                        bad_hit =
                            Some((col.name.as_str(), "ConstraintFailed", raw_val.to_string()));
                        break;
                    }
                    cells.push(val);
                }
                Err(kind) => {
                    bad_hit = Some((col.name.as_str(), kind, raw_val.to_string()));
                    break;
                }
            }
        }

        if let Some((col_name, err_kind, raw_val)) = bad_hit {
            let raw_line = match scratch_fallback.take() {
                Some(rec) => rec.raw_line,
                None => scratch_line.clone(),
            };
            bad_rows.push(TableRow {
                cells: vec![
                    Val::Int(BigInt::from(rec_line)),
                    Val::Text(col_name.to_string()),
                    Val::Text(err_kind.to_string()),
                    Val::Text(raw_val),
                    Val::Text(raw_line),
                ],
                group_meta: None,
            });
        } else {
            good_rows.push(TableRow {
                cells,
                group_meta: None,
            });
        }
    }

    Ok((
        TableVal {
            cols: schema.cols.clone(),
            rows: good_rows,
        },
        TableVal {
            cols: bad_tt.cols,
            rows: bad_rows,
        },
    ))
}

/// Parse CSV text into `(valid_rows, bad_rows)` against a [`TableTy`] schema and optional
/// per-column constraint evaluator callback `check_col(col_idx, &Val) -> bool`.
///
/// # Errors
/// Returns an error string if the header row is missing required schema columns.
pub fn parse_csv_with_schema<F>(
    input: &str,
    schema: &TableTy,
    delimiter: u8,
    check_constraint: F,
) -> Result<(TableVal, TableVal), String>
where
    F: FnMut(usize, &Val) -> bool,
{
    read_csv_stream_with_schema(
        Cursor::new(input.as_bytes()),
        schema,
        delimiter,
        check_constraint,
    )
}

// ---------------------------------------------------------------------------
// Direct Streaming-Columnar CSV/TSV Decoder into 2,048-Row `VmTable` Batches
// ---------------------------------------------------------------------------

enum CsvColBuf {
    Unit(usize),
    Bool(Vec<u8>),
    Int(Vec<i64>),
    Decimal(Vec<i128>),
    Float(Vec<u64>),
    Text { offsets: Vec<usize>, data: Vec<u8> },
    Bytes { offsets: Vec<usize>, data: Vec<u8> },
    Date(Vec<i64>),
    Timestamp(Vec<i64>),
    Duration(Vec<i64>),
    Generic(Vec<Val>),
}

impl CsvColBuf {
    fn new_for_scalar(ty: &ScalarTy, cap: usize) -> (Self, Option<NullBitmapBuilder>) {
        match ty {
            ScalarTy::Option(inner) if !inner.is_option() => {
                let buf = Self::new_leaf(inner, cap);
                if matches!(buf, Self::Generic(_)) {
                    (buf, None)
                } else {
                    (buf, Some(NullBitmapBuilder::with_capacity(cap)))
                }
            }
            other => (Self::new_leaf(other, cap), None),
        }
    }

    fn new_leaf(ty: &ScalarTy, cap: usize) -> Self {
        match ty {
            ScalarTy::Unit => Self::Unit(0),
            ScalarTy::Bool => Self::Bool(Vec::with_capacity(cap)),
            ScalarTy::Int => Self::Int(Vec::with_capacity(cap)),
            ScalarTy::Decimal => Self::Decimal(Vec::with_capacity(cap)),
            ScalarTy::Float => Self::Float(Vec::with_capacity(cap)),
            ScalarTy::Text => {
                let mut offsets = Vec::with_capacity(cap + 1);
                offsets.push(0);
                Self::Text {
                    offsets,
                    data: Vec::with_capacity(cap * 8),
                }
            }
            ScalarTy::Bytes => {
                let mut offsets = Vec::with_capacity(cap + 1);
                offsets.push(0);
                Self::Bytes {
                    offsets,
                    data: Vec::with_capacity(cap * 8),
                }
            }
            ScalarTy::Date => Self::Date(Vec::with_capacity(cap)),
            ScalarTy::Timestamp => Self::Timestamp(Vec::with_capacity(cap)),
            ScalarTy::Duration => Self::Duration(Vec::with_capacity(cap)),
            ScalarTy::Data(_) | ScalarTy::Option(_) => Self::Generic(Vec::with_capacity(cap)),
        }
    }

    #[inline]
    fn push_null(&mut self) {
        match self {
            Self::Unit(n) => *n += 1,
            Self::Bool(v) => v.push(0),
            Self::Int(v) | Self::Date(v) | Self::Timestamp(v) | Self::Duration(v) => v.push(0),
            Self::Decimal(v) => v.push(0),
            Self::Float(v) => v.push(0),
            Self::Text { offsets, data } | Self::Bytes { offsets, data } => {
                offsets.push(data.len());
            }
            Self::Generic(v) => v.push(Val::OptNone),
        }
    }

    fn into_column_data(self) -> MutableColumnData {
        match self {
            Self::Unit(n) => MutableColumnData::Unit(n),
            Self::Bool(v) => MutableColumnData::Bool(v),
            Self::Int(v) => MutableColumnData::Int(v),
            Self::Decimal(v) => MutableColumnData::Decimal(v),
            Self::Float(v) => MutableColumnData::Float(v),
            Self::Text { offsets, data } => MutableColumnData::Text { offsets, data },
            Self::Bytes { offsets, data } => MutableColumnData::Bytes { offsets, data },
            Self::Date(v) => MutableColumnData::Date(v),
            Self::Timestamp(v) => MutableColumnData::Timestamp(v),
            Self::Duration(v) => MutableColumnData::Duration(v),
            Self::Generic(v) => MutableColumnData::Generic(v),
        }
    }
}

/// Reusable unboxed row cell slot (zero heap allocation per cell on all primitive/Text columns).
pub(crate) enum CsvRowSlot {
    Null,
    Unit,
    Bool(bool),
    Int(i64),
    Decimal(i128),
    Float(u64),
    TextField(usize),
    BytesField(usize),
    Date(i64),
    Timestamp(i64),
    Duration(i64),
    Generic(Val),
}

#[inline]
fn parse_csv_bool_fast(trimmed: &str) -> Result<bool, &'static str> {
    if trimmed.is_empty() {
        return Err("MissingRequired");
    }
    if trimmed == "1" || trimmed.eq_ignore_ascii_case("true") || trimmed.eq_ignore_ascii_case("yes")
    {
        Ok(true)
    } else if trimmed == "0"
        || trimmed.eq_ignore_ascii_case("false")
        || trimmed.eq_ignore_ascii_case("no")
    {
        Ok(false)
    } else {
        Err("BadBool")
    }
}

#[inline]
fn parse_csv_cell_slot_with_options(
    raw: &str,
    field_idx: usize,
    ty: &ScalarTy,
    opts: CsvReadOptions,
) -> Result<CsvRowSlot, &'static str> {
    match ty {
        ScalarTy::Option(inner) if !inner.is_option() => {
            if raw.trim().is_empty() {
                Ok(CsvRowSlot::Null)
            } else {
                parse_csv_cell_slot_with_options(raw, field_idx, inner, opts)
            }
        }
        ScalarTy::Option(_) => parse_csv_cell_with_options(raw, ty, opts).map(CsvRowSlot::Generic),
        ScalarTy::Text => Ok(CsvRowSlot::TextField(field_idx)),
        ScalarTy::Bytes => Ok(CsvRowSlot::BytesField(field_idx)),
        ScalarTy::Unit => Ok(CsvRowSlot::Unit),
        ScalarTy::Bool => parse_csv_bool_fast(raw.trim()).map(CsvRowSlot::Bool),
        ScalarTy::Int => {
            parse_csv_int_i64(raw.trim(), opts.coerce_integral_floats).map(CsvRowSlot::Int)
        }
        ScalarTy::Decimal => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            parse_decimal_i128(trimmed)
                .map(CsvRowSlot::Decimal)
                .ok_or("BadDecimal")
        }
        ScalarTy::Float => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            let f: f64 = trimmed.parse().map_err(|_| "BadFloat")?;
            if f.is_nan() || f.is_infinite() {
                return Err("BadFloat");
            }
            Ok(CsvRowSlot::Float(Float64::from_f64(f).bits))
        }
        ScalarTy::Date => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            parse_iso_date(trimmed)
                .map(CsvRowSlot::Date)
                .map_err(|_| "BadDate")
        }
        ScalarTy::Timestamp => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            parse_iso_timestamp(trimmed)
                .map(CsvRowSlot::Timestamp)
                .map_err(|_| "BadTimestamp")
        }
        ScalarTy::Duration => {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err("MissingRequired");
            }
            trimmed
                .parse::<i64>()
                .map(CsvRowSlot::Duration)
                .map_err(|_| "BadDuration")
        }
        ScalarTy::Data(_) => Err("UnsupportedCellType"),
    }
}

#[inline]
fn slot_as_unboxed<'a>(slot: &'a CsvRowSlot, raw_str: &'a str) -> Option<UnboxedCell<'a>> {
    match slot {
        CsvRowSlot::Null => Some(UnboxedCell::Null),
        CsvRowSlot::Unit => Some(UnboxedCell::Unit),
        CsvRowSlot::Bool(b) => Some(UnboxedCell::Bool(*b)),
        CsvRowSlot::Int(n) => Some(UnboxedCell::Int(*n)),
        CsvRowSlot::Decimal(d) => Some(UnboxedCell::Decimal(*d)),
        CsvRowSlot::Float(bits) => Some(UnboxedCell::Float(*bits)),
        CsvRowSlot::TextField(_) => Some(UnboxedCell::Text(raw_str)),
        CsvRowSlot::BytesField(_) => Some(UnboxedCell::Bytes(raw_str.as_bytes())),
        CsvRowSlot::Date(d) => Some(UnboxedCell::Date(*d)),
        CsvRowSlot::Timestamp(t) => Some(UnboxedCell::Timestamp(*t)),
        CsvRowSlot::Duration(d) => Some(UnboxedCell::Duration(*d)),
        CsvRowSlot::Generic(_) => None,
    }
}

#[inline]
fn csv_field<'a>(
    fallback: &'a Option<CsvRecord>,
    line: &'a str,
    ranges: &[(usize, usize)],
    idx: usize,
) -> Option<&'a str> {
    match fallback {
        Some(rec) => rec.fields.get(idx).map(String::as_str),
        None => ranges.get(idx).map(|&(s, e)| &line[s..e]),
    }
}

#[inline]
fn commit_csv_row<'a>(
    col_bufs: &mut [(CsvColBuf, Option<NullBitmapBuilder>)],
    row_slots: &mut Vec<CsvRowSlot>,
    field: impl Fn(usize) -> &'a str,
) {
    for ((buf, validity), slot) in col_bufs.iter_mut().zip(row_slots.drain(..)) {
        if matches!(slot, CsvRowSlot::Null) {
            if let Some(bm) = validity {
                bm.push(false);
            }
            buf.push_null();
            continue;
        }
        if let Some(bm) = validity {
            bm.push(true);
        }
        match (buf, slot) {
            (CsvColBuf::Unit(n), CsvRowSlot::Unit) => *n += 1,
            (CsvColBuf::Bool(v), CsvRowSlot::Bool(b)) => v.push(u8::from(b)),
            (CsvColBuf::Int(v), CsvRowSlot::Int(n)) => v.push(n),
            (CsvColBuf::Decimal(v), CsvRowSlot::Decimal(d)) => v.push(d),
            (CsvColBuf::Float(v), CsvRowSlot::Float(bits)) => v.push(bits),
            (CsvColBuf::Date(v), CsvRowSlot::Date(d)) => v.push(d),
            (CsvColBuf::Timestamp(v), CsvRowSlot::Timestamp(t)) => v.push(t),
            (CsvColBuf::Duration(v), CsvRowSlot::Duration(d)) => v.push(d),
            (CsvColBuf::Text { offsets, data }, CsvRowSlot::TextField(fidx))
            | (CsvColBuf::Bytes { offsets, data }, CsvRowSlot::BytesField(fidx)) => {
                data.extend_from_slice(field(fidx).as_bytes());
                offsets.push(data.len());
            }
            (CsvColBuf::Generic(v), CsvRowSlot::Generic(val)) => v.push(val),
            (CsvColBuf::Generic(v), other) => {
                let raw_s: &str = match other {
                    CsvRowSlot::TextField(fidx) | CsvRowSlot::BytesField(fidx) => field(fidx),
                    _ => "",
                };
                v.push(slot_as_unboxed(&other, raw_s).map_or(Val::Unit, UnboxedCell::to_val));
            }
            _ => {}
        }
    }
}

fn flush_csv_batch(
    specs: &[ColSpec],
    bufs: &mut Vec<(CsvColBuf, Option<NullBitmapBuilder>)>,
    cur_len: &mut usize,
    batch_size: usize,
    batches: &mut Vec<Batch>,
) {
    if *cur_len == 0 {
        return;
    }
    let fresh = specs
        .iter()
        .map(|s| CsvColBuf::new_for_scalar(&s.ty, batch_size))
        .collect();
    let finished = std::mem::replace(bufs, fresh);
    let cols = specs
        .iter()
        .cloned()
        .zip(finished)
        .map(|(spec, (buf, validity))| Column {
            spec,
            data: buf.into_column_data().freeze(),
            validity: validity.map(NullBitmapBuilder::finish),
        })
        .collect();
    batches.push(Batch {
        cols,
        len: *cur_len,
        selection: None,
        group_meta: None,
    });
    *cur_len = 0;
}

/// Stream CSV/TSV bytes from any [`Read`] directly into 2,048-row columnar [`VmTable`] batches
/// plus quarantined `bad_rows` [`TableVal`], eliminating row-wise `TableVal` / `Val` / `BigInt`
/// materialization on the VM path.
///
/// Matches [`read_csv_stream_with_schema`] cell-for-cell across valid rows, bad-row quarantine
/// line numbers, error kinds, multiline quoted fields, `.gz`/`.zst` streams, and `where` constraints.
///
/// # Errors
/// Returns an error string on I/O, UTF-8, or missing required header column errors.
pub fn read_csv_stream_to_vm_table<R, F>(
    reader: R,
    schema: &TableTy,
    delimiter: u8,
    batch_size: usize,
    fast_constraints: &[FastColConstraint],
    fallback_constraint: F,
) -> Result<(VmTable, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    read_csv_stream_to_vm_table_with_options(
        reader,
        schema,
        delimiter,
        batch_size,
        CsvReadOptions::default(),
        fast_constraints,
        fallback_constraint,
    )
}

/// Streaming CSV parser accepting [`CsvReadOptions`] that packs typed records directly into
/// vectorized columnar [`VmTable`] batches while still quarantining invalid rows with exact
/// line numbers, error kinds, multiline quoted fields, `.gz`/`.zst` streams, and `where` constraints.
///
/// # Errors
/// Returns an error string on I/O, UTF-8, or missing required header column errors.
pub fn read_csv_stream_to_vm_table_with_options<R, F>(
    reader: R,
    schema: &TableTy,
    delimiter: u8,
    batch_size: usize,
    opts: CsvReadOptions,
    fast_constraints: &[FastColConstraint],
    fallback_constraint: F,
) -> Result<(VmTable, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    read_csv_stream_to_vm_with_input_schema(
        reader,
        schema.into(),
        delimiter,
        batch_size,
        opts,
        fast_constraints,
        fallback_constraint,
    )
}

pub(crate) fn read_csv_stream_to_vm_with_input_schema<R, F>(
    reader: R,
    input: super::InputSchema<'_>,
    delimiter: u8,
    batch_size: usize,
    opts: CsvReadOptions,
    fast_constraints: &[FastColConstraint],
    mut fallback_constraint: F,
) -> Result<(VmTable, TableVal), String>
where
    R: Read,
    F: FnMut(usize, &Val) -> bool,
{
    let schema = input.table;
    let mut batch_reader =
        CsvBatchReader::new(BufReader::with_capacity(64 * 1024, reader), delimiter);
    let bad_tt = quarantine_bad_row_table_ty(schema);

    let Some(header) = batch_reader.next_record().map_err(|e| e.to_string())? else {
        return Ok((
            VmTable {
                cols: schema.cols.clone(),
                batches: Vec::new(),
            },
            TableVal {
                cols: bad_tt.cols,
                rows: Vec::new(),
            },
        ));
    };

    let scan = CsvScan::new(
        input,
        &header,
        &schema
            .cols
            .iter()
            .map(|c| c.name.clone())
            .collect::<Vec<_>>(),
        batch_size,
        opts,
        fast_constraints.to_vec(),
        true,
    )?;
    batch_reader.set_preserve_empty_lines(scan.preserve_empty_lines);
    scan.decode::<_, false>(&mut batch_reader, &mut fallback_constraint, None, None)
}

#[derive(Debug)]
struct CsvScan {
    schema: TableTy,
    indices: Vec<usize>,
    projected: Vec<bool>,
    specs: Vec<ColSpec>,
    batch_size: usize,
    opts: CsvReadOptions,
    constraints: Vec<FastColConstraint>,
    preserve_empty_lines: bool,
    collect_bad: bool,
}

enum RowFields<'a> {
    Plain(&'a [&'a str]),
    Parsed(&'a Option<CsvRecord>, &'a str, &'a [(usize, usize)]),
}

impl<'a> RowFields<'a> {
    fn get(&self, idx: usize) -> Option<&'a str> {
        match self {
            Self::Plain(fields) => fields.get(idx).copied(),
            Self::Parsed(record, line, ranges) => csv_field(record, line, ranges, idx),
        }
    }
}

fn csv_column_indices(
    input: super::InputSchema<'_>,
    header: &CsvRecord,
) -> Result<Vec<usize>, String> {
    input
        .table
        .cols
        .iter()
        .enumerate()
        .map(|(ci, col)| {
            let alias = input.alias(ci);
            header
                .fields
                .iter()
                .position(|field| {
                    alias.map_or_else(
                        || field.trim() == col.name && !input.has_alias(field),
                        |name| field == name,
                    )
                })
                .ok_or_else(|| format!("missing required CSV column `{}`", col.name))
        })
        .collect()
}

impl CsvScan {
    fn new(
        input: super::InputSchema<'_>,
        header: &CsvRecord,
        projection: &[String],
        batch_size: usize,
        opts: CsvReadOptions,
        constraints: Vec<FastColConstraint>,
        collect_bad: bool,
    ) -> Result<Self, String> {
        let schema = input.table;
        let indices = csv_column_indices(input, header)?;
        let projected: Vec<_> = schema
            .cols
            .iter()
            .map(|c| projection.contains(&c.name))
            .collect();
        let specs = schema
            .cols
            .iter()
            .zip(&projected)
            .filter(|(_, keep)| **keep)
            .map(|(spec, _)| spec.clone())
            .collect();
        Ok(Self {
            schema: schema.clone(),
            indices,
            projected,
            specs,
            batch_size: batch_size.clamp(1, usize::from(u16::MAX)),
            opts,
            constraints,
            preserve_empty_lines: header.fields.len() == 1,
            collect_bad,
        })
    }

    fn decode<R: BufRead, const INFER: bool>(
        &self,
        reader: &mut CsvBatchReader<R>,
        mut fallback_constraint: impl FnMut(usize, &Val) -> bool,
        mut inference: Option<&mut [(InferredTy, bool)]>,
        plain: Option<&str>,
    ) -> Result<(VmTable, TableVal), String> {
        let base_types = inference.as_deref().unwrap_or(&[]).to_vec();
        let mut type_mismatch = false;
        let mut col_bufs: Vec<_> = self
            .specs
            .iter()
            .map(|s| CsvColBuf::new_for_scalar(&s.ty, self.batch_size))
            .collect();
        let mut cur_len = 0;
        let mut batches = Vec::new();
        let mut bad_rows = Vec::new();
        let mut scratch_line = String::with_capacity(256);
        let mut scratch_ranges = Vec::with_capacity(self.indices.len().max(8));
        let mut scratch_fallback = None;
        let mut row_slots = Vec::with_capacity(self.specs.len());

        let mut process = |rec_line, raw_line: &str, fields: RowFields<'_>| {
            let field = |idx| fields.get(idx);
            row_slots.clear();
            let mut bad_hit = None;
            for (ci, col) in self.schema.cols.iter().enumerate() {
                let field_idx = self.indices[ci];
                if INFER && let Some(types) = inference.as_deref_mut() {
                    let (widened, nullable) = &mut types[ci];
                    let ty = base_types[ci].0;
                    let raw = field(field_idx).unwrap_or("");
                    if !self.projected[ci]
                        && (raw.is_empty() && col.ty.is_option()
                            || !raw.is_empty() && fast_inferred_cell(raw.as_bytes(), ty))
                    {
                        continue;
                    }
                    let raw = raw.trim();
                    let slot = if raw.is_empty() {
                        *nullable = true;
                        col.ty.is_option().then_some(CsvRowSlot::Null)
                    } else {
                        fitting_slot(ty, raw, field_idx)
                    };
                    if let Some(slot) = slot {
                        if self.projected[ci] {
                            row_slots.push(slot);
                        }
                    } else {
                        let seen = classify_text_cell(raw).unwrap_or(InferredTy::Empty);
                        type_mismatch |= !raw.is_empty() && ty.join(seen) == ty;
                        *widened = widened.join(seen);
                        bad_hit = Some((col.name.as_str(), "Widen", raw));
                    }
                    continue;
                }
                let Some(raw) = field(field_idx) else {
                    bad_hit = Some((col.name.as_str(), "MissingColumn", ""));
                    break;
                };
                if !self.projected[ci] && self.constraints.is_empty() && fast_csv_cell(raw, &col.ty)
                {
                    continue;
                }
                let slot =
                    match parse_csv_cell_slot_with_options(raw, field_idx, &col.ty, self.opts) {
                        Ok(slot) => slot,
                        Err(kind) => {
                            bad_hit = Some((col.name.as_str(), kind, raw));
                            break;
                        }
                    };
                let constraint_ok = match &slot {
                    CsvRowSlot::Null | CsvRowSlot::Generic(Val::OptNone) => true,
                    CsvRowSlot::Generic(Val::OptSome(inner)) => fallback_constraint(ci, inner),
                    CsvRowSlot::Generic(other) => fallback_constraint(ci, other),
                    _ => {
                        let fc = self
                            .constraints
                            .get(ci)
                            .unwrap_or(&FastColConstraint::AlwaysTrue);
                        fc.is_always_true()
                            || slot_as_unboxed(&slot, raw)
                                .and_then(|cell| fc.eval_unboxed(cell))
                                .unwrap_or_else(|| {
                                    let boxed = slot_as_unboxed(&slot, raw)
                                        .map_or(Val::Unit, UnboxedCell::to_val);
                                    fallback_constraint(ci, &boxed)
                                })
                    }
                };
                if !constraint_ok {
                    bad_hit = Some((col.name.as_str(), "ConstraintFailed", raw));
                    break;
                }
                if self.projected[ci] {
                    row_slots.push(slot);
                }
            }

            if let Some((col, kind, raw)) = bad_hit {
                if self.collect_bad {
                    bad_rows.push(TableRow {
                        cells: vec![
                            Val::Int(BigInt::from(rec_line)),
                            Val::Text(col.to_string()),
                            Val::Text(kind.to_string()),
                            Val::Text(raw.to_string()),
                            Val::Text(raw_line.to_string()),
                        ],
                        group_meta: None,
                    });
                }
                return;
            }

            commit_csv_row(&mut col_bufs, &mut row_slots, |idx| {
                field(idx).unwrap_or("")
            });
            cur_len += 1;
            if cur_len == self.batch_size {
                flush_csv_batch(
                    &self.specs,
                    &mut col_bufs,
                    &mut cur_len,
                    self.batch_size,
                    &mut batches,
                );
            }
        };
        if let Some(text) = plain {
            let mut fields = Vec::with_capacity(self.indices.len());
            for (idx, line) in text.lines().enumerate() {
                if line.is_empty() && !self.preserve_empty_lines {
                    continue;
                }
                fields.clear();
                fields.extend(line.split(reader.delimiter as char));
                process(reader.line_no + idx, line, RowFields::Plain(&fields));
            }
        } else {
            while let Some(rec_line) = reader
                .next_record_fast(
                    &mut scratch_line,
                    &mut scratch_ranges,
                    &mut scratch_fallback,
                )
                .map_err(|e| e.to_string())?
            {
                let raw_line = scratch_fallback
                    .as_ref()
                    .map_or(scratch_line.as_str(), |r| &r.raw_line);
                process(
                    rec_line,
                    raw_line,
                    RowFields::Parsed(&scratch_fallback, &scratch_line, &scratch_ranges),
                );
            }
        }
        if type_mismatch && inference.as_deref() == Some(base_types.as_slice()) {
            return Err("CSV value does not fit the inferred schema".to_string());
        }
        flush_csv_batch(
            &self.specs,
            &mut col_bufs,
            &mut cur_len,
            self.batch_size,
            &mut batches,
        );
        Ok((
            VmTable {
                cols: self.specs.clone(),
                batches,
            },
            TableVal {
                cols: quarantine_bad_row_table_ty(&self.schema).cols,
                rows: bad_rows,
            },
        ))
    }
}

#[inline]
fn fast_csv_cell(raw: &str, ty: &ScalarTy) -> bool {
    let bytes = raw.as_bytes();
    match ty {
        ScalarTy::Text | ScalarTy::Bytes | ScalarTy::Unit => true,
        ScalarTy::Option(inner) if !inner.is_option() => {
            raw.is_empty() || fast_csv_cell(raw, inner)
        }
        ScalarTy::Int | ScalarTy::Duration => digits(bytes, 18),
        ScalarTy::Date => valid_short_date(bytes),
        ScalarTy::Timestamp => valid_utc_second(bytes),
        ScalarTy::Decimal => valid_short_decimal(bytes),
        _ => false,
    }
}

#[inline]
fn fast_inferred_cell(bytes: &[u8], ty: InferredTy) -> bool {
    match ty {
        InferredTy::Text => {
            bytes[0].is_ascii_graphic() || bytes[bytes.len() - 1].is_ascii_graphic()
        }
        InferredTy::Int => (bytes.len() == 1 || bytes[0] != b'0') && digits(bytes, 18),
        InferredTy::Decimal => bytes[0] != b'0' && valid_short_decimal(bytes),
        InferredTy::Date => valid_short_date(bytes),
        InferredTy::Timestamp => valid_utc_second(bytes),
        _ => false,
    }
}

#[inline]
fn digits(bytes: &[u8], max: usize) -> bool {
    !bytes.is_empty() && bytes.len() <= max && bytes.iter().all(u8::is_ascii_digit)
}

#[inline]
fn valid_short_decimal(bytes: &[u8]) -> bool {
    let Some(dot) = bytes.iter().position(|&b| b == b'.') else {
        return false;
    };
    let (major, minor) = (&bytes[..dot], &bytes[dot + 1..]);
    digits(major, 20) && (minor.is_empty() || digits(minor, 18))
}

#[inline]
fn two_digits(a: u8, b: u8) -> Option<u32> {
    let a = a.wrapping_sub(b'0');
    let b = b.wrapping_sub(b'0');
    (a < 10 && b < 10).then(|| u32::from(a) * 10 + u32::from(b))
}

#[inline]
fn valid_short_date(bytes: &[u8]) -> bool {
    let &[y1, y2, y3, y4, b'-', m1, m2, b'-', d1, d2] = bytes else {
        return false;
    };
    let (Some(hi), Some(lo), Some(month), Some(day)) = (
        two_digits(y1, y2),
        two_digits(y3, y4),
        two_digits(m1, m2),
        two_digits(d1, d2),
    ) else {
        return false;
    };
    (1..=12).contains(&month)
        && (1..=crate::formats::time::days_in_month(i64::from(hi * 100 + lo), month)).contains(&day)
}

#[inline]
fn valid_utc_second(bytes: &[u8]) -> bool {
    let &[
        ref date @ ..,
        b'T' | b' ',
        h1,
        h2,
        b':',
        m1,
        m2,
        b':',
        s1,
        s2,
        b'Z' | b'z',
    ] = bytes
    else {
        return false;
    };
    valid_short_date(date)
        && two_digits(h1, h2).is_some_and(|n| n < 24)
        && two_digits(m1, m2).is_some_and(|n| n < 60)
        && two_digits(s1, s2).is_some_and(|n| n < 60)
}

struct CsvChunker<R> {
    reader: R,
    remainder: Vec<u8>,
    line: usize,
    delimiter: u8,
}

impl<R: Read> CsvChunker<R> {
    fn next_chunk(&mut self) -> io::Result<Option<(usize, Vec<u8>)>> {
        const CHUNK_BYTES: usize = 512 * 1024;
        let mut bytes = std::mem::take(&mut self.remainder);
        let line = self.line;
        let mut scanned = 0;
        let mut quoted = false;
        let mut field_start = true;
        let mut lines = 0;
        loop {
            let pos = bytes.len();
            bytes.resize(pos + CHUNK_BYTES, 0);
            let read = loop {
                match self.reader.read(&mut bytes[pos..]) {
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    result => break result?,
                }
            };
            bytes.truncate(pos + read);
            if read == 0 {
                return Ok((!bytes.is_empty()).then_some((line, bytes)));
            }
            if scanned == 0 && !bytes.contains(&b'"') && !bytes.contains(&b'\r') {
                if let Some(end) = bytes.iter().rposition(|&b| b == b'\n') {
                    self.remainder = bytes.split_off(end + 1);
                    self.line += bytes.iter().filter(|&&b| b == b'\n').count();
                    return Ok(Some((line, bytes)));
                }
                field_start = bytes.last() == Some(&self.delimiter);
                scanned = bytes.len();
                continue;
            }
            let mut boundary = None;
            while scanned < bytes.len() {
                let byte = bytes[scanned];
                if byte == b'"' && quoted || byte == b'\r' && !quoted {
                    let Some(&next) = bytes.get(scanned + 1) else {
                        break;
                    };
                    if byte == b'"' {
                        if next == b'"' {
                            scanned += 2;
                            continue;
                        }
                        quoted = false;
                    } else {
                        scanned += usize::from(next == b'\n');
                        lines += 1;
                        boundary = Some((scanned + 1, lines));
                        field_start = true;
                    }
                } else if quoted {
                    lines += usize::from(byte == b'\n');
                } else {
                    quoted = byte == b'"' && field_start;
                    field_start = byte == self.delimiter || byte == b'\n';
                    if byte == b'\n' {
                        lines += 1;
                        boundary = Some((scanned + 1, lines));
                    }
                }
                scanned += 1;
            }
            if let Some((end, line_count)) = boundary {
                self.remainder = bytes.split_off(end);
                self.line += line_count;
                return Ok(Some((line, bytes)));
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct CsvScanOptions {
    pub delimiter: u8,
    pub batch_size: usize,
    pub read: CsvReadOptions,
    pub collect_bad: bool,
}

pub fn scan_csv_morsels<R: Read, T: Send + 'static>(
    reader: R,
    schema: &TableTy,
    projection: &[String],
    options: CsvScanOptions,
    pool: &crate::vm::morsel::MorselPool,
    transform: impl Fn(VmTable, TableVal) -> T + Send + Sync + 'static,
    consume: impl FnMut(T) -> Result<(), String>,
) -> Result<(), String> {
    scan_csv_chunks(
        reader,
        schema.into(),
        projection,
        options,
        pool,
        None,
        move |table, bad, _| transform(table, bad),
        consume,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared scan orchestration also handles inference widening"
)]
pub(crate) fn scan_csv_chunks<R: Read, T: Send + 'static>(
    reader: R,
    input: super::InputSchema<'_>,
    projection: &[String],
    options: CsvScanOptions,
    pool: &crate::vm::morsel::MorselPool,
    inferred: Option<Vec<(InferredTy, bool)>>,
    transform: impl Fn(VmTable, TableVal, Option<Vec<(InferredTy, bool)>>) -> T + Send + Sync + 'static,
    mut consume: impl FnMut(T) -> Result<(), String>,
) -> Result<(), String> {
    let schema = input.table;
    let mut reader = CsvBatchReader::new(
        BufReader::with_capacity(512 * 1024, reader),
        options.delimiter,
    );
    let Some(header) = reader.next_record().map_err(|e| e.to_string())? else {
        return Ok(());
    };
    let positional_header;
    let header = if inferred.is_some() && header.fields.len() == schema.cols.len() {
        positional_header = CsvRecord {
            fields: schema.cols.iter().map(|c| c.name.clone()).collect(),
            ..header
        };
        &positional_header
    } else {
        &header
    };
    let scan = std::sync::Arc::new(CsvScan::new(
        input,
        header,
        projection,
        options.batch_size,
        options.read,
        Vec::new(),
        options.collect_bad,
    )?);
    let transform = std::sync::Arc::new(transform);
    let replay = Cursor::new(reader.pending[reader.pending_pos..reader.pending_len].to_vec());
    let replay = replay.chain(reader.reader);
    let mut chunker = CsvChunker {
        reader: replay,
        remainder: Vec::new(),
        line: reader.line_no,
        delimiter: options.delimiter,
    };
    let mut tasks = pool.ordered();
    while let Some((line_no, bytes)) = chunker.next_chunk().map_err(|e| e.to_string())? {
        let scan = std::sync::Arc::clone(&scan);
        let transform = std::sync::Arc::clone(&transform);
        let mut inferred = inferred.clone();
        if let Some(value) = tasks
            .submit(move || {
                let plain = if bytes.contains(&b'"')
                    || bytes.contains(&b'\r')
                    || !options.delimiter.is_ascii()
                {
                    None
                } else {
                    std::str::from_utf8(&bytes).ok()
                };
                let mut reader = CsvBatchReader::new(Cursor::new(&bytes), options.delimiter);
                reader.line_no = line_no;
                reader.started = true;
                reader.set_preserve_empty_lines(scan.preserve_empty_lines);
                let result = if let Some(types) = inferred.as_deref_mut() {
                    scan.decode::<_, true>(&mut reader, |_, _| true, Some(types), plain)
                } else {
                    scan.decode::<_, false>(&mut reader, |_, _| true, None, plain)
                };
                result.map(|(table, bad)| transform(table, bad, inferred))
            })
            .map_err(|e| e.to_string())?
        {
            consume(value?)?;
        }
    }
    while let Some(value) = tasks.receive().map_err(|e| e.to_string())? {
        consume(value?)?;
    }
    Ok(())
}

pub(crate) fn read_csv_positional_to_vm_table<R, F>(
    reader: R,
    specs: &[ColSpec],
    delimiter: u8,
    batch_size: usize,
    max_rows: usize,
    mut cell_slot: F,
) -> Result<Option<VmTable>, String>
where
    R: Read,
    F: FnMut(usize, &str) -> Option<CsvRowSlot>,
{
    let mut batch_reader =
        CsvBatchReader::new(BufReader::with_capacity(64 * 1024, reader), delimiter);
    let header = batch_reader.next_record().map_err(|e| e.to_string())?;
    if header.is_some_and(|h| h.fields.len() == 1) {
        batch_reader.set_preserve_empty_lines(true);
    }

    let chunk = batch_size.clamp(1, usize::from(u16::MAX));
    let col_bufs: Vec<(CsvColBuf, Option<NullBitmapBuilder>)> = specs
        .iter()
        .map(|s| CsvColBuf::new_for_scalar(&s.ty, chunk))
        .collect();
    let mut building = Some((col_bufs, Vec::new()));
    let mut cur_len = 0usize;
    let mut rows = 0usize;

    let mut scratch_line = String::with_capacity(256);
    let mut scratch_ranges: Vec<(usize, usize)> = Vec::with_capacity(specs.len().max(8));
    let mut scratch_fallback: Option<CsvRecord> = None;
    let mut row_slots: Vec<CsvRowSlot> = Vec::with_capacity(specs.len());

    while rows < max_rows
        && batch_reader
            .next_record_fast(
                &mut scratch_line,
                &mut scratch_ranges,
                &mut scratch_fallback,
            )
            .map_err(|e| e.to_string())?
            .is_some()
    {
        rows += 1;
        let field = |idx: usize| {
            csv_field(&scratch_fallback, &scratch_line, &scratch_ranges, idx).unwrap_or("")
        };
        row_slots.clear();
        for ci in 0..specs.len() {
            match cell_slot(ci, field(ci)) {
                Some(slot) => row_slots.push(slot),
                None => building = None,
            }
        }
        if let Some((col_bufs, batches)) = &mut building {
            commit_csv_row(col_bufs, &mut row_slots, field);
            cur_len += 1;
            if cur_len >= chunk {
                flush_csv_batch(specs, col_bufs, &mut cur_len, chunk, batches);
            }
        }
    }

    Ok(building.map(|(mut col_bufs, mut batches)| {
        flush_csv_batch(specs, &mut col_bufs, &mut cur_len, chunk, &mut batches);
        VmTable {
            cols: specs.to_vec(),
            batches,
        }
    }))
}

fn is_pure_negative_decimal(s: &str) -> bool {
    let Some(rest) = s.strip_prefix('-') else {
        return false;
    };
    if let Some((int_part, frac_part)) = rest.split_once('.') {
        !int_part.is_empty()
            && int_part.bytes().all(|b| b.is_ascii_digit())
            && !frac_part.is_empty()
            && frac_part.bytes().all(|b| b.is_ascii_digit())
    } else {
        !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
    }
}

/// Sanitize a CSV cell string against spreadsheet formula injection (`=`, `+`, `-`, `@`, `\t`, `\r`).
///
/// Pure negative decimal literals (e.g., `"-42"`, `"-3.14"`) are preserved unchanged; any other cell
/// starting with `=`, `+`, `-`, `@`, `\t`, or `\r` — or whose `trim_start()` starts with `=`, `+`,
/// `-`, or `@` — is prefixed with a single leading `'`.
#[must_use]
pub fn sanitize_csv_formula_cell(cell: &str) -> Cow<'_, str> {
    if cell.is_empty() || is_pure_negative_decimal(cell) {
        return Cow::Borrowed(cell);
    }
    let raw_trigger = matches!(
        cell.as_bytes()[0],
        b'=' | b'+' | b'-' | b'@' | b'\t' | b'\r'
    );
    let trimmed_trigger = cell
        .trim_start()
        .as_bytes()
        .first()
        .is_some_and(|&b| matches!(b, b'=' | b'+' | b'-' | b'@'));
    if raw_trigger || trimmed_trigger {
        let mut out = String::with_capacity(cell.len() + 1);
        out.push('\'');
        out.push_str(cell);
        Cow::Owned(out)
    } else {
        Cow::Borrowed(cell)
    }
}

fn push_csv_text_cell(out: &mut String, text: &str, delimiter: u8, sanitize_formulas: bool) {
    if sanitize_formulas {
        let san = sanitize_csv_formula_cell(text);
        push_csv_escaped(out, &san, delimiter);
    } else {
        push_csv_escaped(out, text, delimiter);
    }
}

fn push_val_csv_cell(out: &mut String, cell: &Val, delimiter: u8, sanitize_formulas: bool) {
    match cell {
        Val::OptNone => {}
        Val::OptSome(inner) => push_val_csv_cell(out, inner, delimiter, sanitize_formulas),
        Val::Text(s) => push_csv_text_cell(out, s, delimiter, sanitize_formulas),
        Val::Bytes(bs) => match std::str::from_utf8(bs) {
            Ok(s) => push_csv_text_cell(out, s, delimiter, sanitize_formulas),
            Err(_) => out.push_str(&to_hex_lower(bs)),
        },
        Val::Unit
        | Val::Bool(_)
        | Val::Int(_)
        | Val::Decimal(_)
        | Val::Float(_)
        | Val::Date(_)
        | Val::Timestamp(_)
        | Val::Duration(_) => {
            let rendered = render_csv_cell(cell);
            push_csv_escaped(out, &rendered, delimiter);
        }
        other => {
            let rendered = render_csv_cell(other);
            push_csv_text_cell(out, &rendered, delimiter, sanitize_formulas);
        }
    }
}

/// Append a single columnar batch cell directly into `line` in RFC 4180 CSV/TSV format,
/// matching [`render_csv_cell`] + [`push_csv_escaped`] byte-for-byte with zero per-cell allocation.
fn push_column_csv_cell(
    out: &mut String,
    col: &Column,
    row: usize,
    delimiter: u8,
    sanitize_formulas: bool,
) {
    if let Some(bm) = &col.validity
        && !bm.is_valid(row)
    {
        return;
    }
    match &col.data {
        ColumnData::Unit(_) => out.push_str("Unit"),
        ColumnData::Bool(v) => out.push_str(if v[row] != 0 { "true" } else { "false" }),
        ColumnData::Int(v) => {
            let _ = write!(out, "{}", v[row]);
        }
        ColumnData::Decimal(v) => render_decimal_i128_into(out, v[row]),
        ColumnData::Float(v) => {
            let fv = Float64::from_bits(v[row]).to_f64();
            if fv.is_finite() {
                let _ = write!(out, "{fv}");
            }
        }
        ColumnData::Text { .. } => {
            if let Some(s) = col.data.text_at(row) {
                push_csv_text_cell(out, s, delimiter, sanitize_formulas);
            }
        }
        ColumnData::Bytes { .. } => {
            if let Some(bs) = col.data.bytes_at(row) {
                match std::str::from_utf8(bs) {
                    Ok(s) => push_csv_text_cell(out, s, delimiter, sanitize_formulas),
                    Err(_) => {
                        let hex = to_hex_lower(bs);
                        out.push_str(&hex);
                    }
                }
            }
        }
        ColumnData::Date(v) => out.push_str(&format_iso_date(v[row])),
        ColumnData::Timestamp(v) => out.push_str(&format_iso_timestamp(v[row])),
        ColumnData::Duration(v) => {
            let _ = write!(out, "duration({})", v[row]);
        }
        ColumnData::Generic(v) => {
            push_val_csv_cell(out, &v[row], delimiter, sanitize_formulas);
        }
    }
}

/// Stream a columnar [`VmTable`] as RFC 4180 CSV/TSV directly to any [`Write`] sink
/// without materializing row-wise [`TableVal`] rows.
///
/// # Errors
/// Returns any underlying I/O error.
pub fn write_csv_vm_table<W: Write>(writer: &mut W, vm: &VmTable, delimiter: u8) -> io::Result<()> {
    write_csv_vm_table_with_options(writer, vm, delimiter, false)
}

/// Stream a columnar [`VmTable`] as RFC 4180 CSV/TSV with optional CSV formula sanitization.
///
/// # Errors
/// Returns any underlying I/O error.
pub fn write_csv_vm_table_with_options<W: Write>(
    writer: &mut W,
    vm: &VmTable,
    delimiter: u8,
    sanitize_formulas: bool,
) -> io::Result<()> {
    let delim = delimiter as char;
    let mut line = String::with_capacity(256);
    for (i, c) in vm.cols.iter().enumerate() {
        if i > 0 {
            line.push(delim);
        }
        push_csv_text_cell(&mut line, &c.name, delimiter, sanitize_formulas);
    }
    line.push('\n');
    writer.write_all(line.as_bytes())?;

    for batch in &vm.batches {
        if batch.is_empty() {
            continue;
        }
        match &batch.selection {
            Some(sel) => {
                for &r_u16 in sel {
                    let r = usize::from(r_u16);
                    line.clear();
                    for (i, col) in batch.cols.iter().enumerate() {
                        if i > 0 {
                            line.push(delim);
                        }
                        push_column_csv_cell(&mut line, col, r, delimiter, sanitize_formulas);
                    }
                    line.push('\n');
                    writer.write_all(line.as_bytes())?;
                }
            }
            None => {
                for r in 0..batch.len {
                    line.clear();
                    for (i, col) in batch.cols.iter().enumerate() {
                        if i > 0 {
                            line.push(delim);
                        }
                        push_column_csv_cell(&mut line, col, r, delimiter, sanitize_formulas);
                    }
                    line.push('\n');
                    writer.write_all(line.as_bytes())?;
                }
            }
        }
    }
    Ok(())
}

/// Format a columnar [`VmTable`] as RFC 4180 CSV text directly from columnar batches.
#[must_use]
pub fn format_csv_vm_table(vm: &VmTable, delimiter: u8) -> String {
    format_csv_vm_table_with_options(vm, delimiter, false)
}

/// Format a columnar [`VmTable`] as RFC 4180 CSV text with optional CSV formula sanitization.
#[must_use]
pub fn format_csv_vm_table_with_options(
    vm: &VmTable,
    delimiter: u8,
    sanitize_formulas: bool,
) -> String {
    let mut buf = Vec::new();
    let _ = write_csv_vm_table_with_options(&mut buf, vm, delimiter, sanitize_formulas);
    String::from_utf8(buf).unwrap_or_default()
}

/// Stream a [`TableVal`] as RFC 4180 CSV/TSV directly to any [`Write`] sink.
///
/// # Errors
/// Returns any underlying I/O error.
pub fn write_csv_table<W: Write>(writer: &mut W, tv: &TableVal, delimiter: u8) -> io::Result<()> {
    write_csv_table_with_options(writer, tv, delimiter, false)
}

/// Stream a [`TableVal`] as RFC 4180 CSV/TSV with optional CSV formula sanitization.
///
/// # Errors
/// Returns any underlying I/O error.
pub fn write_csv_table_with_options<W: Write>(
    writer: &mut W,
    tv: &TableVal,
    delimiter: u8,
    sanitize_formulas: bool,
) -> io::Result<()> {
    let delim = delimiter as char;
    let mut line = String::new();
    for (i, c) in tv.cols.iter().enumerate() {
        if i > 0 {
            line.push(delim);
        }
        push_csv_text_cell(&mut line, &c.name, delimiter, sanitize_formulas);
    }
    line.push('\n');
    writer.write_all(line.as_bytes())?;

    for row in &tv.rows {
        line.clear();
        for (i, cell) in row.cells.iter().enumerate() {
            if i > 0 {
                line.push(delim);
            }
            push_val_csv_cell(&mut line, cell, delimiter, sanitize_formulas);
        }
        line.push('\n');
        writer.write_all(line.as_bytes())?;
    }
    Ok(())
}

/// Format a [`TableVal`] as RFC 4180 CSV text.
#[must_use]
pub fn format_csv_table(tv: &TableVal, delimiter: u8) -> String {
    format_csv_table_with_options(tv, delimiter, false)
}

/// Format a [`TableVal`] as RFC 4180 CSV text with optional CSV formula sanitization.
#[must_use]
pub fn format_csv_table_with_options(
    tv: &TableVal,
    delimiter: u8,
    sanitize_formulas: bool,
) -> String {
    let mut buf = Vec::new();
    let _ = write_csv_table_with_options(&mut buf, tv, delimiter, sanitize_formulas);
    String::from_utf8(buf).unwrap_or_default()
}

/// Render a single [`Val`] cell for CSV/TSV output.
#[must_use]
pub fn render_csv_cell(v: &Val) -> String {
    match v {
        Val::OptNone => String::new(),
        Val::OptSome(inner) => render_csv_cell(inner),
        Val::Text(s) => s.clone(),
        Val::Float(f) => {
            let fv = f.to_f64();
            if fv.is_finite() {
                format!("{fv}")
            } else {
                String::new()
            }
        }
        Val::Bytes(bs) => match std::str::from_utf8(bs) {
            Ok(s) => s.to_string(),
            Err(_) => to_hex_lower(bs),
        },
        Val::Date(d) => d
            .to_i64()
            .map_or_else(|| d.to_string(), crate::formats::time::format_iso_date),
        Val::Timestamp(ts) => ts.to_i64().map_or_else(
            || ts.to_string(),
            crate::formats::time::format_iso_timestamp,
        ),
        other => crate::oracle::value::render_public_val(other),
    }
}

/// Append a single RFC 4180-escaped field to `out`.
pub fn push_csv_escaped(out: &mut String, field: &str, delimiter: u8) {
    let needs_quote = field
        .bytes()
        .any(|b| b == delimiter || b == b'"' || b == b'\n' || b == b'\r');
    if needs_quote {
        out.push('"');
        for ch in field.chars() {
            if ch == '"' {
                out.push('"');
            }
            out.push(ch);
        }
        out.push('"');
    } else {
        out.push_str(field);
    }
}

pub(crate) fn scan_plain_file<
    T: Send + 'static,
    W: Fn(&str) -> Option<T> + Send + Sync + 'static,
>(
    path: &std::path::Path,
    delimiter: u8,
    pool: &crate::vm::morsel::MorselPool,
    make_worker: impl FnOnce(&CsvRecord) -> Option<W>,
    mut consume: impl FnMut(T) -> Result<(), String>,
) -> Result<bool, String> {
    use std::fs::File;
    use std::io::Seek;
    use std::os::unix::fs::FileExt;
    use std::sync::Arc;

    const RANGE: u64 = 1024 * 1024;
    const OVERLAP: u64 = 16 * 1024;
    if !delimiter.is_ascii() {
        return Ok(false);
    }
    let file = File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() {
        return Ok(false);
    }
    let len = meta.len();
    let mut header_reader = CsvBatchReader::new(BufReader::new(file), delimiter);
    let Some(header) = header_reader.next_record().map_err(|e| e.to_string())? else {
        return Ok(false);
    };
    if header.raw_line.contains('"') || header_reader.pending_pos != header_reader.pending_len {
        return Ok(false);
    }
    let start = header_reader
        .reader
        .stream_position()
        .map_err(|e| e.to_string())?;
    let Some(worker) = make_worker(&header) else {
        return Ok(false);
    };
    let file = Arc::new(header_reader.reader.into_inner());
    let worker = Arc::new(worker);
    let mut tasks = pool.ordered();
    let mut cursor = start;
    while cursor < len {
        let end = (cursor + RANGE).min(len);
        let tail = (end + OVERLAP).min(len);
        let file = Arc::clone(&file);
        let worker = Arc::clone(&worker);
        let result = tasks
            .submit(move || {
                let mut bytes = vec![0; (tail - cursor) as usize];
                file.read_exact_at(&mut bytes, cursor).ok()?;
                let left = if cursor == start {
                    0
                } else {
                    bytes.iter().position(|&b| b == b'\n')? + 1
                };
                let right = if end == len {
                    bytes.len()
                } else {
                    let offset = (end - cursor) as usize;
                    offset + bytes[offset..].iter().position(|&b| b == b'\n')? + 1
                };
                let bytes = bytes.get(left..right)?;
                if bytes.contains(&b'"') || bytes.contains(&b'\r') {
                    return None;
                }
                worker(std::str::from_utf8(bytes).ok()?)
            })
            .map_err(|e| e.to_string())?;
        if let Some(result) = result {
            let Some(value) = result else {
                return Ok(false);
            };
            consume(value)?;
        }
        cursor = end;
    }
    while let Some(result) = tasks.receive().map_err(|e| e.to_string())? {
        let Some(value) = result else {
            return Ok(false);
        };
        consume(value)?;
    }
    let after = file.metadata().map_err(|e| e.to_string())?;
    Ok(after.len() == len && after.modified().ok() == meta.modified().ok())
}

type PlainCounts = (usize, std::collections::HashMap<String, usize>);

pub(crate) fn plain_count_worker(
    scan: &crate::vm::morsel::CountScan<'_>,
    keys: &[String],
    header: &CsvRecord,
) -> Option<impl Fn(&str) -> Option<PlainCounts> + use<>> {
    let key_name = match keys {
        [] => None,
        [key] => Some(key),
        _ => return None,
    };
    let key = match key_name {
        None => None,
        Some(name) => {
            let ci = scan
                .input
                .table
                .cols
                .iter()
                .position(|c| &c.name == name && c.ty == ScalarTy::Text)?;
            Some(ci)
        }
    };
    let layout: Vec<_> = if scan.inferred.is_some() {
        if header.fields.len() != scan.input.table.cols.len() {
            return None;
        }
        (0..header.fields.len()).collect()
    } else {
        csv_column_indices(scan.input, header).ok()?
    };
    let mut columns = layout
        .into_iter()
        .enumerate()
        .map(|(i, idx)| {
            (
                idx,
                scan.input.table.cols[i].ty.clone(),
                scan.inferred.as_ref().map(|v| v[i]),
                key == Some(i),
            )
        })
        .collect::<Vec<_>>();
    columns.sort_unstable_by_key(|c| c.0);
    let contiguous = columns.iter().enumerate().all(|(i, c)| i == c.0);
    let delimiter = scan.options.delimiter as char;
    let read = scan.options.read;
    let preserve_empty = header.fields.len() == 1;
    let infer = scan.inferred.is_some();
    Some(move |text: &str| {
        let mut counts = std::collections::HashMap::<&str, usize>::new();
        let mut total = 0;
        'rows: for line in text.lines() {
            if line.is_empty() && !preserve_empty {
                continue;
            }
            let mut fields = line.split(delimiter);
            let mut next = 0;
            let mut group = "";
            for (idx, ty, inferred, is_key) in &columns {
                let raw = if contiguous {
                    fields.next()
                } else {
                    fields.nth(idx.checked_sub(next)?)
                };
                next = idx + 1;
                if let Some((inferred, nullable)) = inferred {
                    let raw = raw.unwrap_or("");
                    if !(raw.is_empty() && *nullable
                        || !raw.is_empty() && fast_inferred_cell(raw.as_bytes(), *inferred))
                    {
                        let text = raw.trim();
                        if text.is_empty() {
                            if !nullable {
                                return None;
                            }
                        } else if fitting_slot(*inferred, text, *idx).is_none() {
                            return None;
                        }
                    }
                    if *is_key {
                        group = raw;
                    }
                } else {
                    let Some(raw) = raw else { continue 'rows };
                    if !fast_csv_cell(raw, ty)
                        && parse_csv_cell_slot_with_options(raw, *idx, ty, read).is_err()
                    {
                        continue 'rows;
                    }
                    if *is_key {
                        group = raw;
                    }
                }
            }
            total += 1;
            if key.is_some() {
                *counts.entry(group).or_insert(0) += 1
            }
        }
        if infer && !contiguous {
            return None;
        }
        Some((
            total,
            counts.into_iter().map(|(k, n)| (k.to_owned(), n)).collect(),
        ))
    })
}
