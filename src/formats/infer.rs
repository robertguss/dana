//! Streaming type-lattice schema inference for `dana infer-schema`.
//!
//! Reads CSV, TSV, or JSONL (including transparent `.gz` and `.zst` decompression) and infers
//! a canonical Dana `schema` declaration over the join semilattice:
//! `Empty -> Bool | Int -> Decimal -> Float | Date | Timestamp -> Text`
//! while tracking nullability (`T?`) and conservative PII column-name hints.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::io::{BufReader, Read};
use std::path::Path;

use crate::core::bigint::BigInt;
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TableTy, TagSet};
use crate::formats::compress::{open_auto_decoded_file, strip_compression_ext};
use crate::formats::csv::{
    CSV_BATCH_SIZE, CsvBatchReader, CsvRowSlot, parse_csv_cell, read_csv_positional_to_vm_table,
};
use crate::formats::json::{
    JsonValue, JsonlBatchReader, json_value_to_dana, parse_json, to_json_compact,
};
use crate::formats::pii_scan::{
    ColumnPiiScanner, DEFAULT_PII_CONFIDENCE, PiiFinding, scan_column_name,
};
use crate::formats::time::{
    MICROS_PER_DAY, parse_decimal_bigint_strict, parse_decimal_i128, parse_iso_date,
    parse_iso_timestamp,
};
use crate::oracle::value::{TableRow, TableVal, Val};
use crate::vm::ops::VmTable;

const INSTANT_SAMPLE_ROWS: usize = 10_000;
pub(crate) const TAG_SCAN_VALUES: usize = 2048;

pub type RowCap<'a> = &'a dyn Fn(&InferredSchema) -> Option<usize>;

/// Input data format for schema inference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferFormat {
    Csv,
    Tsv,
    Jsonl,
}

impl InferFormat {
    /// Detect input format from path extension (stripping `.gz`/`.zst` first).
    #[must_use]
    pub fn from_path(path: &str) -> Self {
        let inner = strip_compression_ext(path).to_ascii_lowercase();
        if inner.ends_with(".tsv") {
            Self::Tsv
        } else if inner.ends_with(".jsonl") || inner.ends_with(".ndjson") {
            Self::Jsonl
        } else {
            Self::Csv
        }
    }
}

/// Inferred column type along the Dana scalar inference lattice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferredTy {
    Empty,
    Bool,
    Int,
    Decimal,
    Float,
    Date,
    Timestamp,
    Bytes,
    Text,
}

impl InferredTy {
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        if self == Self::Empty {
            return other;
        }
        if other == Self::Empty || self == other {
            return self;
        }
        match (self, other) {
            (Self::Int, Self::Decimal) | (Self::Decimal, Self::Int) => Self::Decimal,
            (Self::Int | Self::Decimal, Self::Float) | (Self::Float, Self::Int | Self::Decimal) => {
                Self::Float
            }
            (Self::Date, Self::Timestamp) | (Self::Timestamp, Self::Date) => Self::Timestamp,
            _ => Self::Text,
        }
    }

    #[must_use]
    pub const fn dana_name(self) -> &'static str {
        match self {
            Self::Empty | Self::Text => "Text",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Decimal => "Decimal",
            Self::Float => "Float",
            Self::Date => "Date",
            Self::Timestamp => "Timestamp",
            Self::Bytes => "Bytes",
        }
    }

    /// Convert to a Dana [`ScalarTy`], wrapping in [`ScalarTy::Option`] when `nullable` is `true`.
    #[must_use]
    pub fn to_scalar_ty(self, nullable: bool) -> ScalarTy {
        let base = match self {
            Self::Empty | Self::Text => ScalarTy::Text,
            Self::Bool => ScalarTy::Bool,
            Self::Int => ScalarTy::Int,
            Self::Decimal => ScalarTy::Decimal,
            Self::Float => ScalarTy::Float,
            Self::Date => ScalarTy::Date,
            Self::Timestamp => ScalarTy::Timestamp,
            Self::Bytes => ScalarTy::Bytes,
        };
        if nullable {
            ScalarTy::Option(Box::new(base))
        } else {
            base
        }
    }
}

/// Statistics and inferred type for a single column.
#[derive(Clone, Debug)]
pub struct InferredColumn {
    pub name: String,
    pub ty: InferredTy,
    pub nullable: bool,
    pub non_null_count: usize,
    pub pii_hint: bool,
    pub tags: Vec<String>,
    pub pii_findings: Vec<PiiFinding>,
    pub distinct_sample: Vec<String>,
    pub unique_in_sample: bool,
    pub numeric_min: Option<f64>,
    pub numeric_max: Option<f64>,
    pub renamed_from: Option<String>,
}

impl InferredColumn {
    #[must_use]
    pub fn from_header(raw: &str, name: String) -> Self {
        Self {
            renamed_from: (raw.trim() != name).then(|| raw.to_string()),
            ..Self::new(name)
        }
    }

    #[must_use]
    pub fn new(name: String) -> Self {
        Self {
            name,
            ty: InferredTy::Empty,
            nullable: false,
            non_null_count: 0,
            pii_hint: false,
            tags: Vec::new(),
            pii_findings: Vec::new(),
            distinct_sample: Vec::new(),
            unique_in_sample: false,
            numeric_min: None,
            numeric_max: None,
            renamed_from: None,
        }
    }
}

pub(crate) struct InferredColumnTracker {
    scanner: ColumnPiiScanner,
    max_samples: usize,
    observed_non_null: usize,
    distinct: HashSet<String>,
    distinct_overflow: bool,
    duplicate_seen: bool,
    numeric_min: Option<f64>,
    numeric_max: Option<f64>,
}

impl InferredColumnTracker {
    pub(crate) fn new(name: &str, max_samples: usize) -> Self {
        Self {
            scanner: ColumnPiiScanner::new(name, max_samples),
            max_samples,
            observed_non_null: 0,
            distinct: HashSet::new(),
            distinct_overflow: false,
            duplicate_seen: false,
            numeric_min: None,
            numeric_max: None,
        }
    }

    pub(crate) fn observe(&mut self, raw: Option<&str>, classified: Option<InferredTy>) {
        let numeric = raw.and_then(|text| text.trim().parse::<f64>().ok());
        self.observe_with_numeric(raw, classified, numeric);
    }

    pub(crate) fn observe_with_numeric(
        &mut self,
        raw: Option<&str>,
        classified: Option<InferredTy>,
        numeric: Option<f64>,
    ) {
        self.scanner.observe(raw.unwrap_or(""));
        let Some(text) = raw else {
            return;
        };
        if classified.is_none() || text.trim().is_empty() {
            return;
        }
        self.observed_non_null += 1;
        if self.observed_non_null <= self.max_samples {
            if !(self.distinct_overflow && self.duplicate_seen) {
                if !self.distinct.insert(text.to_string()) {
                    self.duplicate_seen = true;
                    if self.distinct_overflow {
                        self.distinct.clear();
                    }
                } else if self.distinct.len() > 16 {
                    self.distinct_overflow = true;
                }
            }
        } else {
            self.distinct_overflow = true;
            self.distinct.clear();
        }
        if matches!(
            classified,
            Some(InferredTy::Int | InferredTy::Decimal | InferredTy::Float)
        ) && let Some(n) = numeric
            && n.is_finite()
        {
            self.numeric_min = Some(self.numeric_min.map_or(n, |m| m.min(n)));
            self.numeric_max = Some(self.numeric_max.map_or(n, |m| m.max(n)));
        }
    }

    pub(crate) fn finish(self, col: &mut InferredColumn, rows_sampled: usize) {
        let scan = self.scanner.finish();
        col.tags = scan
            .tag_names(DEFAULT_PII_CONFIDENCE)
            .into_iter()
            .map(str::to_string)
            .collect();
        col.pii_findings = scan.findings;
        col.pii_hint = !col.tags.is_empty();
        col.unique_in_sample = rows_sampled >= 5
            && !col.nullable
            && col.non_null_count == rows_sampled
            && !self.duplicate_seen;
        if col.tags.is_empty() {
            if !self.distinct_overflow {
                col.distinct_sample = self.distinct.iter().cloned().collect();
                col.distinct_sample.sort();
            }
            col.numeric_min = self.numeric_min;
            col.numeric_max = self.numeric_max;
        }
    }
}

pub(crate) fn json_inference_text(v: &JsonValue) -> Option<String> {
    match v {
        JsonValue::Null => None,
        JsonValue::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
        JsonValue::Number(raw) => Some(raw.clone()),
        JsonValue::Str(s) => Some(s.clone()),
        JsonValue::Array(_) | JsonValue::Object(_) => Some(to_json_compact(v)),
    }
}

/// Full inferred schema summary.
#[derive(Clone, Debug)]
pub struct InferredSchema {
    pub name: String,
    pub rows_sampled: usize,
    pub cols: Vec<InferredColumn>,
}

impl InferredSchema {
    /// Render canonical formatted Dana `schema <Name> ... end` source code.
    #[must_use]
    pub fn render_dana(&self) -> String {
        self.render_dana_with_hints(false)
    }

    /// Render canonical Dana source, optionally including inferred low-risk constraints.
    #[must_use]
    pub fn render_dana_with_hints(&self, include_hints: bool) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "schema {}", self.name);
        for c in &self.cols {
            let opt = if c.nullable { "?" } else { "" };
            let tags = if c.tags.is_empty() {
                if c.pii_hint {
                    " [pii]".to_string()
                } else {
                    String::new()
                }
            } else {
                format!(" [{}]", c.tags.join(", "))
            };
            let constraint = if include_hints {
                inferred_constraint(c)
            } else {
                String::new()
            };
            let _ = writeln!(
                out,
                "  {}: {}{opt}{tags}{constraint}",
                c.name,
                c.ty.dana_name()
            );
        }
        out.push_str("end\n");
        out
    }

    /// Build an untagged [`TableTy`] suitable for public schema rendering.
    #[must_use]
    pub fn to_public_table_ty(&self) -> TableTy {
        self.build_table_ty(false)
    }

    /// Build a [`TableTy`] preserving conservative `[pii]` inference hints.
    #[must_use]
    pub fn to_tagged_table_ty(&self) -> TableTy {
        self.build_table_ty(true)
    }

    fn build_table_ty(&self, preserve_pii: bool) -> TableTy {
        TableTy {
            cols: self
                .cols
                .iter()
                .map(|c| ColSpec {
                    name: c.name.clone(),
                    ty: c.ty.to_scalar_ty(c.nullable),
                    tags: if preserve_pii {
                        if c.tags.is_empty() {
                            if c.pii_hint {
                                TagSet::singleton("pii")
                            } else {
                                TagSet::empty()
                            }
                        } else {
                            TagSet::of_list(c.tags.clone())
                        }
                    } else {
                        TagSet::empty()
                    },
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                })
                .collect(),
            ..TableTy::default()
        }
    }
}

pub(crate) fn dana_string_literal(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    out.push('"');
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out.replace("#{", "\\#{")
}

fn inferred_constraint(c: &InferredColumn) -> String {
    if !c.tags.is_empty() || c.nullable || c.non_null_count < 5 {
        return String::new();
    }
    if matches!(
        c.ty,
        InferredTy::Int | InferredTy::Decimal | InferredTy::Float
    ) && c.numeric_min.is_some_and(|min| min >= 0.0)
    {
        let zero = if c.ty == InferredTy::Float {
            "0.0"
        } else {
            "0"
        };
        return format!(" where . >= {zero}");
    }
    if c.ty == InferredTy::Text
        && (2..=8).contains(&c.distinct_sample.len())
        && c.distinct_sample.len() * 3 <= c.non_null_count
    {
        let vals = c
            .distinct_sample
            .iter()
            .map(|v| dana_string_literal(v))
            .collect::<Vec<_>>()
            .join(", ");
        return format!(" where .in?([{vals}])");
    }
    String::new()
}

fn has_leading_zero_int(s: &str) -> bool {
    let digits = s
        .strip_prefix('-')
        .or_else(|| s.strip_prefix('+'))
        .unwrap_or(s);
    digits.len() > 1 && digits.starts_with('0') && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Classify a raw text cell along the Dana scalar inference lattice (`None` for empty/null).
#[must_use]
pub fn classify_text_cell(raw: &str) -> Option<InferredTy> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let lower = trimmed.to_ascii_lowercase();
    if matches!(lower.as_str(), "true" | "false") {
        return Some(InferredTy::Bool);
    }
    if parse_iso_date(trimmed).is_ok() {
        return Some(InferredTy::Date);
    }
    if parse_iso_timestamp(trimmed).is_ok() {
        return Some(InferredTy::Timestamp);
    }
    // Preserve leading-zero codes (e.g. ZIP codes `00123`) as Text rather than Int.
    if has_leading_zero_int(trimmed) {
        return Some(InferredTy::Text);
    }
    if trimmed.parse::<i64>().is_ok() {
        return Some(InferredTy::Int);
    }
    if parse_decimal_bigint_strict(trimmed).is_ok() {
        return Some(InferredTy::Decimal);
    }
    if let Ok(f) = trimmed.parse::<f64>()
        && f.is_finite()
    {
        return Some(InferredTy::Float);
    }
    Some(InferredTy::Text)
}

fn classify_json_value(v: &JsonValue) -> Option<InferredTy> {
    match v {
        JsonValue::Null => None,
        JsonValue::Bool(_) => Some(InferredTy::Bool),
        JsonValue::Number(raw) => {
            if raw.parse::<i64>().is_ok() {
                Some(InferredTy::Int)
            } else if parse_decimal_bigint_strict(raw).is_ok() {
                Some(InferredTy::Decimal)
            } else {
                Some(InferredTy::Float)
            }
        }
        JsonValue::Str(s) => {
            if parse_iso_date(s).is_ok() {
                Some(InferredTy::Date)
            } else if parse_iso_timestamp(s).is_ok() {
                Some(InferredTy::Timestamp)
            } else {
                Some(InferredTy::Text)
            }
        }
        JsonValue::Array(_) | JsonValue::Object(_) => Some(InferredTy::Text),
    }
}

fn is_dana_keyword(name: &str) -> bool {
    matches!(
        name,
        "module"
            | "expose"
            | "use"
            | "tag"
            | "schema"
            | "struct"
            | "enum"
            | "const"
            | "fn"
            | "var"
            | "if"
            | "else"
            | "case"
            | "for"
            | "in"
            | "while"
            | "break"
            | "continue"
            | "return"
            | "try"
            | "and"
            | "or"
            | "not"
            | "is"
            | "true"
            | "false"
            | "none"
            | "stop"
            | "promise"
            | "examples"
            | "test"
            | "assert"
            | "table"
            | "where"
            | "end"
            | "as"
    )
}

/// Sanitize an arbitrary column header into a valid lowercase Dana identifier.
#[must_use]
pub fn sanitize_col_name(raw: &str, idx: usize) -> String {
    let mut s = String::new();
    for ch in raw.trim().chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch.to_ascii_lowercase());
        } else if matches!(ch, '_' | '-' | ' ' | '.') && !s.ends_with('_') {
            s.push('_');
        }
    }
    let trimmed = s.trim_matches('_');
    if trimmed.is_empty() || trimmed.as_bytes()[0].is_ascii_digit() {
        format!("col_{}", idx + 1)
    } else if is_dana_keyword(trimmed) {
        format!("{trimmed}_col")
    } else {
        trimmed.to_string()
    }
}

/// Heuristic check for column names that typically hold personally identifiable information.
#[must_use]
pub fn looks_like_pii_column(name: &str) -> bool {
    !scan_column_name(name).is_empty()
}

fn infer_csv_sample<R: Read>(
    reader: R,
    schema_name: &str,
    delim: u8,
    sample_rows: usize,
    scan_values: usize,
) -> Result<Option<InferredSchema>, String> {
    let mut csv_r = CsvBatchReader::new(BufReader::new(reader), delim);
    let Some(header) = csv_r.next_record().map_err(|e| e.to_string())? else {
        return Ok(None);
    };
    let mut seen_names = HashSet::new();
    let mut cols: Vec<InferredColumn> = header
        .fields
        .iter()
        .enumerate()
        .map(|(i, raw)| {
            let mut name = sanitize_col_name(raw, i);
            while !seen_names.insert(name.clone()) {
                name.push('_');
            }
            InferredColumn::from_header(raw, name)
        })
        .collect();
    let mut trackers: Vec<InferredColumnTracker> = cols
        .iter()
        .map(|c| InferredColumnTracker::new(&c.name, scan_values))
        .collect();

    if header.fields.len() == 1 {
        csv_r.set_preserve_empty_lines(true);
    }
    let mut rows_sampled = 0usize;
    while rows_sampled < sample_rows {
        let batch = csv_r
            .next_batch((sample_rows - rows_sampled).min(2048))
            .map_err(|e| e.to_string())?;
        if batch.is_empty() {
            break;
        }
        for rec in batch {
            rows_sampled += 1;
            for (ci, col) in cols.iter_mut().enumerate() {
                let raw = rec.fields.get(ci).map(String::as_str);
                let classified = raw.and_then(classify_text_cell);
                trackers[ci].observe(raw, classified);
                match classified {
                    None => col.nullable = true,
                    Some(t) => {
                        col.ty = col.ty.join(t);
                        col.non_null_count += 1;
                    }
                }
            }
        }
    }
    for (tracker, col) in trackers.into_iter().zip(cols.iter_mut()) {
        tracker.finish(col, rows_sampled);
    }
    Ok(Some(InferredSchema {
        name: schema_name.to_string(),
        rows_sampled,
        cols,
    }))
}

/// Infer a [`InferredSchema`] from a streaming reader up to `sample_rows` rows.
///
/// # Errors
/// Returns an error string on I/O, UTF-8, or empty/unparseable file errors.
pub fn infer_schema_from_reader<R: Read>(
    reader: R,
    schema_name: &str,
    format: InferFormat,
    sample_rows: usize,
) -> Result<InferredSchema, String> {
    let limit = sample_rows.max(1);
    match format {
        InferFormat::Csv | InferFormat::Tsv => {
            let delim = if format == InferFormat::Tsv {
                b'\t'
            } else {
                b','
            };
            infer_csv_sample(reader, schema_name, delim, limit, limit)?
                .ok_or_else(|| "cannot infer schema from empty CSV/TSV file".to_string())
        }
        InferFormat::Jsonl => {
            let mut jl_r = JsonlBatchReader::new(BufReader::new(reader));
            let mut cols: Vec<InferredColumn> = Vec::new();
            let mut trackers: Vec<InferredColumnTracker> = Vec::new();
            let mut rows_sampled = 0usize;

            while rows_sampled < limit {
                let batch = jl_r
                    .next_batch((limit - rows_sampled).min(2048))
                    .map_err(|e| e.to_string())?;
                if batch.is_empty() {
                    break;
                }
                for line in batch {
                    let Ok(val) = parse_json(&line.raw_line) else {
                        continue;
                    };
                    let Some(entries) = val.as_object() else {
                        continue;
                    };
                    rows_sampled += 1;
                    let mut present = vec![false; cols.len()];
                    for (k, v) in entries {
                        let name = sanitize_col_name(k, cols.len());
                        let pos = if let Some(idx) = cols.iter().position(|c| c.name == name) {
                            idx
                        } else {
                            let idx = cols.len();
                            let mut col = InferredColumn::from_header(k, name);
                            col.nullable = rows_sampled > 1;
                            trackers.push(InferredColumnTracker::new(&col.name, limit));
                            cols.push(col);
                            present.push(false);
                            idx
                        };
                        present[pos] = true;
                        let classified = classify_json_value(v);
                        let raw_text = json_inference_text(v);
                        trackers[pos].observe(raw_text.as_deref(), classified);
                        match classified {
                            None => cols[pos].nullable = true,
                            Some(t) => {
                                cols[pos].ty = cols[pos].ty.join(t);
                                cols[pos].non_null_count += 1;
                            }
                        }
                    }
                    for (idx, seen) in present.into_iter().enumerate() {
                        if !seen {
                            cols[idx].nullable = true;
                        }
                    }
                }
            }
            if cols.is_empty() {
                return Err("cannot infer schema from empty or invalid JSONL file".to_string());
            }
            for (tracker, col) in trackers.into_iter().zip(cols.iter_mut()) {
                tracker.finish(col, rows_sampled);
            }
            Ok(InferredSchema {
                name: schema_name.to_string(),
                rows_sampled,
                cols,
            })
        }
    }
}

/// Infer a schema directly from a file path (transparently supporting `.gz` and `.zst`).
///
/// # Errors
/// Returns an error string if the file cannot be opened, decompressed, or inferred.
pub fn infer_schema_from_file(
    path: &Path,
    schema_name: &str,
    format_override: Option<InferFormat>,
    sample_rows: usize,
) -> Result<InferredSchema, String> {
    let reader = open_auto_decoded_file(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let format = format_override.unwrap_or_else(|| InferFormat::from_path(&path.to_string_lossy()));
    infer_schema_from_reader(reader, schema_name, format, sample_rows)
}

/// Derive a `CapCase` Dana schema identifier from a file path stem.
#[must_use]
pub fn default_schema_name_from_path(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let stripped = strip_compression_ext(&raw);
    let stem = Path::new(stripped)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("Record");
    let mut out = String::new();
    for part in stem.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for ch in chars {
                out.push(ch.to_ascii_lowercase());
            }
        }
    }
    if out.is_empty() || !out.as_bytes()[0].is_ascii_uppercase() {
        "Record".to_string()
    } else {
        out
    }
}

/// Read a CSV or TSV file without a pre-declared schema (used by REPL `untyped.read_csv`).
///
/// Infers column names and Dana scalar types across all rows, then materializes a typed
/// [`TableVal`] using those inferred column specs.
///
/// # Errors
/// Returns an error string on I/O, decompression, or empty/malformed CSV errors.
pub fn read_csv_file_untyped(
    path: &Path,
    schema_name: &str,
    delimiter_override: Option<u8>,
) -> Result<(InferredSchema, TableVal), String> {
    let fmt = match delimiter_override {
        Some(b'\t') => InferFormat::Tsv,
        Some(_) => InferFormat::Csv,
        None => InferFormat::from_path(&path.to_string_lossy()),
    };
    let delim = delimiter_override.unwrap_or(if fmt == InferFormat::Tsv { b'\t' } else { b',' });
    let reader = open_auto_decoded_file(path).map_err(|e| format!("{}: {e}", path.display()))?;
    read_csv_reader_untyped(reader, schema_name, delim, &path.display().to_string())
}

/// Read CSV/TSV bytes from an arbitrary reader without a pre-declared schema.
///
/// # Errors
/// Returns an error string on I/O or empty/malformed CSV errors.
pub fn read_csv_reader_untyped<R: Read>(
    reader: R,
    schema_name: &str,
    delim: u8,
    source_label: &str,
) -> Result<(InferredSchema, TableVal), String> {
    let mut csv_r = CsvBatchReader::new(BufReader::new(reader), delim);
    let Some(header) = csv_r.next_record().map_err(|e| e.to_string())? else {
        return Err(format!("cannot read empty CSV file `{source_label}`"));
    };
    let mut seen_names = HashSet::new();
    let mut cols: Vec<InferredColumn> = header
        .fields
        .iter()
        .enumerate()
        .map(|(i, raw)| {
            let mut name = sanitize_col_name(raw, i);
            while !seen_names.insert(name.clone()) {
                name.push('_');
            }
            InferredColumn::from_header(raw, name)
        })
        .collect();
    let mut trackers: Vec<InferredColumnTracker> = cols
        .iter()
        .map(|c| InferredColumnTracker::new(&c.name, 2048))
        .collect();
    if header.fields.len() == 1 {
        csv_r.set_preserve_empty_lines(true);
    }

    let mut raw_rows: Vec<Vec<String>> = Vec::new();
    loop {
        let batch = csv_r.next_batch(2048).map_err(|e| e.to_string())?;
        if batch.is_empty() {
            break;
        }
        for rec in batch {
            for (ci, col) in cols.iter_mut().enumerate() {
                let raw = rec.fields.get(ci).map(String::as_str);
                let classified = raw.and_then(classify_text_cell);
                trackers[ci].observe(raw, classified);
                match classified {
                    None => col.nullable = true,
                    Some(t) => {
                        col.ty = col.ty.join(t);
                        col.non_null_count += 1;
                    }
                }
            }
            raw_rows.push(rec.fields);
        }
    }

    let rows_sampled = raw_rows.len();
    for (tracker, col) in trackers.into_iter().zip(cols.iter_mut()) {
        tracker.finish(col, rows_sampled);
    }
    let inferred = InferredSchema {
        name: schema_name.to_string(),
        rows_sampled,
        cols,
    };
    let table_ty = inferred.to_tagged_table_ty();
    let mut rows = Vec::with_capacity(raw_rows.len());
    for raw in raw_rows {
        let mut cells = Vec::with_capacity(table_ty.cols.len());
        for (ci, col) in table_ty.cols.iter().enumerate() {
            let cell_str = raw.get(ci).map_or("", String::as_str);
            let val = parse_csv_cell(cell_str, &col.ty)
                .or_else(|kind| date_cell_as_timestamp(cell_str, &col.ty).ok_or(kind))
                .unwrap_or_else(|_| {
                    if col.ty.is_option() && cell_str.trim().is_empty() {
                        Val::OptNone
                    } else if col.ty.is_option() {
                        Val::OptSome(Box::new(Val::Text(cell_str.to_string())))
                    } else {
                        Val::Text(cell_str.to_string())
                    }
                });
            cells.push(val);
        }
        rows.push(TableRow {
            cells,
            group_meta: None,
        });
    }
    Ok((
        inferred,
        TableVal {
            cols: table_ty.cols,
            rows,
        },
    ))
}

fn midnight_micros(trimmed: &str) -> Option<i64> {
    parse_iso_date(trimmed)
        .ok()
        .map(|days| days * MICROS_PER_DAY)
}

fn date_cell_as_timestamp(raw: &str, ty: &ScalarTy) -> Option<Val> {
    let (inner, optional) = match ty {
        ScalarTy::Option(inner) => (inner.as_ref(), true),
        other => (other, false),
    };
    if *inner != ScalarTy::Timestamp {
        return None;
    }
    let at = Val::Timestamp(BigInt::from(midnight_micros(raw.trim())?));
    Some(if optional {
        Val::OptSome(Box::new(at))
    } else {
        at
    })
}

fn fitting_slot(ty: InferredTy, trimmed: &str, field: usize) -> Option<CsvRowSlot> {
    match ty {
        InferredTy::Text => Some(CsvRowSlot::TextField(field)),
        InferredTy::Bool if trimmed.eq_ignore_ascii_case("true") => Some(CsvRowSlot::Bool(true)),
        InferredTy::Bool if trimmed.eq_ignore_ascii_case("false") => Some(CsvRowSlot::Bool(false)),
        InferredTy::Date => parse_iso_date(trimmed).ok().map(CsvRowSlot::Date),
        InferredTy::Timestamp => parse_iso_timestamp(trimmed)
            .ok()
            .or_else(|| midnight_micros(trimmed))
            .map(CsvRowSlot::Timestamp),
        InferredTy::Int | InferredTy::Decimal | InferredTy::Float
            if has_leading_zero_int(trimmed) =>
        {
            None
        }
        InferredTy::Int => trimmed.parse().ok().map(CsvRowSlot::Int),
        InferredTy::Decimal => parse_decimal_i128(trimmed).map(CsvRowSlot::Decimal),
        InferredTy::Float => trimmed
            .parse::<f64>()
            .ok()
            .filter(|f| f.is_finite())
            .map(|f| CsvRowSlot::Float(Float64::from_f64(f).bits)),
        InferredTy::Empty | InferredTy::Bool | InferredTy::Bytes => None,
    }
}

fn read_csv_fitting<R: Read>(
    reader: R,
    inferred: &mut InferredSchema,
    delim: u8,
    max_rows: usize,
) -> Result<Option<VmTable>, String> {
    let specs = inferred.to_tagged_table_ty().cols;
    let cols = &mut inferred.cols;
    read_csv_positional_to_vm_table(
        reader,
        &specs,
        delim,
        CSV_BATCH_SIZE,
        max_rows,
        |ci, raw| {
            let col = &mut cols[ci];
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                let fits = col.nullable;
                col.nullable = true;
                return fits.then_some(CsvRowSlot::Null);
            }
            let slot = fitting_slot(col.ty, trimmed, ci);
            if slot.is_none()
                && let Some(seen) = classify_text_cell(trimmed)
            {
                col.ty = col.ty.join(seen);
            }
            slot
        },
    )
}

pub fn read_csv_columnar_untyped<R: Read>(
    open: impl Fn() -> Result<R, String>,
    schema_name: &str,
    delim: u8,
    source_label: &str,
    row_cap: RowCap<'_>,
) -> Result<(InferredSchema, VmTable), String> {
    let sample = infer_csv_sample(
        open()?,
        schema_name,
        delim,
        INSTANT_SAMPLE_ROWS,
        TAG_SCAN_VALUES,
    )?;
    let Some(mut inferred) = sample else {
        return Err(format!("cannot read empty CSV file `{source_label}`"));
    };
    let max_rows = row_cap(&inferred).unwrap_or(usize::MAX);
    for _ in 0..2 {
        if let Some(table) = read_csv_fitting(open()?, &mut inferred, delim, max_rows)? {
            return Ok((inferred, table));
        }
    }
    Err(format!("`{source_label}` changed while it was being read"))
}

/// Read a JSONL/NDJSON file without a pre-declared schema (used by REPL `untyped.read_jsonl`).
///
/// Supports plain, `.gz`, and `.zst` transparently.
///
/// # Errors
/// Returns an error string on I/O, decompression, or empty/unparseable JSONL files.
pub fn read_jsonl_file_untyped(
    path: &Path,
    schema_name: &str,
) -> Result<(InferredSchema, TableVal), String> {
    let reader = open_auto_decoded_file(path).map_err(|e| format!("{}: {e}", path.display()))?;
    read_jsonl_reader_untyped(reader, schema_name, &path.display().to_string())
}

/// Read JSONL/NDJSON bytes from an arbitrary reader without a pre-declared schema.
///
/// # Errors
/// Returns an error string on I/O or empty/unparseable JSONL errors.
pub fn read_jsonl_reader_untyped<R: Read>(
    reader: R,
    schema_name: &str,
    source_label: &str,
) -> Result<(InferredSchema, TableVal), String> {
    let mut jl_r = JsonlBatchReader::new(BufReader::new(reader));
    let mut cols: Vec<InferredColumn> = Vec::new();
    let mut trackers: Vec<InferredColumnTracker> = Vec::new();
    let mut parsed_objs: Vec<Vec<(String, JsonValue)>> = Vec::new();

    loop {
        let batch = jl_r.next_batch(2048).map_err(|e| e.to_string())?;
        if batch.is_empty() {
            break;
        }
        for line in batch {
            let Ok(val) = parse_json(&line.raw_line) else {
                continue;
            };
            let Some(entries) = val.as_object() else {
                continue;
            };
            let row_idx = parsed_objs.len();
            let mut present = vec![false; cols.len()];
            let mut normed = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let name = sanitize_col_name(k, cols.len());
                let pos = if let Some(idx) = cols.iter().position(|c| c.name == name) {
                    idx
                } else {
                    let idx = cols.len();
                    let mut col = InferredColumn::from_header(k, name.clone());
                    col.nullable = row_idx > 0;
                    trackers.push(InferredColumnTracker::new(&col.name, 2048));
                    cols.push(col);
                    present.push(false);
                    idx
                };
                present[pos] = true;
                let classified = classify_json_value(v);
                let raw_text = json_inference_text(v);
                trackers[pos].observe(raw_text.as_deref(), classified);
                match classified {
                    None => cols[pos].nullable = true,
                    Some(t) => {
                        cols[pos].ty = cols[pos].ty.join(t);
                        cols[pos].non_null_count += 1;
                    }
                }
                normed.push((name, v.clone()));
            }
            for (idx, seen) in present.into_iter().enumerate() {
                if !seen {
                    cols[idx].nullable = true;
                }
            }
            parsed_objs.push(normed);
        }
    }

    if cols.is_empty() {
        return Err(format!(
            "cannot infer schema from empty or invalid JSONL file `{source_label}`"
        ));
    }
    let rows_sampled = parsed_objs.len();
    for (tracker, col) in trackers.into_iter().zip(cols.iter_mut()) {
        tracker.finish(col, rows_sampled);
    }
    let inferred = InferredSchema {
        name: schema_name.to_string(),
        rows_sampled,
        cols,
    };
    let table_ty = inferred.to_tagged_table_ty();
    let mut rows = Vec::with_capacity(parsed_objs.len());
    for obj in parsed_objs {
        let mut cells = Vec::with_capacity(table_ty.cols.len());
        for col in &table_ty.cols {
            let found = obj.iter().find(|(k, _)| k == &col.name).map(|(_, v)| v);
            let val = json_value_to_dana(found, &col.ty).unwrap_or_else(|_| {
                if col.ty.is_option() {
                    Val::OptNone
                } else {
                    Val::Text(String::new())
                }
            });
            cells.push(val);
        }
        rows.push(TableRow {
            cells,
            group_meta: None,
        });
    }
    Ok((
        inferred,
        TableVal {
            cols: table_ty.cols,
            rows,
        },
    ))
}
