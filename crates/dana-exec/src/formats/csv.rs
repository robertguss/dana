#![forbid(unsafe_code)]

use crate::formats::{
    AdmissionState, RowOutcome, StreamSinks, header_permutation, parse_csv_scalar,
    source_extra_columns,
};
use crate::vm::batch::ColumnBatch;
use crate::vm::budget::VmMemoryBudget;
use crate::vm::stream::IntoPushFlow;
use dana_core::ir::{ExtraColumns, Payload, Source};
use std::io::{self, BufRead, BufReader, Read};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CsvField {
    pub text: String,
    pub quoted: bool,
}

pub struct CsvReader<R: BufRead> {
    reader: R,
    delimiter: u8,
    started: bool,
    eof: bool,
    pending: [u8; 3],
    pending_pos: usize,
    pending_len: usize,
}

impl<R: BufRead> CsvReader<R> {
    #[must_use]
    pub fn new(reader: R, delimiter: u8) -> Self {
        Self {
            reader,
            delimiter,
            started: false,
            eof: false,
            pending: [0; 3],
            pending_pos: 0,
            pending_len: 0,
        }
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

    pub fn next_record(&mut self, rec_no: usize) -> io::Result<Option<Vec<CsvField>>> {
        self.skip_utf8_bom()?;
        if self.eof && self.pending_pos >= self.pending_len {
            return Ok(None);
        }
        let Some(first) = self.next_byte()? else {
            return Ok(None);
        };
        if first == b'\n' {
            return Ok(Some(vec![CsvField {
                text: String::new(),
                quoted: false,
            }]));
        }
        if first == b'\r' {
            if self.next_byte()? != Some(b'\n') {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("bare CR outside quotes in CSV record {rec_no}"),
                ));
            }
            return Ok(Some(vec![CsvField {
                text: String::new(),
                quoted: false,
            }]));
        }

        let mut fields = Vec::new();
        let mut cur_byte = Some(first);
        let mut field_bytes = Vec::new();
        let mut total_bytes = 0usize;
        const MAX_CSV_RECORD_BYTES: usize = 32 * 1024 * 1024;
        loop {
            field_bytes.clear();
            let quoted = cur_byte == Some(b'"');
            if quoted {
                let mut closed = false;
                loop {
                    match self.next_byte()? {
                        None => break,
                        Some(b'"') => match self.next_byte()? {
                            Some(b'"') => {
                                total_bytes += 1;
                                if total_bytes > MAX_CSV_RECORD_BYTES {
                                    return Err(io::Error::new(
                                        io::ErrorKind::InvalidData,
                                        "CSV record exceeds maximum size",
                                    ));
                                }
                                field_bytes.push(b'"');
                            }
                            other => {
                                closed = true;
                                cur_byte = other;
                                break;
                            }
                        },
                        Some(b) => {
                            total_bytes += 1;
                            if total_bytes > MAX_CSV_RECORD_BYTES {
                                return Err(io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    "CSV record exceeds maximum size",
                                ));
                            }
                            field_bytes.push(b);
                        }
                    }
                }
                if !closed {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("unterminated quoted field in CSV record {rec_no}"),
                    ));
                }
                if let Some(b) = cur_byte
                    && b != self.delimiter
                    && b != b'\n'
                    && b != b'\r'
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("unexpected character after closing quote in CSV record {rec_no}"),
                    ));
                }
            } else {
                while let Some(b) = cur_byte {
                    if b == self.delimiter || b == b'\n' || b == b'\r' {
                        break;
                    }
                    if b == b'"' {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("unescaped quote in unquoted CSV field at record {rec_no}"),
                        ));
                    }
                    total_bytes += 1;
                    if total_bytes > MAX_CSV_RECORD_BYTES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "CSV record exceeds maximum size",
                        ));
                    }
                    field_bytes.push(b);
                    cur_byte = self.next_byte()?;
                }
            }

            let text = String::from_utf8(field_bytes.clone()).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid UTF-8 in CSV record {rec_no}: {e}"),
                )
            })?;
            fields.push(CsvField { text, quoted });

            match cur_byte {
                Some(b) if b == self.delimiter => {
                    cur_byte = self.next_byte()?;
                    if cur_byte.is_none() || cur_byte == Some(b'\n') || cur_byte == Some(b'\r') {
                        fields.push(CsvField {
                            text: String::new(),
                            quoted: false,
                        });
                        if cur_byte == Some(b'\r') && self.next_byte()? != Some(b'\n') {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!("bare CR outside quotes in CSV record {rec_no}"),
                            ));
                        }
                        break;
                    }
                }
                Some(b'\r') => {
                    if self.next_byte()? != Some(b'\n') {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("bare CR outside quotes in CSV record {rec_no}"),
                        ));
                    }
                    break;
                }
                Some(b'\n') | None => break,
                Some(_) => break,
            }
        }
        Ok(Some(fields))
    }

    fn next_fast(
        &mut self,
        rec_no: usize,
        scratch_line: &mut String,
        scratch_ranges: &mut Vec<(usize, usize)>,
        scratch_fallback: &mut Option<Vec<CsvField>>,
    ) -> io::Result<Option<FastCsvRow>> {
        self.skip_utf8_bom()?;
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
                    let line_str = std::str::from_utf8(clean).map_err(|e| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("invalid UTF-8 in CSV record {rec_no}: {e}"),
                        )
                    })?;
                    scratch_line.clear();
                    scratch_line.push_str(line_str);
                    scratch_ranges.push((start, clean.len()));
                    self.reader.consume(nl + 1);
                    *scratch_fallback = None;
                    return Ok(Some(FastCsvRow::UnquotedSlice));
                }
            }
        }
        match self.next_record(rec_no)? {
            Some(fields) => {
                *scratch_fallback = Some(fields);
                Ok(Some(FastCsvRow::Parsed))
            }
            None => Ok(None),
        }
    }
}

enum FastCsvRow {
    UnquotedSlice,
    Parsed,
}

pub fn stream_csv_source<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    delimiter: u8,
    batch_size: usize,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    stream_csv_source_budgeted(reader, source, delimiter, batch_size, None, sinks)
}

pub fn stream_csv_source_budgeted<R: Read, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    delimiter: u8,
    batch_size: usize,
    budget: Option<&VmMemoryBudget>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let mut csv = CsvReader::new(BufReader::with_capacity(64 * 1024, reader), delimiter);
    let Some(header) = csv.next_record(0).map_err(|e| e.to_string())? else {
        return Err(format!(
            "CSV/TSV source '{}' is empty (missing header row)",
            source.name
        ));
    };
    let extra = source_extra_columns(source);
    let expected_raw: Vec<&str> = source.columns.iter().map(|c| c.raw.as_str()).collect();
    let actual_headers: Vec<&str> = header.iter().map(|f| f.text.as_str()).collect();
    let (perm, has_extra) = header_permutation(&expected_raw, &actual_headers, extra)?;
    let quarantine_all_extra = has_extra && extra == ExtraColumns::Quarantine;

    let mut admit = AdmissionState::new(source, sinks.collect_ok, sinks.collect_bad, batch_size);
    if let Some(b) = budget {
        admit = admit.with_budget(b);
    }
    let mut payloads = vec![Payload::None; source.columns.len()];
    let mut scratch_line = String::with_capacity(256);
    let mut scratch_ranges = Vec::with_capacity(actual_headers.len().max(8));
    let mut scratch_fallback: Option<Vec<CsvField>> = None;
    let mut rec_line = 0usize;

    loop {
        let next_rec = rec_line + 1;
        let Some(kind) = csv
            .next_fast(
                next_rec,
                &mut scratch_line,
                &mut scratch_ranges,
                &mut scratch_fallback,
            )
            .map_err(|e| e.to_string())?
        else {
            break;
        };
        rec_line = next_rec;

        let field_count = match kind {
            FastCsvRow::UnquotedSlice => scratch_ranges.len(),
            FastCsvRow::Parsed => scratch_fallback.as_ref().map_or(0, Vec::len),
        };
        if quarantine_all_extra || field_count != actual_headers.len() {
            admit.push_shape_error(rec_line, sinks.on_bad)?;
            continue;
        }

        let mut decode_err: Option<&str> = None;
        for (ci, (col, &src_idx)) in source.columns.iter().zip(&perm).enumerate() {
            let (raw, quoted) = match kind {
                FastCsvRow::UnquotedSlice => {
                    let (s, e) = scratch_ranges[src_idx];
                    (&scratch_line[s..e], false)
                }
                FastCsvRow::Parsed => {
                    if let Some(fields) = &scratch_fallback {
                        (fields[src_idx].text.as_str(), fields[src_idx].quoted)
                    } else {
                        ("", false)
                    }
                }
            };
            match parse_csv_scalar(raw, quoted, col.ty) {
                Ok(p) => payloads[ci] = p,
                Err(_) => {
                    decode_err = Some(col.name.as_str());
                    break;
                }
            }
        }
        if let Some(bad_col) = decode_err {
            admit.push_decode_error(rec_line, bad_col, sinks.on_bad)?;
            continue;
        }
        if admit.admit_decoded_row(rec_line, &payloads, sinks.on_ok, sinks.on_bad)?
            == RowOutcome::Done
        {
            return Ok(());
        }
    }

    admit.finish(sinks.on_ok, sinks.on_bad)
}
