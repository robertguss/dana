#![forbid(unsafe_code)]

use crate::db::DbBinding;
use crate::db::postgres::upsert::PostgresUpsertTx;
use crate::db::sqlite::SqliteUpsertTx;
use crate::formats::compress::{CompressionKind, StreamEncoder};
use crate::formats::csv_write::{push_csv_field, write_csv_batch, write_csv_header};
use crate::formats::fs_safe::{HostFs, require_owner_only};
use crate::formats::json_io::{write_json_array_batch, write_jsonl_batch};
use crate::formats::parquet::ParquetCompression;
use crate::formats::parquet::writer::ParquetWriter;
use crate::formats::{
    ExactKeySet, FileFormat, detect_file_format, format_date_iso, format_decimal_canonical,
    format_duration_iso, format_float_canonical, format_timestamp_iso,
};
use crate::runtime::fault::{FaultDecision, FaultKind, check_fault};
use crate::runtime::versions::sha256_file_nofollow;
use crate::vm::LiveSinkWriter;
use crate::vm::batch::{Column, ColumnBatch, ColumnData};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget, batch_bytes};
use crate::vm::stream::VmError;
use dana_core::host::lock::EntryLock;
use dana_core::host::sanitize_display;
use dana_core::ir::{Destination, Field, Sink, hex};
use dana_core::oracle::observer::{
    ObservedCell, StructurePolicy, TableVisibility, observe_cell_bytes, table_visibility,
};
use std::cell::RefCell;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub enum CommittedEffect {
    File {
        tmp_path: PathBuf,
        final_path: PathBuf,
        private: bool,
    },
    Sqlite(SqliteUpsertTx),
    SqliteDeferred {
        db_path: PathBuf,
        table: String,
        lock: EntryLock,
        fields: Vec<Field>,
        keys: Vec<String>,
        batches: Vec<ColumnBatch>,
    },
    Postgres(PostgresUpsertTx),
    Stdout {
        text: String,
        withheld: bool,
    },
    Skipped,
}

pub struct PendingCommits {
    created_tmps: Vec<PathBuf>,
    effects: Vec<Option<CommittedEffect>>,
    committed: bool,
}

pub struct CommitFailure {
    pub sink: Option<String>,
    pub detail: String,
}

impl PendingCommits {
    #[must_use]
    pub fn new(num_sinks: usize) -> Self {
        let mut effects = Vec::with_capacity(num_sinks);
        for _ in 0..num_sinks {
            effects.push(None);
        }
        Self {
            created_tmps: Vec::new(),
            effects,
            committed: false,
        }
    }

    pub fn register_tmp(&mut self, tmp: PathBuf) {
        self.created_tmps.push(tmp);
    }

    pub fn set_effect(&mut self, sink_idx: usize, eff: CommittedEffect) {
        if let Some(slot) = self.effects.get_mut(sink_idx) {
            *slot = Some(eff);
        }
    }

    pub fn rollback_and_cleanup(&mut self) {
        self.effects.clear();
        for p in self.created_tmps.drain(..) {
            let _ = fs::remove_file(&p);
        }
    }

    pub fn staged_file_digests(&self) -> Result<Vec<Option<String>>, String> {
        let mut out = Vec::with_capacity(self.effects.len());
        for maybe_eff in &self.effects {
            let digest = match maybe_eff {
                Some(CommittedEffect::File { tmp_path, .. }) => {
                    Some(sha256_file_nofollow(tmp_path)?.0)
                }
                _ => None,
            };
            out.push(digest);
        }
        Ok(out)
    }

    pub fn commit_all_with_hook<F>(
        mut self,
        sink_names: &[String],
        requires_export: bool,
        mut stdout_writer: Option<&mut dyn Write>,
        mut on_sink_committed: F,
    ) -> Result<String, CommitFailure>
    where
        F: FnMut(usize) -> Result<(), String>,
    {
        let mut out = String::new();
        let mut has_visible_stdout = false;
        let mut deferred_stdout: Vec<(usize, String, bool)> = Vec::new();
        let effects = std::mem::take(&mut self.effects);
        for (idx, maybe_eff) in effects.into_iter().enumerate() {
            let sink = sink_names.get(idx).cloned();
            let Some(eff) = maybe_eff else {
                self.rollback_and_cleanup();
                return Err(CommitFailure {
                    sink,
                    detail: "internal runtime error: incomplete sink commit state".into(),
                });
            };
            match eff {
                CommittedEffect::File {
                    tmp_path,
                    final_path,
                    private,
                } => {
                    if let Err(e) = commit_file_atomic(&tmp_path, &final_path, private) {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure { sink, detail: e });
                    }
                    self.created_tmps.retain(|p| p != &tmp_path);
                }
                CommittedEffect::Sqlite(tx) => {
                    if let Err(e) = tx.commit() {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure { sink, detail: e });
                    }
                }
                CommittedEffect::SqliteDeferred {
                    db_path,
                    table,
                    lock,
                    fields,
                    keys,
                    batches,
                } => {
                    let write_res = (|| {
                        let mut tx = SqliteUpsertTx::begin(
                            &db_path,
                            dana_core::host::lock::DbEngine::Sqlite,
                            &table,
                            &lock,
                            &fields,
                            &keys,
                        )?;
                        for batch in &batches {
                            tx.write_batch(batch)?;
                        }
                        tx.commit()
                    })();
                    if let Err(e) = write_res {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure { sink, detail: e });
                    }
                }
                CommittedEffect::Postgres(tx) => {
                    if let Err(e) = tx.commit() {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure { sink, detail: e });
                    }
                }
                CommittedEffect::Stdout { text, withheld } => {
                    deferred_stdout.push((idx, text, withheld));
                    continue;
                }
                CommittedEffect::Skipped => continue,
            }
            if let Err(e) = on_sink_committed(idx) {
                self.rollback_and_cleanup();
                return Err(CommitFailure { sink, detail: e });
            }
        }
        for (idx, text, withheld) in deferred_stdout {
            let sink = sink_names.get(idx).cloned();
            if !withheld {
                has_visible_stdout = true;
                if let Some(w) = stdout_writer.as_deref_mut() {
                    if let Err(e) = w.write_all(text.as_bytes()).and_then(|_| w.flush()) {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure {
                            sink,
                            detail: format!("stdout write error: {e}"),
                        });
                    }
                } else {
                    out.push_str(&text);
                }
            }
            if let Err(e) = on_sink_committed(idx) {
                self.rollback_and_cleanup();
                return Err(CommitFailure { sink, detail: e });
            }
        }
        self.committed = true;
        self.created_tmps.clear();
        if requires_export && !has_visible_stdout {
            Ok("ok\n".to_owned())
        } else {
            Ok(out)
        }
    }
}

impl Drop for PendingCommits {
    fn drop(&mut self) {
        if !self.committed {
            self.rollback_and_cleanup();
        }
    }
}

fn commit_file_atomic(tmp_path: &Path, final_path: &Path, private: bool) -> Result<(), String> {
    let meta = fs::symlink_metadata(tmp_path).map_err(|e| {
        format!(
            "failed to inspect staged file '{}': {e}",
            tmp_path.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!("staged file '{}' invalid", tmp_path.display()));
    }
    if private {
        require_owner_only(&meta, tmp_path, "private staged file")?;
    }
    if let FaultDecision::Fail(msg) = check_fault(FaultKind::CommitRename) {
        return Err(msg);
    }
    fs::rename(tmp_path, final_path).map_err(|e| {
        format!(
            "failed to commit '{}' -> '{}': {e}",
            tmp_path.display(),
            final_path.display()
        )
    })
}

enum FileEncoderState {
    Delimited {
        writer: BufWriter<StreamEncoder<File>>,
        delimiter: u8,
        sanitize_formulas: bool,
    },
    JsonArray {
        writer: BufWriter<File>,
        first_row: bool,
    },
    Jsonl {
        writer: BufWriter<File>,
    },
    Parquet {
        writer: ParquetWriter<BufWriter<File>>,
    },
}

enum SinkTargetWriter {
    File {
        fields: Vec<Field>,
        tmp_path: PathBuf,
        final_path: PathBuf,
        private: bool,
        encoder: Option<FileEncoderState>,
    },
    Sqlite {
        tx: Option<SqliteUpsertTx>,
    },
    SqliteDeferred {
        db_path: PathBuf,
        table: String,
        lock: EntryLock,
        fields: Vec<Field>,
        keys: Vec<String>,
        key_indices: Vec<usize>,
        seen_keys: ExactKeySet,
        batches: Vec<ColumnBatch>,
        mem: MemoryReservation,
    },
    Postgres {
        tx: Option<PostgresUpsertTx>,
    },
    Stdout {
        fields: Vec<Field>,
        visibility: TableVisibility,
        withhold_stdout: bool,
        rows_buf: Vec<String>,
        buf: String,
        mem: MemoryReservation,
    },
    Skipped,
}

pub struct RuntimeSinkWriter {
    sink_idx: usize,
    pending: Rc<RefCell<PendingCommits>>,
    inner: SinkTargetWriter,
}

pub struct SinkOpenCtx<'a> {
    pub fs_host: Option<&'a HostFs>,
    pub parquet_compression: ParquetCompression,
    pub withhold_stdout: bool,
    pub defer_sqlite_write: bool,
    pub skip_sink: bool,
    pub pending: Rc<RefCell<PendingCommits>>,
    pub budget: VmMemoryBudget,
}

impl RuntimeSinkWriter {
    pub fn open(
        sink_idx: usize,
        sink: &Sink,
        db_resolved: Option<(&DbBinding, &EntryLock)>,
        ctx: &SinkOpenCtx<'_>,
    ) -> Result<Self, VmError> {
        if ctx.skip_sink {
            return Ok(Self {
                sink_idx,
                pending: Rc::clone(&ctx.pending),
                inner: SinkTargetWriter::Skipped,
            });
        }
        let fields = sink.ty.1.fields.clone();
        let inner = match &sink.ty.0 {
            Destination::Stdout => {
                open_stdout_writer(sink, fields, ctx.withhold_stdout, &ctx.budget)
            }
            Destination::File(rel, private, sanitize) => {
                let host = ctx
                    .fs_host
                    .ok_or_else(|| VmError::Host("missing --root directory".into()))?;
                open_file_writer(rel, *private, *sanitize, fields, host, ctx)
                    .map_err(VmError::Host)?
            }
            Destination::DbUpsert(_, table, keys) => {
                let (binding, lock) = db_resolved.ok_or_else(|| {
                    VmError::Host(format!("missing host database binding for '{table}'"))
                })?;
                match binding {
                    DbBinding::SqlitePath(db_path) if ctx.defer_sqlite_write => {
                        let key_indices: Vec<usize> = keys
                            .iter()
                            .map(|k| {
                                fields.iter().position(|f| f.name == *k).ok_or_else(|| {
                                    VmError::Host(format!("db_upsert key '{k}' missing"))
                                })
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        SinkTargetWriter::SqliteDeferred {
                            db_path: db_path.clone(),
                            table: table.clone(),
                            lock: lock.clone(),
                            fields,
                            keys: keys.clone(),
                            key_indices,
                            seen_keys: ExactKeySet::new(),
                            batches: Vec::new(),
                            mem: ctx.budget.reservation(),
                        }
                    }
                    DbBinding::SqlitePath(db_path) => {
                        let tx = SqliteUpsertTx::begin(
                            db_path,
                            dana_core::host::lock::DbEngine::Sqlite,
                            table,
                            lock,
                            &fields,
                            keys,
                        )
                        .map_err(VmError::Host)?
                        .with_budget(&ctx.budget);
                        SinkTargetWriter::Sqlite { tx: Some(tx) }
                    }
                    DbBinding::PostgresUri(uri) => {
                        let tx = PostgresUpsertTx::begin(uri, table, lock, &fields, keys)
                            .map_err(VmError::Host)?
                            .with_budget(&ctx.budget);
                        SinkTargetWriter::Postgres { tx: Some(tx) }
                    }
                }
            }
        };
        Ok(Self {
            sink_idx,
            pending: Rc::clone(&ctx.pending),
            inner,
        })
    }
}

fn open_stdout_writer(
    sink: &Sink,
    fields: Vec<Field>,
    withhold_stdout: bool,
    budget: &VmMemoryBudget,
) -> SinkTargetWriter {
    let empty_tags = Vec::new();
    let visibility = if withhold_stdout {
        TableVisibility::Withhold
    } else {
        table_visibility(
            &sink.ty.1,
            &empty_tags,
            StructurePolicy::ConfidentialityOnly,
        )
    };
    let mut buf = String::new();
    if !withhold_stdout {
        let _ = writeln!(buf, "== {} ==", sanitize_display(&sink.name));
        if visibility == TableVisibility::Withhold {
            buf.push_str("[WITHHELD]\n");
        } else {
            let mut hdr_bytes = Vec::with_capacity(fields.len() * 16);
            if write_csv_header(&mut hdr_bytes, &fields, b',').is_ok()
                && let Ok(s) = String::from_utf8(hdr_bytes)
            {
                buf.push_str(&s);
            }
        }
    }
    SinkTargetWriter::Stdout {
        fields,
        visibility,
        withhold_stdout,
        rows_buf: Vec::new(),
        buf,
        mem: budget.reservation(),
    }
}

fn open_file_writer(
    rel: &str,
    private: bool,
    sanitize_formulas: bool,
    fields: Vec<Field>,
    fs_host: &HostFs,
    ctx: &SinkOpenCtx<'_>,
) -> Result<SinkTargetWriter, String> {
    let (fmt, comp) = detect_file_format(rel)?;
    let staged = fs_host.stage_write(rel, private)?;
    let (file, tmp_path, final_path, priv_flag) = staged.into_inner_writer()?;
    ctx.pending.borrow_mut().register_tmp(tmp_path.clone());

    let encoder = match fmt {
        FileFormat::Csv | FileFormat::Tsv => {
            let delim = if fmt == FileFormat::Csv { b',' } else { b'\t' };
            let enc = StreamEncoder::new(file, comp)
                .map_err(|e| format!("failed to initialize encoder for '{rel}': {e}"))?;
            let mut writer = BufWriter::with_capacity(64 * 1024, enc);
            write_csv_header(&mut writer, &fields, delim)
                .map_err(|e| format!("failed to write header for '{rel}': {e}"))?;
            FileEncoderState::Delimited {
                writer,
                delimiter: delim,
                sanitize_formulas,
            }
        }
        FileFormat::Json => {
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSON output unsupported: '{rel}'"));
            }
            let mut writer = BufWriter::with_capacity(64 * 1024, file);
            writer
                .write_all(b"[\n")
                .map_err(|e| format!("failed to write JSON opening bracket for '{rel}': {e}"))?;
            FileEncoderState::JsonArray {
                writer,
                first_row: true,
            }
        }
        FileFormat::Jsonl => {
            if comp != CompressionKind::Plain {
                return Err(format!("compressed JSONL output unsupported: '{rel}'"));
            }
            let writer = BufWriter::with_capacity(64 * 1024, file);
            FileEncoderState::Jsonl { writer }
        }
        FileFormat::Parquet => {
            if comp != CompressionKind::Plain {
                return Err(format!("Parquet output uses internal compression: '{rel}'"));
            }
            let bw = BufWriter::with_capacity(64 * 1024, file);
            let pw = ParquetWriter::new_budgeted(
                bw,
                fields.clone(),
                ctx.parquet_compression,
                &ctx.budget,
            )
            .map_err(|e| format!("failed to initialize Parquet writer for '{rel}': {e}"))?;
            FileEncoderState::Parquet { writer: pw }
        }
    };

    Ok(SinkTargetWriter::File {
        fields,
        tmp_path,
        final_path,
        private: priv_flag,
        encoder: Some(encoder),
    })
}

impl LiveSinkWriter for RuntimeSinkWriter {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        if batch.is_empty() {
            return Ok(());
        }
        match &mut self.inner {
            SinkTargetWriter::File {
                fields, encoder, ..
            } => {
                let enc = encoder
                    .as_mut()
                    .ok_or_else(|| VmError::Host("file sink already closed".into()))?;
                match enc {
                    FileEncoderState::Delimited {
                        writer,
                        delimiter,
                        sanitize_formulas,
                    } => write_csv_batch(writer, fields, batch, *delimiter, *sanitize_formulas)
                        .map_err(|e| VmError::Host(format!("CSV write error: {e}"))),
                    FileEncoderState::JsonArray { writer, first_row } => {
                        write_json_array_batch(writer, fields, batch, first_row)
                            .map_err(|e| VmError::Host(format!("JSON write error: {e}")))
                    }
                    FileEncoderState::Jsonl { writer } => write_jsonl_batch(writer, fields, batch)
                        .map_err(|e| VmError::Host(format!("JSONL write error: {e}"))),
                    FileEncoderState::Parquet { writer } => writer
                        .write_batch(batch)
                        .map_err(|e| VmError::Host(format!("Parquet write error: {e}"))),
                }
            }
            SinkTargetWriter::Sqlite { tx } => {
                let active = tx
                    .as_mut()
                    .ok_or_else(|| VmError::Host("SQLite sink already closed".into()))?;
                active.write_batch(batch).map_err(|e| {
                    if e == "duplicate key in db_upsert input" {
                        VmError::Code(dana_core::ir::Code::Duplicate)
                    } else {
                        VmError::Host(e)
                    }
                })
            }
            SinkTargetWriter::SqliteDeferred {
                fields,
                key_indices,
                seen_keys,
                batches,
                mem,
                ..
            } => {
                if batch.cols.len() != fields.len() {
                    return Err(VmError::Host(format!(
                        "db_upsert batch column count mismatch: expected {}, got {}",
                        fields.len(),
                        batch.cols.len()
                    )));
                }
                for row in 0..batch.len {
                    let Some(added) =
                        seen_keys.insert_batch_row_tracked(&batch.cols, key_indices, row)
                    else {
                        return Err(VmError::Code(dana_core::ir::Code::Duplicate));
                    };
                    mem.reserve(added)?;
                }
                mem.reserve(batch_bytes(batch))?;
                batches.push(batch.clone());
                Ok(())
            }
            SinkTargetWriter::Postgres { tx } => {
                let active = tx
                    .as_mut()
                    .ok_or_else(|| VmError::Host("PostgreSQL sink already closed".into()))?;
                active.write_batch(batch).map_err(|e| {
                    if e == "duplicate key in db_upsert input" {
                        VmError::Code(dana_core::ir::Code::Duplicate)
                    } else {
                        VmError::Host(e)
                    }
                })
            }
            SinkTargetWriter::Stdout {
                fields,
                visibility,
                withhold_stdout,
                rows_buf,
                buf,
                mem,
            } => {
                if *withhold_stdout || *visibility == TableVisibility::Withhold {
                    return Ok(());
                }
                let mut row_str = String::with_capacity(128);
                for r in 0..batch.len {
                    row_str.clear();
                    for (ci, (col, field)) in batch.cols.iter().zip(fields.iter()).enumerate() {
                        if ci > 0 {
                            row_str.push(',');
                        }
                        push_observer_csv_cell(&mut row_str, col, r, field);
                    }
                    row_str.push('\n');
                    if *visibility == TableVisibility::CanonicalSort {
                        mem.reserve(row_str.len() + std::mem::size_of::<String>())?;
                        rows_buf.push(row_str.clone());
                    } else {
                        mem.reserve(row_str.len())?;
                        buf.push_str(&row_str);
                    }
                }
                Ok(())
            }
            SinkTargetWriter::Skipped => Ok(()),
        }
    }

    fn finish(mut self: Box<Self>) -> Result<(), VmError> {
        let eff = match &mut self.inner {
            SinkTargetWriter::File {
                tmp_path,
                final_path,
                private,
                encoder,
                ..
            } => {
                let enc = encoder
                    .take()
                    .ok_or_else(|| VmError::Host("file sink already finalized".into()))?;
                let mut file = finalize_file_encoder(enc).map_err(VmError::Host)?;
                file.flush()
                    .and_then(|_| file.sync_all())
                    .map_err(|e| VmError::Host(format!("file sync failed: {e}")))?;
                drop(file);
                CommittedEffect::File {
                    tmp_path: std::mem::take(tmp_path),
                    final_path: std::mem::take(final_path),
                    private: *private,
                }
            }
            SinkTargetWriter::Sqlite { tx } => {
                let active = tx
                    .take()
                    .ok_or_else(|| VmError::Host("SQLite sink already finalized".into()))?;
                CommittedEffect::Sqlite(active)
            }
            SinkTargetWriter::SqliteDeferred {
                db_path,
                table,
                lock,
                fields,
                keys,
                batches,
                ..
            } => CommittedEffect::SqliteDeferred {
                db_path: std::mem::take(db_path),
                table: std::mem::take(table),
                lock: lock.clone(),
                fields: std::mem::take(fields),
                keys: std::mem::take(keys),
                batches: std::mem::take(batches),
            },
            SinkTargetWriter::Postgres { tx } => {
                let active = tx
                    .take()
                    .ok_or_else(|| VmError::Host("PostgreSQL sink already finalized".into()))?;
                CommittedEffect::Postgres(active)
            }
            SinkTargetWriter::Stdout {
                visibility,
                withhold_stdout,
                rows_buf,
                buf,
                ..
            } => {
                if *withhold_stdout {
                    CommittedEffect::Stdout {
                        text: String::new(),
                        withheld: true,
                    }
                } else {
                    if *visibility == TableVisibility::CanonicalSort {
                        rows_buf.sort();
                        for line in rows_buf.drain(..) {
                            buf.push_str(&line);
                        }
                    }
                    CommittedEffect::Stdout {
                        text: std::mem::take(buf),
                        withheld: false,
                    }
                }
            }
            SinkTargetWriter::Skipped => CommittedEffect::Skipped,
        };
        self.pending.borrow_mut().set_effect(self.sink_idx, eff);
        Ok(())
    }
}

fn finalize_file_encoder(enc: FileEncoderState) -> Result<File, String> {
    match enc {
        FileEncoderState::Delimited { writer, .. } => {
            let stream_enc = writer
                .into_inner()
                .map_err(|e| format!("buffer flush failed: {}", e.error()))?;
            stream_enc
                .finish()
                .map_err(|e| format!("compressor finalize failed: {e}"))
        }
        FileEncoderState::JsonArray { mut writer, .. } => {
            writer
                .write_all(b"\n]\n")
                .map_err(|e| format!("failed to close JSON array: {e}"))?;
            writer
                .into_inner()
                .map_err(|e| format!("JSON flush failed: {}", e.error()))
        }
        FileEncoderState::Jsonl { writer } => writer
            .into_inner()
            .map_err(|e| format!("JSONL flush failed: {}", e.error())),
        FileEncoderState::Parquet { writer } => {
            let bw = writer
                .finish()
                .map_err(|e| format!("Parquet finalize failed: {e}"))?;
            bw.into_inner()
                .map_err(|e| format!("Parquet flush failed: {}", e.error()))
        }
    }
}

fn push_observer_csv_cell(out: &mut String, col: &Column, row: usize, field: &Field) {
    let raw_bytes = col
        .is_valid(row)
        .then(|| match &col.data {
            ColumnData::Text { .. } => col.data.text_at(row).map(str::as_bytes),
            ColumnData::Bytes { .. } => col.data.bytes_at(row),
            _ => None,
        })
        .flatten();
    match observe_cell_bytes(field, raw_bytes, &Vec::new(), true) {
        ObservedCell::Redacted(tag) | ObservedCell::UntrustedHandle(tag) => {
            return push_csv_field(out, &tag, b',', true);
        }
        ObservedCell::Visible => {}
    }
    if !col.is_valid(row) {
        return;
    }
    match &col.data {
        ColumnData::Int(v) => {
            let _ = write!(out, "{}", v[row]);
        }
        ColumnData::Decimal(v) => out.push_str(&format_decimal_canonical(v[row])),
        ColumnData::Float(v) => out.push_str(&format_float_canonical(v[row])),
        ColumnData::Bool(v) => out.push_str(if v[row] != 0 { "true" } else { "false" }),
        ColumnData::Text { .. } => {
            let clean = sanitize_display(col.data.text_at(row).unwrap_or(""));
            push_csv_field(out, &clean, b',', true);
        }
        ColumnData::Bytes { .. } => {
            let h = hex(col.data.bytes_at(row).unwrap_or(&[]));
            push_csv_field(out, &h, b',', true);
        }
        ColumnData::Date(v) => out.push_str(&format_date_iso(v[row])),
        ColumnData::Timestamp(v) => out.push_str(&format_timestamp_iso(v[row])),
        ColumnData::Duration(v) => out.push_str(&format_duration_iso(v[row])),
    }
}
