#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use crate::ffi::crypto::{aes_256_ctr, cleanse, os_random_bytes};
use crate::ffi::zstd::{zstd_compress_block, zstd_decompress_block};
use crate::formats::crypto::{hmac_sha256, to_hex_lower};

use crate::core::bigint::BigInt;
use crate::core::syntax::{ColSpec, Float64, ScalarTy, SortDir, TableTy};
use crate::oracle::value::{GroupMeta, TableRow, Val};
use crate::vm::batch::{Batch, Column, ColumnData, rows_to_batches};
use crate::vm::key::{KeyTuple, cmp_col_cells};
use crate::vm::ops::sort_win::{op_sort, op_sort_limit};
use crate::vm::ops::{OpErr, OpExecConfig, VmTable};

struct SpillKeys {
    cipher: [u8; 32],
    auth: [u8; 32],
}

impl SpillKeys {
    fn new() -> io::Result<Box<Self>> {
        let mut keys = Box::new(Self {
            cipher: [0; 32],
            auth: [0; 32],
        });
        os_random_bytes(&mut keys.cipher).map_err(io::Error::other)?;
        os_random_bytes(&mut keys.auth).map_err(io::Error::other)?;
        Ok(keys)
    }
}

impl Drop for SpillKeys {
    fn drop(&mut self) {
        cleanse(&mut self.cipher);
        cleanse(&mut self.auth);
    }
}

pub struct SpillStore {
    dir: PathBuf,
    keys: Box<SpillKeys>,
    next: usize,
}

impl std::fmt::Debug for SpillStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SpillStore")
            .field("dir", &self.dir)
            .finish_non_exhaustive()
    }
}

impl SpillStore {
    pub fn new(parent: &Path) -> io::Result<Self> {
        let keys = SpillKeys::new()?;
        loop {
            let mut name = [0; 16];
            os_random_bytes(&mut name).map_err(io::Error::other)?;
            let dir = parent.join(format!("dana-spill-{}", to_hex_lower(&name)));
            match DirBuilder::new().mode(0o700).create(&dir) {
                Ok(()) => return Ok(Self { dir, keys, next: 0 }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn create_run(&mut self) -> io::Result<(usize, BufWriter<File>)> {
        let id = self.next;
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(self.path(id))?;
        self.next += 1;
        Ok((id, BufWriter::new(file)))
    }

    pub fn open_run(&self, id: usize) -> io::Result<BufReader<File>> {
        Ok(BufReader::new(File::open(self.path(id))?))
    }

    pub fn remove_run(&self, id: usize) -> io::Result<()> {
        fs::remove_file(self.path(id))
    }

    pub fn path(&self, id: usize) -> PathBuf {
        self.dir.join(id.to_string())
    }

    pub fn write_frame(&self, writer: &mut impl Write, raw: &[u8]) -> io::Result<()> {
        let mut iv = [0; 16];
        os_random_bytes(&mut iv).map_err(io::Error::other)?;
        let compressed = if raw.is_empty() {
            Vec::new()
        } else {
            zstd_compress_block(raw, 1)?
        };
        let mut frame = Vec::with_capacity(32 + compressed.len());
        frame.extend_from_slice(&(compressed.len() as u64).to_le_bytes());
        frame.extend_from_slice(&iv);
        frame.extend_from_slice(&(raw.len() as u64).to_le_bytes());
        frame.extend_from_slice(&compressed);
        aes_256_ctr(&self.keys.cipher, &iv, &mut frame[24..])?;
        let auth = hmac_sha256(&self.keys.auth, &frame);
        writer.write_all(&frame)?;
        writer.write_all(&auth)
    }

    pub fn read_frame(&self, reader: &mut impl Read) -> io::Result<Option<Vec<u8>>> {
        let mut length = [0; 8];
        if reader.read(&mut length[..1])? == 0 {
            return Ok(None);
        }
        reader.read_exact(&mut length[1..])?;
        let size = usize::try_from(u64::from_le_bytes(length)).map_err(io::Error::other)?;
        let total = size.checked_add(32).ok_or_else(invalid_frame)?;
        let mut frame = Vec::new();
        frame.try_reserve_exact(total).map_err(io::Error::other)?;
        frame.extend_from_slice(&length);
        reader.take((total - 8) as u64).read_to_end(&mut frame)?;
        if frame.len() != total {
            return Err(invalid_frame());
        }
        let mut auth = [0; 32];
        reader.read_exact(&mut auth)?;
        let expected = hmac_sha256(&self.keys.auth, &frame);
        if auth
            .iter()
            .zip(expected)
            .fold(0, |diff, (a, b)| diff | (a ^ b))
            != 0
        {
            return Err(invalid_frame());
        }
        let iv: [u8; 16] = frame[8..24].try_into().map_err(io::Error::other)?;
        aes_256_ctr(&self.keys.cipher, &iv, &mut frame[24..])?;
        let raw_size = u64::from_le_bytes(frame[24..32].try_into().map_err(io::Error::other)?);
        if raw_size == 0 && size == 0 {
            return Ok(Some(Vec::new()));
        }
        zstd_decompress_block(
            &frame[32..],
            usize::try_from(raw_size).map_err(io::Error::other)?,
        )?
        .map(Some)
        .ok_or_else(invalid_frame)
    }
}

impl Drop for SpillStore {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn invalid_frame() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid spill frame")
}

#[derive(Clone, Copy, Debug)]
pub struct MemoryBudget {
    limit: usize,
    used: usize,
}

impl MemoryBudget {
    pub fn new(limit: usize) -> Self {
        Self { limit, used: 0 }
    }

    pub fn reserve(&mut self, bytes: usize) -> bool {
        match self.used.checked_add(bytes) {
            Some(total) if total <= self.limit => {
                self.used = total;
                true
            }
            _ => false,
        }
    }

    pub fn reset(&mut self) {
        self.used = 0;
    }
}

fn read_array<const N: usize>(src: &mut &[u8]) -> io::Result<[u8; N]> {
    let mut buf = [0; N];
    src.read_exact(&mut buf)?;
    Ok(buf)
}

fn write_size(dst: &mut Vec<u8>, len: usize) {
    dst.extend_from_slice(&(len as u64).to_le_bytes());
}

fn read_size(src: &mut &[u8]) -> io::Result<usize> {
    usize::try_from(u64::from_le_bytes(read_array(src)?)).map_err(io::Error::other)
}

pub(crate) fn encode_cell(dst: &mut Vec<u8>, ty: &ScalarTy, val: &Val) -> io::Result<()> {
    match (ty, val) {
        (ScalarTy::Unit, Val::Unit) => {}
        (ScalarTy::Bool, Val::Bool(v)) => dst.push(u8::from(*v)),
        (ScalarTy::Int, Val::Int(n))
        | (ScalarTy::Date, Val::Date(n))
        | (ScalarTy::Timestamp, Val::Timestamp(n))
        | (ScalarTy::Duration, Val::Duration(n)) => {
            dst.extend_from_slice(&n.to_i64().ok_or_else(invalid_frame)?.to_le_bytes());
        }
        (ScalarTy::Decimal, Val::Decimal(n)) => {
            dst.extend_from_slice(&n.to_i128().ok_or_else(invalid_frame)?.to_le_bytes());
        }
        (ScalarTy::Float, Val::Float(v)) => dst.extend_from_slice(&v.bits.to_le_bytes()),
        (ScalarTy::Text, Val::Text(s)) => {
            write_size(dst, s.len());
            dst.extend_from_slice(s.as_bytes());
        }
        (ScalarTy::Bytes, Val::Bytes(bytes)) => {
            write_size(dst, bytes.len());
            dst.extend_from_slice(bytes);
        }
        (ScalarTy::Option(_), Val::OptNone) => dst.push(0),
        (ScalarTy::Option(inner), Val::OptSome(v)) => {
            dst.push(1);
            encode_cell(dst, inner, v)?;
        }
        _ => return Err(io::Error::other("unsupported spill cell type")),
    }
    Ok(())
}

pub(crate) fn decode_cell(src: &mut &[u8], ty: &ScalarTy) -> io::Result<Val> {
    let read_int =
        |src: &mut &[u8]| Ok::<_, io::Error>(BigInt::from(i64::from_le_bytes(read_array(src)?)));
    Ok(match ty {
        ScalarTy::Unit => Val::Unit,
        ScalarTy::Bool => Val::Bool(read_array::<1>(src)?[0] != 0),
        ScalarTy::Int => Val::Int(read_int(src)?),
        ScalarTy::Date => Val::Date(read_int(src)?),
        ScalarTy::Timestamp => Val::Timestamp(read_int(src)?),
        ScalarTy::Duration => Val::Duration(read_int(src)?),
        ScalarTy::Decimal => Val::Decimal(BigInt::from(i128::from_le_bytes(read_array(src)?))),
        ScalarTy::Float => Val::Float(Float64 {
            bits: u64::from_le_bytes(read_array(src)?),
        }),
        ScalarTy::Text | ScalarTy::Bytes => {
            let len = read_size(src)?;
            let (head, tail) = src.split_at_checked(len).ok_or_else(invalid_frame)?;
            *src = tail;
            if *ty == ScalarTy::Text {
                Val::Text(
                    std::str::from_utf8(head)
                        .map_err(io::Error::other)?
                        .to_string(),
                )
            } else {
                Val::Bytes(head.to_vec())
            }
        }
        ScalarTy::Option(inner) => match read_array::<1>(src)?[0] {
            0 => Val::OptNone,
            1 => Val::OptSome(Box::new(decode_cell(src, inner)?)),
            _ => return Err(invalid_frame()),
        },
        ScalarTy::Data(_) => return Err(io::Error::other("unsupported spill cell type")),
    })
}

pub(crate) fn batch_bytes(batch: &Batch) -> usize {
    let mut bytes = batch.len.saturating_mul(16);
    for column in &batch.cols {
        let size = match &column.data {
            ColumnData::Unit(_) => 0,
            ColumnData::Bool(values) => values.len(),
            ColumnData::Int(values)
            | ColumnData::Date(values)
            | ColumnData::Timestamp(values)
            | ColumnData::Duration(values) => values.len().saturating_mul(8),
            ColumnData::Float(values) => values.len().saturating_mul(8),
            ColumnData::Decimal(values) => values.len().saturating_mul(16),
            ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
                offsets.len().saturating_mul(8).saturating_add(data.len())
            }
            ColumnData::Generic(values) => values.len().saturating_mul(std::mem::size_of::<Val>()),
        };
        bytes = bytes.saturating_add(size);
    }
    bytes
}

fn encode_batch(batch: &Batch) -> io::Result<Vec<u8>> {
    let mut frame = Vec::with_capacity(batch_bytes(batch));
    let rows = batch.active_indices();
    write_size(&mut frame, rows.len());
    for column in &batch.cols {
        for &row in &rows {
            encode_cell(
                &mut frame,
                &column.spec.ty,
                &column.get_val(usize::from(row)),
            )?;
        }
    }
    frame.push(u8::from(batch.group_meta.is_some()));
    if let Some(meta) = &batch.group_meta {
        for row in rows {
            let GroupMeta {
                row_count,
                distinct_count,
            } = meta[usize::from(row)];
            write_size(&mut frame, row_count);
            write_size(&mut frame, distinct_count.unwrap_or(usize::MAX));
        }
    }
    Ok(frame)
}

fn decode_batch(mut frame: &[u8], specs: &[ColSpec]) -> io::Result<Batch> {
    let len = read_size(&mut frame)?;
    if len > usize::from(u16::MAX) {
        return Err(invalid_frame());
    }
    let mut cols = Vec::with_capacity(specs.len());
    for spec in specs {
        let values = (0..len)
            .map(|_| decode_cell(&mut frame, &spec.ty))
            .collect::<io::Result<Vec<_>>>()?;
        cols.push(Column::from_vals(spec.clone(), &values));
    }
    let group_meta = if read_array::<1>(&mut frame)?[0] != 0 {
        Some(
            (0..len)
                .map(|_| {
                    let row_count = read_size(&mut frame)?;
                    let distinct = read_size(&mut frame)?;
                    Ok(GroupMeta {
                        row_count,
                        distinct_count: (distinct != usize::MAX).then_some(distinct),
                    })
                })
                .collect::<io::Result<Vec<_>>>()?,
        )
    } else {
        None
    };
    if !frame.is_empty() {
        return Err(invalid_frame());
    }
    Ok(Batch {
        cols,
        len,
        selection: None,
        group_meta,
    })
}

struct RunCursor {
    reader: BufReader<File>,
    batch: Option<Batch>,
    row: usize,
}

impl RunCursor {
    fn new(store: &SpillStore, run: usize, specs: &[ColSpec]) -> io::Result<Self> {
        let mut cursor = Self {
            reader: store.open_run(run)?,
            batch: None,
            row: 0,
        };
        cursor.refill(store, specs)?;
        Ok(cursor)
    }

    fn refill(&mut self, store: &SpillStore, specs: &[ColSpec]) -> io::Result<()> {
        self.row = 0;
        self.batch = store
            .read_frame(&mut self.reader)?
            .map(|bytes| decode_batch(&bytes, specs))
            .transpose()?;
        Ok(())
    }
}

fn merge_runs(
    store: &SpillStore,
    runs: &[usize],
    specs: &[ColSpec],
    keys: &[(usize, SortDir)],
    batch_size: usize,
    limit: usize,
    mut emit: impl FnMut(Batch) -> io::Result<()>,
) -> io::Result<()> {
    let mut sources = runs
        .iter()
        .map(|&run| RunCursor::new(store, run, specs))
        .collect::<io::Result<Vec<_>>>()?;
    let mut rows = Vec::with_capacity(batch_size);
    for _ in 0..limit {
        let next = sources
            .iter()
            .enumerate()
            .filter_map(|(i, cursor)| cursor.batch.as_ref().map(|batch| (i, cursor.row, batch)))
            .min_by(|(ai, ar, a), (bi, br, b)| {
                keys.iter()
                    .map(|(ci, dir)| {
                        let cmp = cmp_col_cells(&a.cols[*ci], *ar, &b.cols[*ci], *br);
                        if *dir == SortDir::Asc {
                            cmp
                        } else {
                            cmp.reverse()
                        }
                    })
                    .find(|cmp| !cmp.is_eq())
                    .unwrap_or_else(|| ai.cmp(bi))
            });
        let Some((idx, row, batch)) = next else { break };
        rows.push(TableRow {
            cells: batch.cols.iter().map(|c| c.get_val(row)).collect(),
            group_meta: batch.group_meta.as_ref().map(|m| m[row]),
        });
        let cursor = &mut sources[idx];
        cursor.row += 1;
        if cursor.batch.as_ref().is_some_and(|b| cursor.row == b.len) {
            cursor.refill(store, specs)?;
        }
        if rows.len() == batch_size {
            for batch in rows_to_batches(specs, &rows, batch_size) {
                emit(batch)?;
            }
            rows.clear();
        }
    }
    for batch in rows_to_batches(specs, &rows, batch_size) {
        emit(batch)?;
    }
    Ok(())
}

pub(crate) fn sort_with_budget(
    table: VmTable,
    keys: &[(String, SortDir)],
    limit: Option<usize>,
    budget: Option<usize>,
    cfg: &OpExecConfig,
) -> Result<VmTable, OpErr> {
    let mut tracker = MemoryBudget::new(budget.unwrap_or(usize::MAX));
    if budget.is_none()
        || limit == Some(0)
        || keys.is_empty()
        || table
            .batches
            .iter()
            .all(|b| tracker.reserve(batch_bytes(b)))
    {
        return Ok(match limit {
            Some(n) => op_sort_limit(table, keys, n, cfg),
            None => op_sort(table, keys, cfg),
        });
    }
    let result = (|| {
        let mut sorter = ExternalSorter::new(table.cols, keys, limit, *cfg, budget.unwrap_or(0));
        sorter.push(table.batches)?;
        sorter.finish()
    })();
    result.map_err(|e: io::Error| OpErr::Failed(format!("sort spill: {e}")))
}

#[derive(Debug)]
pub(crate) struct ExternalSorter {
    store: Option<SpillStore>,
    pending: Vec<Batch>,
    budget: MemoryBudget,
    cols: Vec<ColSpec>,
    keys: Vec<(String, SortDir)>,
    runs: Vec<usize>,
    limit: usize,
    cfg: OpExecConfig,
}

impl ExternalSorter {
    pub(crate) fn new(
        cols: Vec<ColSpec>,
        keys: &[(String, SortDir)],
        limit: Option<usize>,
        cfg: OpExecConfig,
        budget: usize,
    ) -> Self {
        Self {
            store: None,
            pending: Vec::new(),
            budget: MemoryBudget::new(budget),
            cols,
            keys: keys.to_vec(),
            runs: Vec::new(),
            limit: limit.unwrap_or(usize::MAX),
            cfg,
        }
    }

    pub(crate) fn push(&mut self, batches: Vec<Batch>) -> io::Result<()> {
        if self.limit == 0 {
            return Ok(());
        }
        for batch in batches.into_iter().filter(|b| !b.is_empty()) {
            if self.store.is_none() && self.budget.reserve(batch_bytes(&batch)) {
                self.pending.push(batch);
                continue;
            }
            if self.store.is_none() {
                self.store = Some(SpillStore::new(&std::env::temp_dir())?);
                for buffered in std::mem::take(&mut self.pending) {
                    self.spill_batch(buffered)?;
                }
            }
            self.spill_batch(batch)?;
        }
        Ok(())
    }

    fn spill_batch(&mut self, batch: Batch) -> io::Result<()> {
        let store = self.store.as_mut().ok_or_else(invalid_frame)?;
        let sorted = op_sort_limit(
            VmTable {
                cols: self.cols.clone(),
                batches: vec![batch],
            },
            &self.keys,
            self.limit,
            &self.cfg,
        );
        let (id, mut writer) = store.create_run()?;
        for batch in sorted.batches {
            store.write_frame(&mut writer, &encode_batch(&batch)?)?;
        }
        writer.flush()?;
        self.runs.push(id);
        Ok(())
    }

    pub(crate) fn finish(self) -> io::Result<VmTable> {
        let cols = self.cols.clone();
        let mut batches = Vec::new();
        self.finish_into(|batch| {
            batches.push(batch);
            Ok(())
        })?;
        Ok(VmTable { cols, batches })
    }

    pub(crate) fn finish_into(
        mut self,
        mut emit: impl FnMut(Batch) -> io::Result<()>,
    ) -> io::Result<()> {
        const MERGE_WIDTH: usize = 8;
        let Some(mut store) = self.store.take() else {
            let table = op_sort_limit(
                VmTable {
                    cols: self.cols,
                    batches: self.pending,
                },
                &self.keys,
                self.limit,
                &self.cfg,
            );
            return table.batches.into_iter().try_for_each(emit);
        };
        let indices = self
            .keys
            .iter()
            .filter_map(|(name, dir)| {
                self.cols
                    .iter()
                    .position(|col| &col.name == name)
                    .map(|idx| (idx, *dir))
            })
            .collect::<Vec<_>>();
        while self.runs.len() > MERGE_WIDTH {
            let mut merged = Vec::with_capacity(self.runs.len().div_ceil(MERGE_WIDTH));
            for chunk in self.runs.chunks(MERGE_WIDTH) {
                let (id, mut writer) = store.create_run()?;
                merge_runs(
                    &store,
                    chunk,
                    &self.cols,
                    &indices,
                    self.cfg.batch_size,
                    self.limit,
                    |batch| store.write_frame(&mut writer, &encode_batch(&batch)?),
                )?;
                writer.flush()?;
                merged.push(id);
                for &run in chunk {
                    store.remove_run(run)?;
                }
            }
            self.runs = merged;
        }
        merge_runs(
            &store,
            &self.runs,
            &self.cols,
            &indices,
            self.cfg.batch_size,
            self.limit,
            &mut emit,
        )
    }
}

const PARTITIONS: usize = 16;
type GroupCounts = HashMap<KeyTuple, usize>;

struct CountSpill {
    store: SpillStore,
    files: Vec<(usize, BufWriter<File>)>,
}

pub(crate) struct PartitionedCounts {
    budget: MemoryBudget,
    types: Vec<ScalarTy>,
    counts: GroupCounts,
    spill: Option<CountSpill>,
}

impl PartitionedCounts {
    pub(crate) fn new(schema: &TableTy, keys: &[String], limit: Option<usize>) -> Self {
        let types = keys
            .iter()
            .filter_map(|key| schema.cols.iter().find(|col| &col.name == key))
            .map(|col| col.ty.clone())
            .collect();
        Self {
            budget: MemoryBudget::new(limit.unwrap_or(usize::MAX)),
            types,
            counts: HashMap::new(),
            spill: None,
        }
    }

    pub(crate) fn insert(&mut self, key: KeyTuple, count: usize) -> io::Result<()> {
        if let Some(n) = self.counts.get_mut(&key) {
            *n += count;
            return Ok(());
        }
        let bytes = key
            .vals
            .iter()
            .map(|v| match v {
                Val::Text(s) => s.len(),
                Val::Bytes(b) => b.len(),
                _ => 0,
            })
            .sum::<usize>()
            .saturating_add(96 + key.vals.len() * std::mem::size_of::<Val>());
        if !self.budget.reserve(bytes) {
            self.flush()?;
            let _ = self.budget.reserve(bytes);
        }
        self.counts.insert(key, count);
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        if self.counts.is_empty() {
            return Ok(());
        }
        let spill = match self.spill.as_mut() {
            Some(spill) => spill,
            None => {
                let mut store = SpillStore::new(&std::env::temp_dir())?;
                let files = (0..PARTITIONS)
                    .map(|_| store.create_run())
                    .collect::<io::Result<_>>()?;
                self.spill.insert(CountSpill { store, files })
            }
        };
        let mut frames: [Vec<u8>; PARTITIONS] = std::array::from_fn(|_| Vec::new());
        for (key, count) in self.counts.drain() {
            let frame = &mut frames[(key.hash as usize) & (PARTITIONS - 1)];
            write_size(frame, count);
            for (val, ty) in key.vals.iter().zip(&self.types) {
                encode_cell(frame, ty, val)?;
            }
        }
        for (frame, (_, writer)) in frames.iter().zip(&mut spill.files) {
            if !frame.is_empty() {
                spill.store.write_frame(writer, frame)?;
            }
        }
        self.budget.reset();
        Ok(())
    }

    pub(crate) fn finish(mut self) -> io::Result<GroupCounts> {
        if self.spill.is_none() {
            return Ok(self.counts);
        }
        self.flush()?;
        let Some(CountSpill { store, files }) = self.spill.take() else {
            return Ok(self.counts);
        };
        for (id, mut writer) in files {
            writer.flush()?;
            drop(writer);
            let mut reader = store.open_run(id)?;
            while let Some(frame) = store.read_frame(&mut reader)? {
                let mut bytes = frame.as_slice();
                while !bytes.is_empty() {
                    let count = read_size(&mut bytes)?;
                    let vals = self
                        .types
                        .iter()
                        .map(|ty| decode_cell(&mut bytes, ty))
                        .collect::<io::Result<_>>()?;
                    *self.counts.entry(KeyTuple::new(vals)).or_insert(0) += count;
                }
            }
            store.remove_run(id)?;
        }
        Ok(self.counts)
    }
}
