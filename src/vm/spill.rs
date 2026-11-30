//! Out-of-core spilling operators (`src/vm/spill.rs`): external k-way merge sort,
//! grace partition-spill hash aggregation & hash join, and streaming multi-file row batches.
//!
//! All temporary spill files live inside an RAII [`SpillManager`] directory removed on drop.

use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrd};

use crate::core::bigint::BigInt;
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TagSet};
use crate::oracle::value::{TableRow, TableVal, Val, unwrap_numeric_float, val_cmp, val_eq};

static SPILL_SEQ: AtomicU64 = AtomicU64::new(0);

/// Parse a human memory limit string such as `"64KB"`, `"512MB"`, `"2GB"`, or raw bytes.
///
/// # Errors
/// Returns an error string on empty or invalid memory specifications.
pub fn parse_memory_limit(raw: &str) -> Result<usize, String> {
    let s = raw.trim().to_ascii_uppercase();
    if s.is_empty() {
        return Err("empty memory limit".to_string());
    }
    let (num_s, mult): (&str, u64) = if let Some(n) = s.strip_suffix("GB") {
        (n, 1024 * 1024 * 1024)
    } else if let Some(n) = s.strip_suffix("MB") {
        (n, 1024 * 1024)
    } else if let Some(n) = s.strip_suffix("KB") {
        (n, 1024)
    } else if let Some(n) = s.strip_suffix('B') {
        (n, 1)
    } else {
        (s.as_str(), 1)
    };
    let val = num_s
        .trim()
        .parse::<u64>()
        .map_err(|_| format!("invalid memory limit `{raw}`"))?;
    let total = val
        .checked_mul(mult)
        .and_then(|v| usize::try_from(v).ok())
        .filter(|&v| v > 0)
        .ok_or_else(|| format!("memory limit `{raw}` out of range"))?;
    Ok(total)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpillStats {
    pub runs_spilled: usize,
    pub partitions_spilled: usize,
    pub bytes_spilled: u64,
}

#[derive(Debug)]
pub struct SpillManager {
    dir: PathBuf,
    next_id: u64,
}

impl SpillManager {
    /// Create a fresh RAII temporary spill directory.
    ///
    /// # Errors
    /// Returns an error string if creating the directory fails.
    pub fn new() -> Result<Self, String> {
        let seq = SPILL_SEQ.fetch_add(1, AtomicOrd::Relaxed);
        let dir = std::env::temp_dir().join(format!("dana_spill_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        Ok(Self { dir, next_id: 0 })
    }

    pub fn next_spill_path(&mut self, prefix: &str) -> PathBuf {
        let id = self.next_id;
        self.next_id += 1;
        self.dir.join(format!("{prefix}_{id}.run"))
    }
}

impl Drop for SpillManager {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[derive(Clone, Copy, Debug)]
pub struct SortKey {
    pub col_idx: usize,
    pub desc: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpillAggOp {
    Count,
    Sum,
    Mean,
    Min,
    Max,
}

static NONE_VAL: Val = Val::OptNone;

fn compare_rows_by_keys(a: &TableRow, b: &TableRow, keys: &[SortKey]) -> Ordering {
    for k in keys {
        let va = a.cells.get(k.col_idx).unwrap_or(&NONE_VAL);
        let vb = b.cells.get(k.col_idx).unwrap_or(&NONE_VAL);
        let ord = val_cmp(va, vb);
        if ord != Ordering::Equal {
            return if k.desc { ord.reverse() } else { ord };
        }
    }
    Ordering::Equal
}

struct MergeEntry {
    row: TableRow,
    run_idx: usize,
    keys: Vec<SortKey>,
}

impl PartialEq for MergeEntry {
    fn eq(&self, other: &Self) -> bool {
        compare_rows_by_keys(&self.row, &other.row, &self.keys) == Ordering::Equal
    }
}
impl Eq for MergeEntry {}

impl PartialOrd for MergeEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for MergeEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        // Reverse ordering so `BinaryHeap` acts as a min-heap.
        compare_rows_by_keys(&other.row, &self.row, &self.keys)
            .then_with(|| other.run_idx.cmp(&self.run_idx))
    }
}

/// External k-way merge sort respecting `memory_limit_bytes`.
///
/// # Errors
/// Returns an error string on spill file I/O failure.
pub fn external_sort_table(
    tv: &TableVal,
    keys: &[SortKey],
    memory_limit_bytes: usize,
) -> Result<(TableVal, SpillStats), String> {
    let mut mgr = SpillManager::new()?;
    let mut run_paths: Vec<PathBuf> = Vec::new();
    let mut stats = SpillStats::default();
    let budget = memory_limit_bytes.max(1024);

    let mut chunk: Vec<TableRow> = Vec::new();
    let mut chunk_bytes = 0usize;
    for row in &tv.rows {
        let est = estimate_row_bytes(row);
        if !chunk.is_empty() && chunk_bytes + est > budget {
            chunk.sort_by(|a, b| compare_rows_by_keys(a, b, keys));
            let path = mgr.next_spill_path("sort");
            let written = write_row_run(&path, &chunk)?;
            stats.runs_spilled += 1;
            stats.bytes_spilled += written;
            run_paths.push(path);
            chunk.clear();
            chunk_bytes = 0;
        }
        chunk.push(row.clone());
        chunk_bytes += est;
    }

    if run_paths.is_empty() {
        chunk.sort_by(|a, b| compare_rows_by_keys(a, b, keys));
        return Ok((
            TableVal {
                cols: tv.cols.clone(),
                rows: chunk,
            },
            stats,
        ));
    }

    if !chunk.is_empty() {
        chunk.sort_by(|a, b| compare_rows_by_keys(a, b, keys));
        let path = mgr.next_spill_path("sort");
        let written = write_row_run(&path, &chunk)?;
        stats.runs_spilled += 1;
        stats.bytes_spilled += written;
        run_paths.push(path);
    }

    let mut readers: Vec<BufReader<File>> = Vec::with_capacity(run_paths.len());
    let mut heap: BinaryHeap<MergeEntry> = BinaryHeap::new();
    for (idx, path) in run_paths.iter().enumerate() {
        let f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut r = BufReader::new(f);
        if let Some(first) = read_encoded_row(&mut r)? {
            heap.push(MergeEntry {
                row: first,
                run_idx: idx,
                keys: keys.to_vec(),
            });
        }
        readers.push(r);
    }

    let mut merged = Vec::with_capacity(tv.rows.len());
    while let Some(top) = heap.pop() {
        let ridx = top.run_idx;
        merged.push(top.row);
        if let Some(next_row) = read_encoded_row(&mut readers[ridx])? {
            heap.push(MergeEntry {
                row: next_row,
                run_idx: ridx,
                keys: keys.to_vec(),
            });
        }
    }

    Ok((
        TableVal {
            cols: tv.cols.clone(),
            rows: merged,
        },
        stats,
    ))
}

/// Grace partition-spill hash aggregation: partitions input by `group_col_idx` into `partitions`
/// disk-backed buckets, then aggregates one bucket at a time in bounded RAM.
///
/// # Errors
/// Returns an error string on invalid column indices or spill I/O failure.
pub fn grace_hash_aggregate(
    tv: &TableVal,
    group_col_idx: usize,
    val_col_idx: usize,
    op: SpillAggOp,
    out_col_name: &str,
    partitions: usize,
) -> Result<(TableVal, SpillStats), String> {
    let gspec = tv
        .cols
        .get(group_col_idx)
        .ok_or_else(|| "invalid group column index".to_string())?;
    let p_count = partitions.max(2);
    let mut mgr = SpillManager::new()?;
    let mut stats = SpillStats::default();

    let mut part_paths = Vec::with_capacity(p_count);
    let mut writers = Vec::with_capacity(p_count);
    for p in 0..p_count {
        let path = mgr.next_spill_path(&format!("agg_p{p}"));
        let f = File::create(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        part_paths.push(path);
        writers.push(BufWriter::new(f));
    }
    stats.partitions_spilled = p_count;

    for row in &tv.rows {
        let key_v = row.cells.get(group_col_idx).unwrap_or(&NONE_VAL);
        let bucket = (hash_val_fnv1a(key_v) as usize) % p_count;
        let n = write_encoded_row(&mut writers[bucket], row)?;
        stats.bytes_spilled += n;
    }
    for w in &mut writers {
        w.flush().map_err(|e| e.to_string())?;
    }
    drop(writers);

    let mut out_rows: Vec<TableRow> = Vec::new();
    for path in &part_paths {
        let f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut reader = BufReader::new(f);
        type SpillGroupAcc = (Val, usize, f64, Option<f64>, Option<f64>);
        let mut groups: Vec<SpillGroupAcc> = Vec::new();
        let mut key_to_idx: HashMap<u64, Vec<usize>> = HashMap::new();

        while let Some(row) = read_encoded_row(&mut reader)? {
            let kv = row
                .cells
                .get(group_col_idx)
                .cloned()
                .unwrap_or(Val::OptNone);
            let num = row.cells.get(val_col_idx).and_then(unwrap_numeric_float);
            let h = hash_val_fnv1a(&kv);
            let slot = key_to_idx
                .get(&h)
                .and_then(|cands| cands.iter().copied().find(|&gi| val_eq(&groups[gi].0, &kv)));
            let gi = match slot {
                Some(i) => i,
                None => {
                    let i = groups.len();
                    groups.push((kv, 0, 0.0, None, None));
                    key_to_idx.entry(h).or_default().push(i);
                    i
                }
            };
            let g = &mut groups[gi];
            g.1 += 1;
            if let Some(x) = num {
                g.2 += x;
                g.3 = Some(g.3.map_or(x, |m| m.min(x)));
                g.4 = Some(g.4.map_or(x, |m| m.max(x)));
            }
        }

        for (kv, cnt, sum, min_v, max_v) in groups {
            let agg_v = match op {
                SpillAggOp::Count => Val::Int(BigInt::from(cnt as i64)),
                SpillAggOp::Sum => Val::Float(Float64::from_f64(sum)),
                SpillAggOp::Mean => Val::Float(Float64::from_f64(sum / (cnt.max(1) as f64))),
                SpillAggOp::Min => Val::Float(Float64::from_f64(min_v.unwrap_or(0.0))),
                SpillAggOp::Max => Val::Float(Float64::from_f64(max_v.unwrap_or(0.0))),
            };
            out_rows.push(TableRow {
                cells: vec![kv, agg_v],
                group_meta: None,
            });
        }
    }

    out_rows.sort_by(|a, b| val_cmp(&a.cells[0], &b.cells[0]));
    let out_ty = match op {
        SpillAggOp::Count => ScalarTy::Int,
        _ => ScalarTy::Float,
    };
    Ok((
        TableVal {
            cols: vec![
                gspec.clone(),
                ColSpec {
                    name: out_col_name.to_string(),
                    ty: out_ty,
                    tags: TagSet::empty(),
                    bucketed: false,
                    agg_kind: AggKind::Raw,
                },
            ],
            rows: out_rows,
        },
        stats,
    ))
}

/// Grace partition-spill hash inner join over `(left_key_idx, right_key_idx)` in bounded RAM.
///
/// # Errors
/// Returns an error string on spill I/O errors.
pub fn grace_hash_join(
    left: &TableVal,
    right: &TableVal,
    left_key_idx: usize,
    right_key_idx: usize,
    partitions: usize,
) -> Result<(TableVal, SpillStats), String> {
    let p_count = partitions.max(2);
    let mut mgr = SpillManager::new()?;
    let mut stats = SpillStats {
        partitions_spilled: p_count * 2,
        ..SpillStats::default()
    };

    let mut l_paths = Vec::with_capacity(p_count);
    let mut r_paths = Vec::with_capacity(p_count);
    let mut l_writers = Vec::with_capacity(p_count);
    let mut r_writers = Vec::with_capacity(p_count);
    for p in 0..p_count {
        let lp = mgr.next_spill_path(&format!("join_l{p}"));
        let rp = mgr.next_spill_path(&format!("join_r{p}"));
        l_writers.push(BufWriter::new(
            File::create(&lp).map_err(|e| format!("{}: {e}", lp.display()))?,
        ));
        r_writers.push(BufWriter::new(
            File::create(&rp).map_err(|e| format!("{}: {e}", rp.display()))?,
        ));
        l_paths.push(lp);
        r_paths.push(rp);
    }

    for row in &left.rows {
        let kv = row.cells.get(left_key_idx).unwrap_or(&NONE_VAL);
        let b = (hash_val_fnv1a(kv) as usize) % p_count;
        stats.bytes_spilled += write_encoded_row(&mut l_writers[b], row)?;
    }
    for row in &right.rows {
        let kv = row.cells.get(right_key_idx).unwrap_or(&NONE_VAL);
        let b = (hash_val_fnv1a(kv) as usize) % p_count;
        stats.bytes_spilled += write_encoded_row(&mut r_writers[b], row)?;
    }
    for w in l_writers.iter_mut().chain(r_writers.iter_mut()) {
        w.flush().map_err(|e| e.to_string())?;
    }
    drop(l_writers);
    drop(r_writers);

    let mut out_cols = left.cols.clone();
    for (ci, c) in right.cols.iter().enumerate() {
        if ci != right_key_idx {
            out_cols.push(c.clone());
        }
    }

    let mut out_rows = Vec::new();
    for p in 0..p_count {
        let mut r_reader = BufReader::new(
            File::open(&r_paths[p]).map_err(|e| format!("{}: {e}", r_paths[p].display()))?,
        );
        let mut r_rows = Vec::new();
        let mut r_index: HashMap<u64, Vec<usize>> = HashMap::new();
        while let Some(rr) = read_encoded_row(&mut r_reader)? {
            let kv = rr.cells.get(right_key_idx).unwrap_or(&NONE_VAL);
            if !matches!(kv, Val::OptNone) {
                let h = hash_val_fnv1a(kv);
                let idx = r_rows.len();
                r_rows.push(rr);
                r_index.entry(h).or_default().push(idx);
            }
        }
        let mut l_reader = BufReader::new(
            File::open(&l_paths[p]).map_err(|e| format!("{}: {e}", l_paths[p].display()))?,
        );
        while let Some(lr) = read_encoded_row(&mut l_reader)? {
            let lkv = lr.cells.get(left_key_idx).unwrap_or(&NONE_VAL);
            if matches!(lkv, Val::OptNone) {
                continue;
            }
            let h = hash_val_fnv1a(lkv);
            if let Some(cands) = r_index.get(&h) {
                for &ri in cands {
                    let rkv = r_rows[ri].cells.get(right_key_idx).unwrap_or(&NONE_VAL);
                    if val_eq(lkv, rkv) {
                        let mut merged = lr.cells.clone();
                        for (ci, cell) in r_rows[ri].cells.iter().enumerate() {
                            if ci != right_key_idx {
                                merged.push(cell.clone());
                            }
                        }
                        out_rows.push(TableRow {
                            cells: merged,
                            group_meta: None,
                        });
                    }
                }
            }
        }
    }

    Ok((
        TableVal {
            cols: out_cols,
            rows: out_rows,
        },
        stats,
    ))
}

/// Streaming multi-file line-chunked CSV reader yielding bounded `batch_size` row batches across
/// arbitrarily many files without materializing all rows into RAM.
#[derive(Debug)]
pub struct StreamingCsvBatchReader {
    files: Vec<PathBuf>,
    file_idx: usize,
    cur_reader: Option<BufReader<File>>,
    batch_size: usize,
    headers: Vec<String>,
}

impl StreamingCsvBatchReader {
    /// Open a list of CSV files for streaming batch consumption.
    ///
    /// # Errors
    /// Returns an error string if the file list is empty or the first file cannot be opened.
    pub fn open(files: Vec<PathBuf>, batch_size: usize) -> Result<Self, String> {
        if files.is_empty() {
            return Err("streaming reader requires at least one CSV file".to_string());
        }
        let mut reader = Self {
            files,
            file_idx: 0,
            cur_reader: None,
            batch_size: batch_size.max(1),
            headers: Vec::new(),
        };
        reader.open_next_file()?;
        Ok(reader)
    }

    #[must_use]
    pub fn headers(&self) -> &[String] {
        &self.headers
    }

    fn open_next_file(&mut self) -> Result<bool, String> {
        if self.file_idx >= self.files.len() {
            self.cur_reader = None;
            return Ok(false);
        }
        let path = &self.files[self.file_idx];
        self.file_idx += 1;
        let f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut br = BufReader::new(f);
        let mut hdr_line = String::new();
        let _ = br.read_line(&mut hdr_line).map_err(|e| e.to_string())?;
        if self.headers.is_empty() {
            self.headers = hdr_line
                .trim_end_matches(['\r', '\n'])
                .split(',')
                .map(|s| s.trim().to_string())
                .collect();
        }
        self.cur_reader = Some(br);
        Ok(true)
    }

    /// Read the next chunk of up to `batch_size` rows as text vectors (`None` on EOF).
    ///
    /// # Errors
    /// Returns an error string on I/O failure.
    pub fn next_batch(&mut self) -> Result<Option<Vec<Vec<String>>>, String> {
        let mut batch = Vec::with_capacity(self.batch_size);
        while batch.len() < self.batch_size {
            let Some(ref mut br) = self.cur_reader else {
                break;
            };
            let mut line = String::new();
            let n = br.read_line(&mut line).map_err(|e| e.to_string())?;
            if n == 0 {
                if !self.open_next_file()? {
                    break;
                }
                continue;
            }
            let trimmed = line.trim_end_matches(['\r', '\n']);
            if trimmed.is_empty() {
                continue;
            }
            batch.push(trimmed.split(',').map(str::to_string).collect());
        }
        if batch.is_empty() {
            Ok(None)
        } else {
            Ok(Some(batch))
        }
    }
}

fn estimate_row_bytes(row: &TableRow) -> usize {
    let mut sum = 32usize;
    for cell in &row.cells {
        sum += estimate_val_bytes(cell);
    }
    sum
}

fn estimate_val_bytes(v: &Val) -> usize {
    match v {
        Val::Text(s) => 24 + s.len(),
        Val::Bytes(b) => 24 + b.len(),
        Val::OptSome(inner) => 8 + estimate_val_bytes(inner),
        _ => 24,
    }
}

fn hash_val_fnv1a(v: &Val) -> u64 {
    let mut h: u64 = 14_695_981_039_346_656_037;
    let mut mix = |bytes: &[u8]| {
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(1_099_511_628_211);
        }
    };
    match v {
        Val::OptNone => mix(&[0]),
        Val::OptSome(inner) => return hash_val_fnv1a(inner),
        Val::Bool(b) => mix(&[1, u8::from(*b)]),
        Val::Int(n) => {
            mix(&[2]);
            mix(&n.to_i64().unwrap_or(0).to_le_bytes());
        }
        Val::Float(f) => {
            mix(&[3]);
            mix(&f.to_f64().to_bits().to_le_bytes());
        }
        Val::Decimal(d) => {
            mix(&[4]);
            mix(d.to_string().as_bytes());
        }
        Val::Text(s) => {
            mix(&[5]);
            mix(s.as_bytes());
        }
        Val::Date(d) => {
            mix(&[6]);
            mix(&d.to_i64().unwrap_or(0).to_le_bytes());
        }
        Val::Timestamp(t) => {
            mix(&[7]);
            mix(&t.to_i64().unwrap_or(0).to_le_bytes());
        }
        Val::Bytes(b) => {
            mix(&[8]);
            mix(b);
        }
        other => mix(format!("{other:?}").as_bytes()),
    }
    h
}

fn write_row_run(path: &Path, rows: &[TableRow]) -> Result<u64, String> {
    let f = File::create(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut w = BufWriter::new(f);
    let mut total = 0u64;
    for r in rows {
        total += write_encoded_row(&mut w, r)?;
    }
    w.flush().map_err(|e| e.to_string())?;
    Ok(total)
}

fn write_encoded_row<W: Write>(w: &mut W, row: &TableRow) -> Result<u64, String> {
    let mut buf = Vec::new();
    let count = u32::try_from(row.cells.len()).map_err(|_| "row too wide".to_string())?;
    buf.extend_from_slice(&count.to_le_bytes());
    for cell in &row.cells {
        encode_val(&mut buf, cell);
    }
    let len = u32::try_from(buf.len()).map_err(|_| "encoded row too large".to_string())?;
    w.write_all(&len.to_le_bytes()).map_err(|e| e.to_string())?;
    w.write_all(&buf).map_err(|e| e.to_string())?;
    Ok((4 + buf.len()) as u64)
}

fn read_encoded_row<R: Read>(r: &mut R) -> Result<Option<TableRow>, String> {
    let mut len_buf = [0u8; 4];
    match r.read_exact(&mut len_buf) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e.to_string()),
    }
    let len = u32::from_le_bytes(len_buf) as usize;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf).map_err(|e| e.to_string())?;
    let mut pos = 0usize;
    let count = read_u32(&buf, &mut pos)? as usize;
    let mut cells = Vec::with_capacity(count);
    for _ in 0..count {
        cells.push(decode_val(&buf, &mut pos)?);
    }
    Ok(Some(TableRow {
        cells,
        group_meta: None,
    }))
}

fn encode_val(out: &mut Vec<u8>, v: &Val) {
    match v {
        Val::OptNone => out.push(0),
        Val::OptSome(inner) => {
            out.push(1);
            encode_val(out, inner);
        }
        Val::Bool(b) => {
            out.push(2);
            out.push(u8::from(*b));
        }
        Val::Int(n) => {
            out.push(3);
            let s = n.to_string();
            out.extend_from_slice(&(s.len() as u32).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        }
        Val::Float(f) => {
            out.push(4);
            out.extend_from_slice(&f.to_f64().to_bits().to_le_bytes());
        }
        Val::Decimal(d) => {
            out.push(5);
            let s = d.to_string();
            out.extend_from_slice(&(s.len() as u32).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        }
        Val::Text(s) => {
            out.push(6);
            out.extend_from_slice(&(s.len() as u32).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        }
        Val::Date(d) => {
            out.push(7);
            out.extend_from_slice(&d.to_i64().unwrap_or(0).to_le_bytes());
        }
        Val::Timestamp(t) => {
            out.push(8);
            out.extend_from_slice(&t.to_i64().unwrap_or(0).to_le_bytes());
        }
        Val::Bytes(b) => {
            out.push(9);
            out.extend_from_slice(&(b.len() as u32).to_le_bytes());
            out.extend_from_slice(b);
        }
        _ => out.push(0),
    }
}

fn decode_val(buf: &[u8], pos: &mut usize) -> Result<Val, String> {
    if *pos >= buf.len() {
        return Err("truncated spill record".to_string());
    }
    let tag = buf[*pos];
    *pos += 1;
    match tag {
        0 => Ok(Val::OptNone),
        1 => Ok(Val::OptSome(Box::new(decode_val(buf, pos)?))),
        2 => {
            let b = *buf.get(*pos).ok_or("truncated Bool")?;
            *pos += 1;
            Ok(Val::Bool(b != 0))
        }
        3 => {
            let s = read_str(buf, pos)?;
            let bi = s
                .parse::<BigInt>()
                .map_err(|_| "corrupt BigInt in spill".to_string())?;
            Ok(Val::Int(bi))
        }
        4 => {
            let bits = read_u64(buf, pos)?;
            Ok(Val::Float(Float64::from_f64(f64::from_bits(bits))))
        }
        5 => {
            let s = read_str(buf, pos)?;
            let bi = s
                .parse::<BigInt>()
                .map_err(|_| "corrupt Decimal in spill".to_string())?;
            Ok(Val::Decimal(bi))
        }
        6 => Ok(Val::Text(read_str(buf, pos)?)),
        7 => Ok(Val::Date(BigInt::from(read_u64(buf, pos)? as i64))),
        8 => Ok(Val::Timestamp(BigInt::from(read_u64(buf, pos)? as i64))),
        9 => {
            let len = read_u32(buf, pos)? as usize;
            if *pos + len > buf.len() {
                return Err("truncated Bytes".to_string());
            }
            let slice = buf[*pos..*pos + len].to_vec();
            *pos += len;
            Ok(Val::Bytes(slice))
        }
        other => Err(format!("unknown spill value tag {other}")),
    }
}

fn read_u32(buf: &[u8], pos: &mut usize) -> Result<u32, String> {
    if *pos + 4 > buf.len() {
        return Err("truncated u32".to_string());
    }
    let arr: [u8; 4] = buf[*pos..*pos + 4].try_into().map_err(|_| "u32 slice")?;
    *pos += 4;
    Ok(u32::from_le_bytes(arr))
}

fn read_u64(buf: &[u8], pos: &mut usize) -> Result<u64, String> {
    if *pos + 8 > buf.len() {
        return Err("truncated u64".to_string());
    }
    let arr: [u8; 8] = buf[*pos..*pos + 8].try_into().map_err(|_| "u64 slice")?;
    *pos += 8;
    Ok(u64::from_le_bytes(arr))
}

fn read_str(buf: &[u8], pos: &mut usize) -> Result<String, String> {
    let len = read_u32(buf, pos)? as usize;
    if *pos + len > buf.len() {
        return Err("truncated string".to_string());
    }
    let s = std::str::from_utf8(&buf[*pos..*pos + len])
        .map_err(|_| "invalid UTF-8 in spill".to_string())?
        .to_string();
    *pos += len;
    Ok(s)
}
