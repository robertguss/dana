#![forbid(unsafe_code)]

use super::cursor::{MAX_FOOTER_BYTES, read_column_chunk};
use super::decode::{ColDecodeSpec, LeafSpec, validate_column_mapping};
use super::stats::{RowGroupPred, row_group_may_match};
use super::thrift::{CompactReader, FileMetaData, Repetition, Statistics};
use crate::formats::{AdmissionState, StreamSinks, exact_header_permutation};
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use dana_core::frontend::json::{self, Json};
use dana_core::ir::{Base, Field, Payload, ScalarTy, Source};
use std::collections::BTreeSet;
use std::io::{Read, Seek, SeekFrom};

pub struct ParquetFileInfo {
    pub meta: FileMetaData,
    pub duration_cols: BTreeSet<String>,
}

pub fn read_parquet_metadata<R: Read + Seek>(reader: &mut R) -> Result<ParquetFileInfo, String> {
    let file_len = reader
        .seek(SeekFrom::End(0))
        .map_err(|e| format!("failed to seek Parquet file: {e}"))?;
    if file_len < 12 {
        return Err("Parquet file is smaller than 12 bytes".into());
    }
    let mut head = [0u8; 4];
    reader
        .seek(SeekFrom::Start(0))
        .and_then(|_| reader.read_exact(&mut head))
        .map_err(|e| format!("failed to read Parquet magic header: {e}"))?;
    if &head != b"PAR1" {
        return Err("invalid Parquet file header magic".into());
    }
    let mut tail = [0u8; 8];
    reader
        .seek(SeekFrom::End(-8))
        .and_then(|_| reader.read_exact(&mut tail))
        .map_err(|e| format!("failed to read Parquet magic footer: {e}"))?;
    if &tail[4..8] != b"PAR1" {
        return Err("invalid Parquet file footer magic".into());
    }
    let footer_len = u32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]]) as usize;
    if footer_len == 0 || footer_len > MAX_FOOTER_BYTES || (footer_len as u64) + 12 > file_len {
        return Err("invalid Parquet footer length".into());
    }
    let footer_start = file_len - 8 - (footer_len as u64);
    let mut footer_bytes = vec![0u8; footer_len];
    reader
        .seek(SeekFrom::Start(footer_start))
        .and_then(|_| reader.read_exact(&mut footer_bytes))
        .map_err(|e| format!("failed to read Parquet footer: {e}"))?;
    let mut cr = CompactReader::new(&footer_bytes);
    let meta = cr
        .read_file_metadata()
        .map_err(|e| format!("malformed Parquet FileMetaData: {e}"))?;
    let duration_cols = parse_duration_metadata(&meta);
    Ok(ParquetFileInfo {
        meta,
        duration_cols,
    })
}

fn parse_duration_metadata(meta: &FileMetaData) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for kv in &meta.key_value_metadata {
        if kv.key == "dana.duration_columns"
            && let Some(val) = &kv.value
            && let Ok(Json::Array(ref items)) = json::parse(val)
        {
            for item in items {
                if let Json::String(name) = item {
                    out.insert(name.clone());
                }
            }
        }
    }
    out
}

fn build_leaf_specs(
    info: &ParquetFileInfo,
    expected: &[(&str, Base)],
) -> Result<Vec<LeafSpec>, String> {
    let meta = &info.meta;
    if meta.schema.len() < 2 {
        return Err("Parquet schema must contain a root group and at least one leaf column".into());
    }
    let root = &meta.schema[0];
    if root.physical_type.is_some() || root.num_children != Some((meta.schema.len() - 1) as i32) {
        return Err("nested Parquet schemas are not supported".into());
    }
    let leaves = &meta.schema[1..];
    let expected_names: Vec<&str> = expected.iter().map(|(n, _)| *n).collect();
    let actual_names: Vec<&str> = leaves.iter().map(|s| s.name.as_str()).collect();
    let perm = exact_header_permutation(&expected_names, &actual_names)?;

    let mut specs = Vec::with_capacity(expected.len());
    for ((raw_name, base), &leaf_idx) in expected.iter().zip(&perm) {
        let el = &leaves[leaf_idx];
        let is_dur = info.duration_cols.contains(*raw_name);
        let decode = validate_column_mapping(el, *base, is_dur)?;
        specs.push(LeafSpec {
            col_idx: leaf_idx,
            name: (*raw_name).to_owned(),
            base: *base,
            nullable_in_file: el.repetition_type == Some(Repetition::Optional),
            decode,
        });
    }
    Ok(specs)
}

pub fn stream_parquet_source<R: Read + Seek, FOk, FBad>(
    reader: &mut R,
    source: &Source,
    projected_source_cols: Option<&[usize]>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let info = read_parquet_metadata(reader)?;
    let expected: Vec<(&str, Base)> = source
        .columns
        .iter()
        .map(|c| (c.raw.as_str(), c.ty.base))
        .collect();
    let specs = build_leaf_specs(&info, &expected)?;

    let mut admit = AdmissionState::with_projection(
        source,
        projected_source_cols,
        sinks.collect_ok,
        sinks.collect_bad,
        DEFAULT_BATCH_SIZE,
    );
    let mut rec_line = 0usize;

    for rg in &info.meta.row_groups {
        if rg.columns.len() != info.meta.schema.len() - 1 {
            return Err("Parquet RowGroup column count mismatch".into());
        }
        let rg_rows = usize::try_from(rg.num_rows)
            .map_err(|_| "Parquet RowGroup row count overflow".to_owned())?;
        if rg_rows == 0 {
            continue;
        }
        let mut decoded_cols: Vec<Vec<Payload>> = Vec::with_capacity(specs.len());
        for spec in &specs {
            let chunk = &rg.columns[spec.col_idx];
            let col_vals = read_column_chunk(reader, chunk, spec, rg_rows)
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            decoded_cols.push(col_vals);
        }

        let mut col_iters: Vec<_> = decoded_cols.into_iter().map(Vec::into_iter).collect();
        let mut row_buf = vec![Payload::None; specs.len()];
        for _ in 0..rg_rows {
            rec_line += 1;
            for (value, col) in row_buf.iter_mut().zip(&mut col_iters) {
                *value = col
                    .next()
                    .ok_or_else(|| "Parquet column ended before row group".to_owned())?;
            }
            let _ = admit.admit_decoded_row(rec_line, &row_buf, sinks.on_ok, sinks.on_bad)?;
        }
    }

    admit.finish(sinks.on_ok, sinks.on_bad)
}

pub fn read_parquet_batches<R: Read + Seek>(
    reader: &mut R,
    fields: &[Field],
    predicate: Option<&RowGroupPred>,
) -> Result<Vec<ColumnBatch>, String> {
    let info = read_parquet_metadata(reader)?;
    let expected: Vec<(&str, Base)> = fields
        .iter()
        .map(|f| (f.name.as_str(), f.ty.base))
        .collect();
    let specs = build_leaf_specs(&info, &expected)?;
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let mut batches = Vec::new();

    for rg in &info.meta.row_groups {
        if rg.columns.len() != info.meta.schema.len() - 1 {
            return Err("Parquet RowGroup column count mismatch".into());
        }
        if info.meta.has_type_defined_column_orders
            && let Some(pred) = predicate
        {
            let lookup = |col_name: &str| -> Option<(ColDecodeSpec, Option<&Statistics>)> {
                let spec = specs.iter().find(|s| s.name == col_name)?;
                let st = rg.columns[spec.col_idx]
                    .meta_data
                    .as_ref()
                    .and_then(|cm| cm.statistics.as_ref());
                Some((spec.decode, st))
            };
            if !row_group_may_match(pred, rg.num_rows, &lookup) {
                continue;
            }
        }

        let rg_rows = usize::try_from(rg.num_rows)
            .map_err(|_| "Parquet RowGroup row count overflow".to_owned())?;
        if rg_rows == 0 {
            continue;
        }
        let mut decoded_cols: Vec<Vec<Payload>> = Vec::with_capacity(specs.len());
        for spec in &specs {
            let chunk = &rg.columns[spec.col_idx];
            let col_vals = read_column_chunk(reader, chunk, spec, rg_rows)
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            decoded_cols.push(col_vals);
        }
        let mut col_iters: Vec<_> = decoded_cols.into_iter().map(Vec::into_iter).collect();
        let mut bb = BatchBuilder::new(tys.clone(), DEFAULT_BATCH_SIZE);
        let mut row_buf = vec![Payload::None; fields.len()];
        for _ in 0..rg_rows {
            for (ci, f) in fields.iter().enumerate() {
                let p = col_iters[ci].next().unwrap_or(Payload::None);
                let v = dana_core::ir::Value(f.ty, p.clone());
                if !v.valid() {
                    return Err(format!("invalid scalar payload in column '{}'", f.name));
                }
                row_buf[ci] = p;
            }
            bb.push_payloads(&row_buf);
            if bb.is_full()
                && let Some(batch) = bb.flush()
            {
                batches.push(batch);
            }
        }
        if let Some(batch) = bb.flush() {
            batches.push(batch);
        }
    }
    Ok(batches)
}
