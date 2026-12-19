#![forbid(unsafe_code)]

use super::decode::{DecodedCell, LeafSpec, pull_column_cells, validate_column_mapping};
use crate::formats::{AdmissionState, RowOutcome, StreamSinks, source_extra_columns};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::budget::VmMemoryBudget;
use crate::vm::stream::IntoPushFlow;
use dana_core::ir::{Base, ExtraColumns, Payload, Source};
use parquet::basic::Repetition;
use parquet::column::reader::ColumnReader;
use parquet::file::metadata::ParquetMetaData;
use parquet::file::reader::{ChunkReader, FileReader, RowGroupReader, SerializedFileReader};
use parquet::schema::types::Type as SchemaType;
use postgres::types::private::BytesMut;
use std::collections::BTreeMap;

const MAX_FOOTER_BYTES: usize = 64 * 1024 * 1024;

#[must_use]
pub fn parquet_bytes(bytes: &[u8]) -> impl ChunkReader + 'static {
    BytesMut::from(bytes).freeze()
}

fn check_parquet_framing<R: ChunkReader>(reader: &R) -> Result<(), String> {
    let file_len = reader.len();
    if file_len < 12 {
        return Err("Parquet file is smaller than 12 bytes".into());
    }
    let head = reader
        .get_bytes(0, 4)
        .map_err(|e| format!("failed to read Parquet magic header: {e}"))?;
    if head.as_ref() != b"PAR1" {
        return Err("invalid Parquet file header magic".into());
    }
    let tail = reader
        .get_bytes(file_len - 8, 8)
        .map_err(|e| format!("failed to read Parquet magic footer: {e}"))?;
    if &tail[4..8] != b"PAR1" {
        return Err("invalid Parquet file footer magic".into());
    }
    let footer_len = u32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]]) as usize;
    if footer_len == 0 || footer_len > MAX_FOOTER_BYTES || (footer_len as u64) + 12 > file_len {
        return Err("invalid Parquet footer length".into());
    }
    Ok(())
}

pub fn read_parquet_metadata<R: ChunkReader + 'static>(
    reader: R,
) -> Result<ParquetMetaData, String> {
    check_parquet_framing(&reader)?;
    let pq = SerializedFileReader::new(reader)
        .map_err(|e| format!("malformed Parquet FileMetaData: {e}"))?;
    Ok(pq.metadata().clone())
}

enum TopLevelKind<'a> {
    Leaf {
        col_idx: usize,
        node: &'a SchemaType,
    },
    NestedGroup,
}

struct ParquetSchemaPlan {
    specs: Vec<LeafSpec>,
    has_extra: bool,
}

fn count_leaves(node: &SchemaType) -> usize {
    if node.is_primitive() {
        1
    } else {
        node.get_fields().iter().map(|f| count_leaves(f)).sum()
    }
}

fn build_schema_plan(
    root: &SchemaType,
    expected: &[(&str, Base)],
    extra: ExtraColumns,
) -> Result<ParquetSchemaPlan, String> {
    if !root.is_group() {
        return Err("nested Parquet schemas are not supported".into());
    }
    let children = root.get_fields();
    if children.is_empty() {
        return Err("Parquet schema must contain a root group and at least one leaf column".into());
    }

    let mut by_name: BTreeMap<&str, TopLevelKind<'_>> = BTreeMap::new();
    let mut has_any_nested = false;
    let mut leaf_idx = 0usize;
    for child in children {
        let kind = if child.is_group() {
            has_any_nested = true;
            leaf_idx += count_leaves(child);
            TopLevelKind::NestedGroup
        } else {
            let k = TopLevelKind::Leaf {
                col_idx: leaf_idx,
                node: child.as_ref(),
            };
            leaf_idx += 1;
            k
        };
        if by_name.insert(child.name(), kind).is_some() {
            return Err("duplicate header column in input".into());
        }
    }

    let has_extra = children.len() > expected.len();
    if extra == ExtraColumns::Reject {
        if has_any_nested {
            return Err("nested Parquet schemas are not supported".into());
        }
        if children.len() != expected.len() {
            return Err(format!(
                "header column count mismatch: expected {}, got {}",
                expected.len(),
                children.len()
            ));
        }
    }

    let mut specs = Vec::with_capacity(expected.len());
    for (raw_name, base) in expected {
        let Some(kind) = by_name.get(raw_name) else {
            return Err(format!("missing required column '{raw_name}' in header"));
        };
        let TopLevelKind::Leaf { col_idx, node } = kind else {
            return Err(format!(
                "nested or repeated Parquet column '{raw_name}' is unsupported"
            ));
        };
        let decode = validate_column_mapping(node, *base)?;
        let nullable_in_file = node.get_basic_info().has_repetition()
            && node.get_basic_info().repetition() == Repetition::OPTIONAL;
        specs.push(LeafSpec {
            col_idx: *col_idx,
            name: (*raw_name).to_owned(),
            nullable_in_file,
            decode,
        });
    }
    Ok(ParquetSchemaPlan { specs, has_extra })
}

fn verify_quarantined_rg_pages(
    rg: &dyn RowGroupReader,
    specs: &[LeafSpec],
    rg_rows: usize,
) -> Result<(), String> {
    for spec in specs {
        let mut pr = rg
            .get_column_page_reader(spec.col_idx)
            .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
        let mut seen_vals = 0usize;
        while let Some(page) = pr
            .get_next_page()
            .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?
        {
            if !matches!(page, parquet::column::page::Page::DictionaryPage { .. }) {
                seen_vals += page.num_values() as usize;
            }
        }
        if seen_vals != rg_rows {
            return Err(format!(
                "Parquet decode error on '{}': page value count mismatch ({seen_vals} != {rg_rows})",
                spec.name
            ));
        }
    }
    Ok(())
}

fn fill_row_from_batches<'a>(
    col_batches: &[Vec<DecodedCell>],
    row_idx: usize,
    source: &'a Source,
    row_buf: &mut [Payload],
) -> Option<&'a str> {
    let mut bad_col: Option<&'a str> = None;
    for (ci, col) in col_batches.iter().enumerate() {
        match &col[row_idx] {
            DecodedCell::Val(p) => row_buf[ci] = p.clone(),
            DecodedCell::BadDecode => {
                if bad_col.is_none() {
                    bad_col = Some(source.columns[ci].name.as_str());
                }
            }
        }
    }
    bad_col
}

pub fn stream_parquet_source<R: ChunkReader + 'static, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    projected_source_cols: Option<&[usize]>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    stream_parquet_source_budgeted(reader, source, projected_source_cols, None, sinks)
}

pub fn stream_parquet_source_budgeted<R: ChunkReader + 'static, FOk, FBad, ROk>(
    reader: R,
    source: &Source,
    projected_source_cols: Option<&[usize]>,
    budget: Option<&VmMemoryBudget>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    check_parquet_framing(&reader)?;
    let pq = SerializedFileReader::new(reader)
        .map_err(|e| format!("malformed Parquet FileMetaData: {e}"))?;
    let extra = source_extra_columns(source);
    let expected: Vec<(&str, Base)> = source
        .columns
        .iter()
        .map(|c| (c.raw.as_str(), c.ty.base))
        .collect();
    let root = pq.metadata().file_metadata().schema();
    let plan = build_schema_plan(root, &expected, extra)?;
    let quarantine_all_extra = plan.has_extra && extra == ExtraColumns::Quarantine;

    let mut admit = AdmissionState::with_projection(
        source,
        projected_source_cols,
        sinks.collect_ok,
        sinks.collect_bad,
        DEFAULT_BATCH_SIZE,
    );
    if let Some(b) = budget {
        admit = admit.with_budget(b);
    }
    let mut rec_line = 0usize;
    let mut col_batches: Vec<Vec<DecodedCell>> = (0..plan.specs.len())
        .map(|_| Vec::with_capacity(DEFAULT_BATCH_SIZE))
        .collect();
    let mut row_buf = vec![Payload::None; plan.specs.len()];

    for rg_idx in 0..pq.num_row_groups() {
        let rg = pq
            .get_row_group(rg_idx)
            .map_err(|e| format!("failed to open Parquet row group {rg_idx}: {e}"))?;
        let rg_rows = usize::try_from(rg.metadata().num_rows())
            .map_err(|_| "Parquet RowGroup row count overflow".to_owned())?;
        if rg_rows == 0 {
            continue;
        }
        if quarantine_all_extra {
            verify_quarantined_rg_pages(rg.as_ref(), &plan.specs, rg_rows)?;
            for _ in 0..rg_rows {
                rec_line += 1;
                admit.push_shape_error(rec_line, sinks.on_bad)?;
            }
            continue;
        }
        let mut readers: Vec<ColumnReader> = plan
            .specs
            .iter()
            .map(|spec| {
                rg.get_column_reader(spec.col_idx)
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let mut remaining = rg_rows;
        while remaining > 0 {
            let take = remaining.min(DEFAULT_BATCH_SIZE);
            for (ci, (spec, cr)) in plan.specs.iter().zip(&mut readers).enumerate() {
                pull_column_cells(cr, spec, take, &mut col_batches[ci])?;
            }
            for r in 0..take {
                rec_line += 1;
                if let Some(col_name) = fill_row_from_batches(&col_batches, r, source, &mut row_buf)
                {
                    admit.push_decode_error(rec_line, col_name, sinks.on_bad)?;
                } else if admit.admit_decoded_row(rec_line, &row_buf, sinks.on_ok, sinks.on_bad)?
                    == RowOutcome::Done
                {
                    return Ok(());
                }
            }
            remaining -= take;
        }
    }

    admit.finish(sinks.on_ok, sinks.on_bad)
}
