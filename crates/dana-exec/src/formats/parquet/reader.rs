#![forbid(unsafe_code)]

use super::cursor::{ColumnChunkCursor, MAX_FOOTER_BYTES};
use super::decode::{ColDecodeSpec, LeafSpec, validate_column_mapping};
use super::stats::{RowGroupPred, row_group_may_match};
use super::thrift::{CompactReader, FileMetaData, Repetition, SchemaElement, Statistics};
use crate::formats::{AdmissionState, RowOutcome, StreamSinks, source_extra_columns};
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::stream::IntoPushFlow;
use dana_core::frontend::json::{self, Json};
use dana_core::ir::{Base, ExtraColumns, Field, Payload, ScalarTy, Source};
use std::collections::{BTreeMap, BTreeSet};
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

enum TopLevelKind<'a> {
    Leaf {
        col_idx: usize,
        element: &'a SchemaElement,
    },
    NestedGroup,
}

struct TopLevelField<'a> {
    name: &'a str,
    kind: TopLevelKind<'a>,
}

struct ParquetSchemaPlan {
    specs: Vec<LeafSpec>,
    total_leaf_cols: usize,
    has_extra: bool,
}

fn inspect_top_level_schema(
    schema: &[SchemaElement],
) -> Result<(Vec<TopLevelField<'_>>, usize), String> {
    if schema.len() < 2 {
        return Err("Parquet schema must contain a root group and at least one leaf column".into());
    }
    let root = &schema[0];
    if root.physical_type.is_some() {
        return Err("nested Parquet schemas are not supported".into());
    }
    let root_children = usize::try_from(root.num_children.unwrap_or(-1))
        .map_err(|_| "invalid Parquet root schema children count".to_owned())?;
    if root_children == 0 || root_children >= schema.len() {
        return Err("invalid Parquet root schema children count".into());
    }
    let mut top_fields = Vec::with_capacity(root_children);
    let mut cursor = 1usize;
    let mut leaf_idx = 0usize;

    for _ in 0..root_children {
        let el = schema
            .get(cursor)
            .ok_or_else(|| "truncated Parquet schema tree".to_owned())?;
        cursor += 1;
        if let Some(child_count) = el.num_children {
            let n = usize::try_from(child_count)
                .map_err(|_| "invalid Parquet nested schema children count".to_owned())?;
            if n > schema.len() - cursor {
                return Err("truncated Parquet nested schema".into());
            }
            let mut stack = vec![n];
            while let Some(rem) = stack.pop() {
                if rem == 0 {
                    continue;
                }
                if rem > 1 {
                    stack.push(rem - 1);
                }
                let sub = schema
                    .get(cursor)
                    .ok_or_else(|| "truncated Parquet nested schema".to_owned())?;
                cursor += 1;
                if let Some(sub_count) = sub.num_children {
                    let sn = usize::try_from(sub_count)
                        .map_err(|_| "invalid Parquet nested schema children count".to_owned())?;
                    if sn > schema.len() - cursor {
                        return Err("truncated Parquet nested schema".into());
                    }
                    stack.push(sn);
                } else {
                    leaf_idx += 1;
                }
            }
            top_fields.push(TopLevelField {
                name: el.name.as_str(),
                kind: TopLevelKind::NestedGroup,
            });
        } else {
            top_fields.push(TopLevelField {
                name: el.name.as_str(),
                kind: TopLevelKind::Leaf {
                    col_idx: leaf_idx,
                    element: el,
                },
            });
            leaf_idx += 1;
        }
    }
    if cursor != schema.len() {
        return Err("malformed Parquet schema tree with trailing elements".into());
    }
    Ok((top_fields, leaf_idx))
}

fn build_schema_plan(
    info: &ParquetFileInfo,
    expected: &[(&str, Base)],
    extra: ExtraColumns,
) -> Result<ParquetSchemaPlan, String> {
    let (top_fields, total_leaf_cols) = inspect_top_level_schema(&info.meta.schema)?;
    let mut by_name: BTreeMap<&str, &TopLevelKind<'_>> = BTreeMap::new();
    let mut has_any_nested = false;
    for field in &top_fields {
        if matches!(field.kind, TopLevelKind::NestedGroup) {
            has_any_nested = true;
        }
        if by_name.insert(field.name, &field.kind).is_some() {
            return Err("duplicate header column in input".into());
        }
    }

    let has_extra = top_fields.len() > expected.len();
    if extra == ExtraColumns::Reject {
        if has_any_nested {
            return Err("nested Parquet schemas are not supported".into());
        }
        if top_fields.len() != expected.len() {
            return Err(format!(
                "header column count mismatch: expected {}, got {}",
                expected.len(),
                top_fields.len()
            ));
        }
    }

    let mut specs = Vec::with_capacity(expected.len());
    for (raw_name, base) in expected {
        let Some(kind) = by_name.get(raw_name).copied() else {
            return Err(format!("missing required column '{raw_name}' in header"));
        };
        let TopLevelKind::Leaf { col_idx, element } = kind else {
            return Err(format!(
                "nested or repeated Parquet column '{raw_name}' is unsupported"
            ));
        };
        let is_dur = info.duration_cols.contains(*raw_name);
        let decode = validate_column_mapping(element, *base, is_dur)?;
        specs.push(LeafSpec {
            col_idx: *col_idx,
            name: (*raw_name).to_owned(),
            base: *base,
            nullable_in_file: element.repetition_type == Some(Repetition::Optional),
            decode,
        });
    }
    Ok(ParquetSchemaPlan {
        specs,
        total_leaf_cols,
        has_extra,
    })
}

pub fn stream_parquet_source<R: Read + Seek, FOk, FBad, ROk>(
    reader: &mut R,
    source: &Source,
    projected_source_cols: Option<&[usize]>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    ROk: IntoPushFlow,
    FOk: FnMut(ColumnBatch) -> Result<ROk, String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let info = read_parquet_metadata(reader)?;
    let extra = source_extra_columns(source);
    let expected: Vec<(&str, Base)> = source
        .columns
        .iter()
        .map(|c| (c.raw.as_str(), c.ty.base))
        .collect();
    let plan = build_schema_plan(&info, &expected, extra)?;
    let quarantine_all_extra = plan.has_extra && extra == ExtraColumns::Quarantine;

    let mut admit = AdmissionState::with_projection(
        source,
        projected_source_cols,
        sinks.collect_ok,
        sinks.collect_bad,
        DEFAULT_BATCH_SIZE,
    );
    let mut rec_line = 0usize;

    let mut col_batches: Vec<Vec<Payload>> = (0..plan.specs.len())
        .map(|_| Vec::with_capacity(DEFAULT_BATCH_SIZE))
        .collect();
    let mut row_buf = vec![Payload::None; plan.specs.len()];

    for rg in &info.meta.row_groups {
        if rg.columns.len() != plan.total_leaf_cols {
            return Err("Parquet RowGroup column count mismatch".into());
        }
        let rg_rows = usize::try_from(rg.num_rows)
            .map_err(|_| "Parquet RowGroup row count overflow".to_owned())?;
        if rg_rows == 0 {
            continue;
        }
        let mut cursors: Vec<ColumnChunkCursor<'_>> = plan
            .specs
            .iter()
            .map(|spec| {
                ColumnChunkCursor::new(&rg.columns[spec.col_idx], spec, rg_rows)
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if quarantine_all_extra {
            for (spec, cursor) in plan.specs.iter().zip(&mut cursors) {
                cursor
                    .validate_framing(reader)
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            }
            for _ in 0..rg_rows {
                rec_line += 1;
                admit.push_shape_error(rec_line, sinks.on_bad)?;
            }
            continue;
        }

        let mut remaining = rg_rows;
        while remaining > 0 {
            let take = remaining.min(DEFAULT_BATCH_SIZE);
            for (ci, (spec, cursor)) in plan.specs.iter().zip(&mut cursors).enumerate() {
                cursor
                    .pull_into(reader, take, &mut col_batches[ci])
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            }
            let mut col_iters: Vec<_> = col_batches.iter_mut().map(|col| col.drain(..)).collect();
            for _ in 0..take {
                rec_line += 1;
                for (slot, col) in row_buf.iter_mut().zip(&mut col_iters) {
                    *slot = col.next().unwrap_or(Payload::None);
                }
                if admit.admit_decoded_row(rec_line, &row_buf, sinks.on_ok, sinks.on_bad)?
                    == RowOutcome::Done
                {
                    return Ok(());
                }
            }
            remaining -= take;
        }
        for (spec, cursor) in plan.specs.iter().zip(&cursors) {
            cursor
                .finish_row_group()
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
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
    let plan = build_schema_plan(&info, &expected, ExtraColumns::Reject)?;
    let specs = &plan.specs;
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let mut batches = Vec::new();

    for rg in &info.meta.row_groups {
        if rg.columns.len() != plan.total_leaf_cols {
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
        let mut cursors: Vec<ColumnChunkCursor<'_>> = specs
            .iter()
            .map(|spec| {
                ColumnChunkCursor::new(&rg.columns[spec.col_idx], spec, rg_rows)
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut col_batches: Vec<Vec<Payload>> = (0..specs.len())
            .map(|_| Vec::with_capacity(DEFAULT_BATCH_SIZE))
            .collect();
        let mut bb = BatchBuilder::new(tys.clone(), DEFAULT_BATCH_SIZE);
        let mut row_buf = vec![Payload::None; fields.len()];
        let mut remaining = rg_rows;
        while remaining > 0 {
            let take = remaining.min(DEFAULT_BATCH_SIZE);
            for (ci, (spec, cursor)) in specs.iter().zip(&mut cursors).enumerate() {
                cursor
                    .pull_into(reader, take, &mut col_batches[ci])
                    .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            }
            let mut col_iters: Vec<_> = col_batches.iter_mut().map(|col| col.drain(..)).collect();
            for _ in 0..take {
                for ((slot, col), f) in row_buf.iter_mut().zip(&mut col_iters).zip(fields) {
                    let p = col.next().unwrap_or(Payload::None);
                    let v = dana_core::ir::Value(f.ty, p.clone());
                    if !v.valid() {
                        return Err(format!("invalid scalar payload in column '{}'", f.name));
                    }
                    *slot = p;
                }
                bb.push_payloads(&row_buf);
                if bb.is_full()
                    && let Some(batch) = bb.flush()
                {
                    batches.push(batch);
                }
            }
            remaining -= take;
        }
        for (spec, cursor) in specs.iter().zip(&cursors) {
            cursor
                .finish_row_group()
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
        }
        if let Some(batch) = bb.flush() {
            batches.push(batch);
        }
    }
    Ok(batches)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formats::parquet::ParquetCompression;
    use crate::formats::parquet::thrift::{
        ColumnChunk, ColumnMetaData, CompactWriter, CompressionCodec, DataPageHeader, Encoding,
        FileMetaData, PageHeader, PageType, PhysicalType, Repetition, RowGroup, SchemaElement,
    };
    use crate::formats::parquet::writer::ParquetWriter;
    use dana_core::ir::{
        Adapter, ColGrain, Column as IrColumn, ExtraColumns, Gen, Grain, Label, Risk, SourceTy,
        TableTy, Trust, Value,
    };
    use std::cell::Cell;
    use std::io::Cursor;
    use std::rc::Rc;

    struct TrackingReader {
        inner: Cursor<Vec<u8>>,
        max_page_read_end: Rc<Cell<u64>>,
        footer_start: u64,
    }

    impl Read for TrackingReader {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            let pos = self.inner.position();
            let n = self.inner.read(buf)?;
            let end = pos + n as u64;
            if pos >= 4 && end <= self.footer_start && end > self.max_page_read_end.get() {
                self.max_page_read_end.set(end);
            }
            Ok(n)
        }
    }

    impl Seek for TrackingReader {
        fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
            self.inner.seek(pos)
        }
    }

    fn build_multipage_single_rg(pages: usize, rows_per_page: usize) -> (Vec<u8>, u64, u64) {
        let mut buf = b"PAR1".to_vec();
        let col0_start = buf.len() as i64;
        let mut col0_page3_end = 0u64;
        for p in 0..pages {
            let mut vals = Vec::with_capacity(rows_per_page * 8);
            for r in 0..rows_per_page {
                let v = (p * rows_per_page + r) as i64;
                vals.extend_from_slice(&v.to_le_bytes());
            }
            let ph = PageHeader {
                page_type: PageType::DataPage,
                uncompressed_page_size: vals.len() as i32,
                compressed_page_size: vals.len() as i32,
                crc: None,
                data_page_header: Some(DataPageHeader {
                    num_values: rows_per_page as i32,
                    encoding: Encoding::Plain,
                    definition_level_encoding: Encoding::Rle,
                    repetition_level_encoding: Encoding::Rle,
                    statistics: None,
                }),
                dictionary_page_header: None,
                data_page_header_v2: None,
            };
            let mut cw = CompactWriter::new();
            cw.write_page_header(&ph);
            buf.extend_from_slice(&cw.into_bytes());
            buf.extend_from_slice(&vals);
            if p == 2 {
                col0_page3_end = buf.len() as u64;
            }
        }
        let col0_len = buf.len() as i64 - col0_start;
        let total_rows = (pages * rows_per_page) as i64;
        let footer_start = buf.len() as u64;
        let meta = FileMetaData {
            version: 1,
            schema: vec![
                SchemaElement {
                    physical_type: None,
                    type_length: None,
                    repetition_type: None,
                    name: "root".into(),
                    num_children: Some(1),
                    converted_type: None,
                    scale: None,
                    precision: None,
                    field_id: None,
                    logical_type: None,
                },
                SchemaElement {
                    physical_type: Some(PhysicalType::Int64),
                    type_length: None,
                    repetition_type: Some(Repetition::Required),
                    name: "id".into(),
                    num_children: None,
                    converted_type: None,
                    scale: None,
                    precision: None,
                    field_id: None,
                    logical_type: None,
                },
            ],
            num_rows: total_rows,
            row_groups: vec![RowGroup {
                columns: vec![ColumnChunk {
                    file_path: None,
                    file_offset: col0_start,
                    meta_data: Some(ColumnMetaData {
                        physical_type: PhysicalType::Int64,
                        encodings: vec![Encoding::Plain],
                        path_in_schema: vec!["id".into()],
                        codec: CompressionCodec::Uncompressed,
                        num_values: total_rows,
                        total_uncompressed_size: col0_len,
                        total_compressed_size: col0_len,
                        key_value_metadata: vec![],
                        data_page_offset: col0_start,
                        index_page_offset: None,
                        dictionary_page_offset: None,
                        statistics: None,
                    }),
                }],
                total_byte_size: col0_len,
                num_rows: total_rows,
                file_offset: Some(col0_start),
                total_compressed_size: Some(col0_len),
                ordinal: Some(0),
            }],
            key_value_metadata: vec![],
            created_by: None,
            has_type_defined_column_orders: false,
        };
        let mut fw = CompactWriter::new();
        fw.write_file_metadata(&meta);
        let footer = fw.into_bytes();
        let footer_len = footer.len() as u32;
        buf.extend_from_slice(&footer);
        buf.extend_from_slice(&footer_len.to_le_bytes());
        buf.extend_from_slice(b"PAR1");
        (buf, col0_page3_end, footer_start)
    }

    #[test]
    fn multipage_cursor_streams_batches_before_reading_tail_pages()
    -> Result<(), Box<dyn std::error::Error>> {
        let (bytes, page3_end, footer_start) = build_multipage_single_rg(6, 1000);
        let max_read = Rc::new(Cell::new(0u64));
        let mut reader = TrackingReader {
            inner: Cursor::new(bytes),
            max_page_read_end: Rc::clone(&max_read),
            footer_start,
        };
        let lbl = Label {
            tags: vec![],
            trust: Trust::Trusted,
        };
        let field = Field {
            name: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: lbl.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        };
        let table_ty = TableTy {
            fields: vec![field.clone()],
            membership: lbl.clone(),
            order: lbl.clone(),
            grain: Grain {
                keys: vec![],
                singleton: false,
            },
            outcome: lbl.clone(),
        };
        let source = Source {
            name: "s".into(),
            ty: SourceTy(
                Adapter::File("multi.parquet".into(), ExtraColumns::Reject),
                table_ty,
                None,
            ),
            columns: vec![IrColumn {
                name: "id".into(),
                raw: "id".into(),
                ty: ScalarTy::required(Base::Int),
                label: lbl,
                risk: Risk::Current,
                person: false,
                predicate: None,
            }],
            keys: vec![],
        };

        let mut first_batch_read_end = None;
        let mut total_rows = 0usize;
        let mut expected_next = 0i64;
        let mut on_ok = |batch: ColumnBatch| -> Result<(), String> {
            if first_batch_read_end.is_none() {
                first_batch_read_end = Some(max_read.get());
            }
            for r in 0..batch.len {
                assert_eq!(batch.cols[0].get_payload(r), Payload::Int(expected_next));
                expected_next += 1;
            }
            total_rows += batch.len;
            Ok(())
        };
        let mut on_bad = |_batch: ColumnBatch| -> Result<(), String> { Ok(()) };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: false,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        stream_parquet_source(&mut reader, &source, None, &mut sinks)?;
        assert_eq!(total_rows, 6000);
        let first_end = first_batch_read_end.ok_or("no batch received")?;
        assert!(
            first_end <= page3_end && first_end < footer_start,
            "first batch read {first_end} bytes, expected <= page3_end {page3_end} < footer {footer_start}"
        );

        for codec in [
            ParquetCompression::Uncompressed,
            ParquetCompression::Gzip,
            ParquetCompression::Zstd,
        ] {
            let mut out = Vec::new();
            let mut w = ParquetWriter::new(&mut out, vec![field.clone()], codec)?;
            let rows: Vec<Vec<Value>> = (0..5000i64)
                .map(|i| vec![Value(ScalarTy::required(Base::Int), Payload::Int(i))])
                .collect();
            for b in ColumnBatch::from_rows(std::slice::from_ref(&field), &rows, 1024) {
                w.write_batch(&b)?;
            }
            w.finish()?;
            let mut cur = Cursor::new(out);
            let batches = read_parquet_batches(&mut cur, std::slice::from_ref(&field), None)?;
            let n: usize = batches.iter().map(|b| b.len).sum();
            assert_eq!(n, 5000);
        }
        Ok(())
    }
}
