#![forbid(unsafe_code)]

use super::ParquetCompression;
use super::rle::{bit_width_for_max, encode_rle_hybrid, pack_plain_booleans};
use super::stats::compute_column_statistics;
use super::thrift::{
    ColumnChunk, ColumnMetaData, CompactWriter, DataPageHeader, DictionaryPageHeader, Encoding,
    FileMetaData, KeyValue, LogicalType, PageHeader, PageType, PhysicalType, Repetition, RowGroup,
    SchemaElement, TimeUnit,
};
use crate::ffi::{gzip_compress_block, zstd_compress_block};
use crate::ir::{Base, Field};
use crate::vm::batch::{Column, ColumnBatch, ColumnBuilder, ColumnData};
use std::collections::HashMap;
use std::io::{self, Write};

const ROW_GROUP_MAX_ROWS: usize = 65_536;
const ROW_GROUP_MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_DICT_ENTRIES: usize = 16_384;
const MAX_DICT_BYTES: usize = 64 * 1024;

pub struct ParquetWriter<W: Write> {
    writer: W,
    fields: Vec<Field>,
    compression: ParquetCompression,
    builders: Vec<ColumnBuilder>,
    cur_rows: usize,
    cur_bytes: usize,
    total_rows: i64,
    bytes_written: i64,
    row_groups: Vec<RowGroup>,
}

impl<W: Write> ParquetWriter<W> {
    pub fn new(
        mut writer: W,
        fields: Vec<Field>,
        compression: ParquetCompression,
    ) -> io::Result<Self> {
        writer.write_all(b"PAR1")?;
        let builders = fields
            .iter()
            .map(|f| ColumnBuilder::new(f.1, ROW_GROUP_MAX_ROWS.min(4096)))
            .collect();
        Ok(Self {
            writer,
            fields,
            compression,
            builders,
            cur_rows: 0,
            cur_bytes: 0,
            total_rows: 0,
            bytes_written: 4,
            row_groups: Vec::new(),
        })
    }

    pub fn write_batch(&mut self, batch: &ColumnBatch) -> io::Result<()> {
        if batch.is_empty() {
            return Ok(());
        }
        let mut row_start = 0usize;
        while row_start < batch.len {
            let space_rows = ROW_GROUP_MAX_ROWS.saturating_sub(self.cur_rows).max(1);
            let take = (batch.len - row_start).min(space_rows);
            for r in row_start..row_start + take {
                for (b, col) in self.builders.iter_mut().zip(&batch.cols) {
                    b.push_cell_from(col, r);
                }
                self.cur_rows += 1;
                self.cur_bytes += estimate_row_bytes(batch, r);
            }
            row_start += take;
            if self.cur_rows >= ROW_GROUP_MAX_ROWS || self.cur_bytes >= ROW_GROUP_MAX_BYTES {
                self.flush_row_group()?;
            }
        }
        Ok(())
    }

    pub fn flush_row_group(&mut self) -> io::Result<()> {
        if self.cur_rows == 0 {
            return Ok(());
        }
        let fresh = self
            .fields
            .iter()
            .map(|f| ColumnBuilder::new(f.1, ROW_GROUP_MAX_ROWS.min(4096)))
            .collect();
        let finished = std::mem::replace(&mut self.builders, fresh);
        let cols: Vec<Column> = finished.into_iter().map(ColumnBuilder::finish).collect();
        let rg_rows = self.cur_rows as i64;
        let rg_start = self.bytes_written;
        self.cur_rows = 0;
        self.cur_bytes = 0;

        let mut chunks = Vec::with_capacity(cols.len());
        let mut rg_uncompressed = 0i64;
        let mut rg_compressed = 0i64;

        for (idx, col) in cols.iter().enumerate() {
            let field = self.fields[idx].clone();
            let chunk = self.write_column_chunk(col, &field, rg_rows)?;
            if let Some(cm) = &chunk.meta_data {
                rg_uncompressed += cm.total_uncompressed_size;
                rg_compressed += cm.total_compressed_size;
            }
            chunks.push(chunk);
        }

        let ordinal = i16::try_from(self.row_groups.len()).ok();
        self.row_groups.push(RowGroup {
            columns: chunks,
            total_byte_size: rg_uncompressed,
            num_rows: rg_rows,
            file_offset: Some(rg_start),
            total_compressed_size: Some(rg_compressed),
            ordinal,
        });
        self.total_rows += rg_rows;
        Ok(())
    }

    fn write_column_chunk(
        &mut self,
        col: &Column,
        field: &Field,
        num_rows: i64,
    ) -> io::Result<ColumnChunk> {
        let physical_type = physical_type_for_base(field.1.0);
        let statistics = compute_column_statistics(col);
        let optional = field.1.1;

        let mut def_prefix = Vec::new();
        if optional {
            let mut def_levels = Vec::with_capacity(col.len());
            for r in 0..col.len() {
                def_levels.push(u32::from(col.is_valid(r)));
            }
            let mut rle_defs = Vec::new();
            encode_rle_hybrid(&def_levels, 1, &mut rle_defs)?;
            def_prefix.extend_from_slice(&(rle_defs.len() as u32).to_le_bytes());
            def_prefix.extend_from_slice(&rle_defs);
        }

        let dict_plan = try_build_dictionary(col);
        let mut encodings = Vec::new();
        if optional {
            encodings.push(Encoding::Rle);
        }

        let mut total_uncompressed_size = 0i64;
        let mut total_compressed_size = 0i64;

        if let Some((dict_bytes, indices, dict_count)) = dict_plan {
            let dict_off = self.bytes_written;
            let dictionary_page_offset = Some(dict_off);
            let comp_dict = compress_page(&dict_bytes, self.compression)?;
            let mut hdr_w = CompactWriter::new();
            hdr_w.write_page_header(&PageHeader {
                page_type: PageType::DictionaryPage,
                uncompressed_page_size: i32::try_from(dict_bytes.len()).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidInput, "dict page overflow")
                })?,
                compressed_page_size: i32::try_from(comp_dict.len()).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidInput, "dict page overflow")
                })?,
                crc: None,
                data_page_header: None,
                dictionary_page_header: Some(DictionaryPageHeader {
                    num_values: dict_count as i32,
                    encoding: Encoding::Plain,
                    is_sorted: Some(false),
                }),
                data_page_header_v2: None,
            });
            let hdr_bytes = hdr_w.into_bytes();
            self.writer.write_all(&hdr_bytes)?;
            self.writer.write_all(&comp_dict)?;
            let hdr_len = hdr_bytes.len() as i64;
            self.bytes_written += hdr_len + comp_dict.len() as i64;
            total_uncompressed_size += hdr_len + dict_bytes.len() as i64;
            total_compressed_size += hdr_len + comp_dict.len() as i64;

            let bw = bit_width_for_max((dict_count.saturating_sub(1)) as u32);
            let mut page_buf = Vec::with_capacity(def_prefix.len() + 1 + indices.len());
            page_buf.extend_from_slice(&def_prefix);
            page_buf.push(bw);
            encode_rle_hybrid(&indices, bw, &mut page_buf)?;

            let data_off = self.bytes_written;
            encodings.push(Encoding::Plain);
            encodings.push(Encoding::RleDictionary);
            let (u_sz, c_sz) = self.write_data_page(
                &page_buf,
                num_rows as i32,
                Encoding::RleDictionary,
                &statistics,
            )?;
            total_uncompressed_size += u_sz;
            total_compressed_size += c_sz;

            Ok(ColumnChunk {
                file_path: None,
                file_offset: dict_off,
                meta_data: Some(ColumnMetaData {
                    physical_type,
                    encodings,
                    path_in_schema: vec![field.0.clone()],
                    codec: self.compression.to_codec(),
                    num_values: num_rows,
                    total_uncompressed_size,
                    total_compressed_size,
                    key_value_metadata: Vec::new(),
                    data_page_offset: data_off,
                    index_page_offset: None,
                    dictionary_page_offset,
                    statistics: Some(statistics),
                }),
            })
        } else {
            let mut page_buf = def_prefix;
            encode_plain_column(col, &mut page_buf);
            let data_off = self.bytes_written;
            encodings.push(Encoding::Plain);
            let (u_sz, c_sz) =
                self.write_data_page(&page_buf, num_rows as i32, Encoding::Plain, &statistics)?;
            total_uncompressed_size += u_sz;
            total_compressed_size += c_sz;

            Ok(ColumnChunk {
                file_path: None,
                file_offset: data_off,
                meta_data: Some(ColumnMetaData {
                    physical_type,
                    encodings,
                    path_in_schema: vec![field.0.clone()],
                    codec: self.compression.to_codec(),
                    num_values: num_rows,
                    total_uncompressed_size,
                    total_compressed_size,
                    key_value_metadata: Vec::new(),
                    data_page_offset: data_off,
                    index_page_offset: None,
                    dictionary_page_offset: None,
                    statistics: Some(statistics),
                }),
            })
        }
    }

    fn write_data_page(
        &mut self,
        uncompressed: &[u8],
        num_values: i32,
        encoding: Encoding,
        statistics: &super::thrift::Statistics,
    ) -> io::Result<(i64, i64)> {
        let compressed = compress_page(uncompressed, self.compression)?;
        let mut hdr_w = CompactWriter::new();
        hdr_w.write_page_header(&PageHeader {
            page_type: PageType::DataPage,
            uncompressed_page_size: i32::try_from(uncompressed.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "data page overflow"))?,
            compressed_page_size: i32::try_from(compressed.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "data page overflow"))?,
            crc: None,
            data_page_header: Some(DataPageHeader {
                num_values,
                encoding,
                definition_level_encoding: Encoding::Rle,
                repetition_level_encoding: Encoding::Rle,
                statistics: Some(statistics.clone()),
            }),
            dictionary_page_header: None,
            data_page_header_v2: None,
        });
        let hdr_bytes = hdr_w.into_bytes();
        self.writer.write_all(&hdr_bytes)?;
        self.writer.write_all(&compressed)?;
        let hdr_len = hdr_bytes.len() as i64;
        self.bytes_written += hdr_len + compressed.len() as i64;
        Ok((
            hdr_len + uncompressed.len() as i64,
            hdr_len + compressed.len() as i64,
        ))
    }

    pub fn finish(mut self) -> io::Result<W> {
        self.flush_row_group()?;
        let mut schema = Vec::with_capacity(self.fields.len() + 1);
        schema.push(SchemaElement {
            name: "dana_schema".to_owned(),
            num_children: Some(self.fields.len() as i32),
            ..SchemaElement::default()
        });
        let mut duration_cols = Vec::new();
        for f in &self.fields {
            if f.1.0 == Base::Duration {
                duration_cols.push(f.0.clone());
            }
            schema.push(schema_element_for_field(f));
        }

        let mut kv = Vec::new();
        if !duration_cols.is_empty() {
            let encoded = encode_json_str_array(&duration_cols);
            kv.push(KeyValue {
                key: "dana.duration_columns".to_owned(),
                value: Some(encoded),
            });
        }

        let meta = FileMetaData {
            version: 2,
            schema,
            num_rows: self.total_rows,
            row_groups: self.row_groups,
            key_value_metadata: kv,
            created_by: Some("dana v2".to_owned()),
            has_type_defined_column_orders: true,
        };
        let mut fw = CompactWriter::new();
        fw.write_file_metadata(&meta);
        let footer = fw.into_bytes();
        let footer_len = u32::try_from(footer.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "footer overflow"))?;
        self.writer.write_all(&footer)?;
        self.writer.write_all(&footer_len.to_le_bytes())?;
        self.writer.write_all(b"PAR1")?;
        self.writer.flush()?;
        Ok(self.writer)
    }
}

fn estimate_row_bytes(batch: &ColumnBatch, row: usize) -> usize {
    let mut bytes = 0usize;
    for col in &batch.cols {
        if !col.is_valid(row) {
            bytes += 1;
            continue;
        }
        bytes += match &col.data {
            ColumnData::Bool(_) => 1,
            ColumnData::Date(_) => 4,
            ColumnData::Int(_)
            | ColumnData::Float(_)
            | ColumnData::Timestamp(_)
            | ColumnData::Duration(_) => 8,
            ColumnData::Decimal(_) => 16,
            ColumnData::Text { offsets, .. } | ColumnData::Bytes { offsets, .. } => {
                4 + (offsets[row + 1] - offsets[row])
            }
        };
    }
    bytes.max(1)
}

fn compress_page(raw: &[u8], codec: ParquetCompression) -> io::Result<Vec<u8>> {
    match codec {
        ParquetCompression::Uncompressed => Ok(raw.to_vec()),
        ParquetCompression::Gzip => gzip_compress_block(raw, 6),
        ParquetCompression::Zstd => zstd_compress_block(raw, 3),
    }
}

fn physical_type_for_base(base: Base) -> PhysicalType {
    match base {
        Base::Bool => PhysicalType::Boolean,
        Base::Date => PhysicalType::Int32,
        Base::Int | Base::Timestamp | Base::Duration => PhysicalType::Int64,
        Base::Float => PhysicalType::Double,
        Base::Decimal => PhysicalType::FixedLenByteArray,
        Base::Text | Base::Bytes => PhysicalType::ByteArray,
    }
}

fn schema_element_for_field(f: &Field) -> SchemaElement {
    let rep = Some(if f.1.1 {
        Repetition::Optional
    } else {
        Repetition::Required
    });
    match f.1.0 {
        Base::Int => SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: rep,
            name: f.0.clone(),
            logical_type: Some(LogicalType::Int {
                bit_width: 64,
                is_signed: true,
            }),
            ..SchemaElement::default()
        },
        Base::Decimal => SchemaElement {
            physical_type: Some(PhysicalType::FixedLenByteArray),
            type_length: Some(16),
            repetition_type: rep,
            name: f.0.clone(),
            converted_type: Some(5),
            scale: Some(18),
            precision: Some(38),
            logical_type: Some(LogicalType::Decimal {
                scale: 18,
                precision: 38,
            }),
            ..SchemaElement::default()
        },
        Base::Float => SchemaElement {
            physical_type: Some(PhysicalType::Double),
            repetition_type: rep,
            name: f.0.clone(),
            ..SchemaElement::default()
        },
        Base::Bool => SchemaElement {
            physical_type: Some(PhysicalType::Boolean),
            repetition_type: rep,
            name: f.0.clone(),
            ..SchemaElement::default()
        },
        Base::Text => SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: rep,
            name: f.0.clone(),
            converted_type: Some(0),
            logical_type: Some(LogicalType::String),
            ..SchemaElement::default()
        },
        Base::Bytes => SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: rep,
            name: f.0.clone(),
            ..SchemaElement::default()
        },
        Base::Date => SchemaElement {
            physical_type: Some(PhysicalType::Int32),
            repetition_type: rep,
            name: f.0.clone(),
            converted_type: Some(6),
            logical_type: Some(LogicalType::Date),
            ..SchemaElement::default()
        },
        Base::Timestamp => SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: rep,
            name: f.0.clone(),
            converted_type: Some(10),
            logical_type: Some(LogicalType::Timestamp {
                is_adjusted_to_utc: true,
                unit: TimeUnit::Micros,
            }),
            ..SchemaElement::default()
        },
        Base::Duration => SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: rep,
            name: f.0.clone(),
            logical_type: Some(LogicalType::Int {
                bit_width: 64,
                is_signed: true,
            }),
            ..SchemaElement::default()
        },
    }
}

fn try_build_dictionary(col: &Column) -> Option<(Vec<u8>, Vec<u32>, usize)> {
    if matches!(col.data, ColumnData::Bool(_)) {
        return None;
    }
    let n = col.len();
    let mut dict_bytes = Vec::new();
    let mut indices = Vec::with_capacity(n);
    let mut count = 0usize;

    match &col.data {
        ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => {
            let mut map = HashMap::<i64, u32>::new();
            for (r, &x) in v.iter().enumerate() {
                if !col.is_valid(r) {
                    continue;
                }
                if let Some(&idx) = map.get(&x) {
                    indices.push(idx);
                } else {
                    if count >= MAX_DICT_ENTRIES || dict_bytes.len() + 8 > MAX_DICT_BYTES {
                        return None;
                    }
                    let idx = count as u32;
                    count += 1;
                    map.insert(x, idx);
                    dict_bytes.extend_from_slice(&x.to_le_bytes());
                    indices.push(idx);
                }
            }
        }
        ColumnData::Float(v) => {
            let mut map = HashMap::<u64, u32>::new();
            for (r, &x) in v.iter().enumerate() {
                if !col.is_valid(r) {
                    continue;
                }
                if let Some(&idx) = map.get(&x) {
                    indices.push(idx);
                } else {
                    if count >= MAX_DICT_ENTRIES || dict_bytes.len() + 8 > MAX_DICT_BYTES {
                        return None;
                    }
                    let idx = count as u32;
                    count += 1;
                    map.insert(x, idx);
                    dict_bytes.extend_from_slice(&x.to_le_bytes());
                    indices.push(idx);
                }
            }
        }
        ColumnData::Decimal(v) => {
            let mut map = HashMap::<i128, u32>::new();
            for (r, &x) in v.iter().enumerate() {
                if !col.is_valid(r) {
                    continue;
                }
                if let Some(&idx) = map.get(&x) {
                    indices.push(idx);
                } else {
                    if count >= MAX_DICT_ENTRIES || dict_bytes.len() + 16 > MAX_DICT_BYTES {
                        return None;
                    }
                    let idx = count as u32;
                    count += 1;
                    map.insert(x, idx);
                    dict_bytes.extend_from_slice(&x.to_be_bytes());
                    indices.push(idx);
                }
            }
        }
        ColumnData::Date(v) => {
            let mut map = HashMap::<i32, u32>::new();
            for (r, &x) in v.iter().enumerate() {
                if !col.is_valid(r) {
                    continue;
                }
                if let Some(&idx) = map.get(&x) {
                    indices.push(idx);
                } else {
                    if count >= MAX_DICT_ENTRIES || dict_bytes.len() + 4 > MAX_DICT_BYTES {
                        return None;
                    }
                    let idx = count as u32;
                    count += 1;
                    map.insert(x, idx);
                    dict_bytes.extend_from_slice(&x.to_le_bytes());
                    indices.push(idx);
                }
            }
        }
        ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
            let mut map = HashMap::<&[u8], u32>::new();
            for r in 0..n {
                if !col.is_valid(r) {
                    continue;
                }
                let slice = &data[offsets[r]..offsets[r + 1]];
                if let Some(&idx) = map.get(slice) {
                    indices.push(idx);
                } else {
                    if count >= MAX_DICT_ENTRIES
                        || dict_bytes.len() + 4 + slice.len() > MAX_DICT_BYTES
                    {
                        return None;
                    }
                    let idx = count as u32;
                    count += 1;
                    map.insert(slice, idx);
                    dict_bytes.extend_from_slice(&(slice.len() as u32).to_le_bytes());
                    dict_bytes.extend_from_slice(slice);
                    indices.push(idx);
                }
            }
        }
        ColumnData::Bool(_) => return None,
    }
    if count == 0 {
        None
    } else {
        Some((dict_bytes, indices, count))
    }
}

fn encode_plain_column(col: &Column, out: &mut Vec<u8>) {
    let n = col.len();
    match &col.data {
        ColumnData::Bool(v) => {
            let mut bools = Vec::with_capacity(n);
            for (r, &b) in v.iter().enumerate() {
                if col.is_valid(r) {
                    bools.push(b != 0);
                }
            }
            pack_plain_booleans(&bools, out);
        }
        ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => {
            for (r, &x) in v.iter().enumerate() {
                if col.is_valid(r) {
                    out.extend_from_slice(&x.to_le_bytes());
                }
            }
        }
        ColumnData::Decimal(v) => {
            for (r, &x) in v.iter().enumerate() {
                if col.is_valid(r) {
                    out.extend_from_slice(&x.to_be_bytes());
                }
            }
        }
        ColumnData::Float(v) => {
            for (r, &x) in v.iter().enumerate() {
                if col.is_valid(r) {
                    out.extend_from_slice(&x.to_le_bytes());
                }
            }
        }
        ColumnData::Date(v) => {
            for (r, &x) in v.iter().enumerate() {
                if col.is_valid(r) {
                    out.extend_from_slice(&x.to_le_bytes());
                }
            }
        }
        ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
            for r in 0..n {
                if col.is_valid(r) {
                    let s = &data[offsets[r]..offsets[r + 1]];
                    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    out.extend_from_slice(s);
                }
            }
        }
    }
}

fn encode_json_str_array(items: &[String]) -> String {
    let mut out = String::from("[");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                c => out.push(c),
            }
        }
        out.push('"');
    }
    out.push(']');
    out
}
