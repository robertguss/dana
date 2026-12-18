#![forbid(unsafe_code)]

use super::ParquetCompression;
use crate::vm::batch::{Column, ColumnBatch, ColumnBuilder, ColumnData};
use crate::vm::budget::{MemoryReservation, VmMemoryBudget};
use dana_core::ir::{Base, Field};
use parquet::basic::{ConvertedType, LogicalType, Repetition, TimeUnit, Type as PhysicalType};
use parquet::data_type::{
    BoolType, ByteArray, ByteArrayType, DoubleType, FixedLenByteArray, FixedLenByteArrayType,
    Int32Type, Int64Type,
};
use parquet::file::properties::{EnabledStatistics, WriterProperties, WriterVersion};
use parquet::file::writer::SerializedFileWriter;
use parquet::schema::types::{Type as SchemaType, TypePtr};
use std::io::{self, Write};
use std::sync::Arc;

const ROW_GROUP_MAX_ROWS: usize = 65_536;
const ROW_GROUP_MAX_BYTES: usize = 16 * 1024 * 1024;

pub struct ParquetWriter<W: Write + Send> {
    writer: SerializedFileWriter<W>,
    fields: Vec<Field>,
    builders: Vec<ColumnBuilder>,
    cur_rows: usize,
    cur_bytes: usize,
    rg_max_bytes: usize,
    init_cap: usize,
    mem: MemoryReservation,
}

impl<W: Write + Send> ParquetWriter<W> {
    pub fn new(writer: W, fields: Vec<Field>, compression: ParquetCompression) -> io::Result<Self> {
        Self::new_budgeted(writer, fields, compression, &VmMemoryBudget::default())
    }

    pub fn new_budgeted(
        writer: W,
        fields: Vec<Field>,
        compression: ParquetCompression,
        budget: &VmMemoryBudget,
    ) -> io::Result<Self> {
        let schema = build_schema(&fields)?;
        let props = Arc::new(
            WriterProperties::builder()
                .set_writer_version(WriterVersion::PARQUET_1_0)
                .set_compression(compression.to_parquet_compression())
                .set_dictionary_enabled(true)
                .set_statistics_enabled(EnabledStatistics::Chunk)
                .set_created_by("dana v2".to_owned())
                .build(),
        );
        let pq_writer = SerializedFileWriter::new(writer, schema, props)
            .map_err(|e| io::Error::other(format!("Parquet writer init failed: {e}")))?;
        let rg_max_bytes = ROW_GROUP_MAX_BYTES.min(budget.limit_bytes() / 4).max(1);
        let init_cap = ROW_GROUP_MAX_ROWS
            .min(256)
            .min((rg_max_bytes / (fields.len().max(1) * 32)).max(16));
        Ok(Self {
            writer: pq_writer,
            fields,
            builders: Vec::new(),
            cur_rows: 0,
            cur_bytes: 0,
            rg_max_bytes,
            init_cap,
            mem: budget.reservation(),
        })
    }

    pub fn write_batch(&mut self, batch: &ColumnBatch) -> io::Result<()> {
        if batch.is_empty() {
            return Ok(());
        }
        for r in 0..batch.len {
            let row_bytes = estimate_row_bytes(batch, r).max(1);
            if self.cur_rows > 0
                && (self.cur_rows >= ROW_GROUP_MAX_ROWS
                    || self.cur_bytes.saturating_add(row_bytes) > self.rg_max_bytes)
            {
                self.flush_row_group()?;
            }
            if let Err(err) = self.mem.reserve(row_bytes) {
                if self.cur_rows > 0 {
                    self.flush_row_group()?;
                    self.mem
                        .reserve(row_bytes)
                        .map_err(|e| io::Error::other(e.into_message()))?;
                } else {
                    return Err(io::Error::other(err.into_message()));
                }
            }
            if self.builders.is_empty() {
                self.builders = self
                    .fields
                    .iter()
                    .map(|f| ColumnBuilder::new(f.ty, self.init_cap))
                    .collect();
            }
            for (b, col) in self.builders.iter_mut().zip(&batch.cols) {
                b.push_cell_from(col, r);
            }
            self.cur_rows += 1;
            self.cur_bytes = self.cur_bytes.saturating_add(row_bytes);
            if self.cur_rows >= ROW_GROUP_MAX_ROWS || self.cur_bytes >= self.rg_max_bytes {
                self.flush_row_group()?;
            }
        }
        Ok(())
    }

    pub fn flush_row_group(&mut self) -> io::Result<()> {
        if self.cur_rows == 0 {
            self.builders.clear();
            self.mem.clear();
            return Ok(());
        }
        let encode_overhead = self.cur_bytes;
        self.mem
            .reserve(encode_overhead)
            .map_err(|e| io::Error::other(e.into_message()))?;
        let finished = std::mem::take(&mut self.builders);
        let cols: Vec<Column> = finished.into_iter().map(ColumnBuilder::finish).collect();
        self.cur_rows = 0;
        self.cur_bytes = 0;

        let mut rg_writer = self
            .writer
            .next_row_group()
            .map_err(|e| io::Error::other(format!("Parquet row group open failed: {e}")))?;
        for (col, field) in cols.iter().zip(&self.fields) {
            let Some(mut col_writer) = rg_writer
                .next_column()
                .map_err(|e| io::Error::other(format!("Parquet column open failed: {e}")))?
            else {
                return Err(io::Error::other("Parquet schema/column count mismatch"));
            };
            let def_levels: Option<Vec<i16>> = if field.ty.nullable {
                Some((0..col.len()).map(|r| i16::from(col.is_valid(r))).collect())
            } else {
                None
            };
            let defs = def_levels.as_deref();
            match &col.data {
                ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => {
                    let vals: Vec<i64> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| v[r])
                        .collect();
                    col_writer
                        .typed::<Int64Type>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Decimal(v) => {
                    let vals: Vec<FixedLenByteArray> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| FixedLenByteArray::from(v[r].to_be_bytes().to_vec()))
                        .collect();
                    col_writer
                        .typed::<FixedLenByteArrayType>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Float(v) => {
                    let vals: Vec<f64> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| {
                            let f = f64::from_bits(v[r]);
                            if f == 0.0 { 0.0 } else { f }
                        })
                        .collect();
                    col_writer
                        .typed::<DoubleType>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Bool(v) => {
                    let vals: Vec<bool> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| v[r] != 0)
                        .collect();
                    col_writer
                        .typed::<BoolType>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Text { .. } => {
                    let vals: Vec<ByteArray> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| ByteArray::from(col.data.text_at(r).unwrap_or("")))
                        .collect();
                    col_writer
                        .typed::<ByteArrayType>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Bytes { .. } => {
                    let vals: Vec<ByteArray> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| ByteArray::from(col.data.bytes_at(r).unwrap_or(&[]).to_vec()))
                        .collect();
                    col_writer
                        .typed::<ByteArrayType>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
                ColumnData::Date(v) => {
                    let vals: Vec<i32> = (0..col.len())
                        .filter(|&r| col.is_valid(r))
                        .map(|r| v[r])
                        .collect();
                    col_writer
                        .typed::<Int32Type>()
                        .write_batch(&vals, defs, None)
                        .map_err(|e| io::Error::other(format!("Parquet write failed: {e}")))?;
                }
            }
            col_writer
                .close()
                .map_err(|e| io::Error::other(format!("Parquet column close failed: {e}")))?;
        }
        rg_writer
            .close()
            .map_err(|e| io::Error::other(format!("Parquet row group close failed: {e}")))?;
        drop(cols);
        self.mem.clear();
        Ok(())
    }

    pub fn finish(mut self) -> io::Result<W> {
        self.flush_row_group()?;
        let mut inner = self
            .writer
            .into_inner()
            .map_err(|e| io::Error::other(format!("Parquet footer write failed: {e}")))?;
        inner.flush()?;
        Ok(inner)
    }
}

fn build_schema(fields: &[Field]) -> io::Result<TypePtr> {
    let mut children = Vec::with_capacity(fields.len());
    for f in fields {
        let rep = if f.ty.nullable {
            Repetition::OPTIONAL
        } else {
            Repetition::REQUIRED
        };
        let b = match f.ty.base {
            Base::Int | Base::Duration => {
                SchemaType::primitive_type_builder(&f.name, PhysicalType::INT64)
                    .with_repetition(rep)
                    .with_logical_type(Some(LogicalType::integer(64, true)))
                    .with_converted_type(ConvertedType::INT_64)
            }
            Base::Decimal => {
                SchemaType::primitive_type_builder(&f.name, PhysicalType::FIXED_LEN_BYTE_ARRAY)
                    .with_repetition(rep)
                    .with_length(16)
                    .with_logical_type(Some(LogicalType::decimal(18, 38)))
                    .with_converted_type(ConvertedType::DECIMAL)
                    .with_precision(38)
                    .with_scale(18)
            }
            Base::Float => SchemaType::primitive_type_builder(&f.name, PhysicalType::DOUBLE)
                .with_repetition(rep),
            Base::Bool => SchemaType::primitive_type_builder(&f.name, PhysicalType::BOOLEAN)
                .with_repetition(rep),
            Base::Text => SchemaType::primitive_type_builder(&f.name, PhysicalType::BYTE_ARRAY)
                .with_repetition(rep)
                .with_logical_type(Some(LogicalType::String))
                .with_converted_type(ConvertedType::UTF8),
            Base::Bytes => SchemaType::primitive_type_builder(&f.name, PhysicalType::BYTE_ARRAY)
                .with_repetition(rep),
            Base::Date => SchemaType::primitive_type_builder(&f.name, PhysicalType::INT32)
                .with_repetition(rep)
                .with_logical_type(Some(LogicalType::Date))
                .with_converted_type(ConvertedType::DATE),
            Base::Timestamp => SchemaType::primitive_type_builder(&f.name, PhysicalType::INT64)
                .with_repetition(rep)
                .with_logical_type(Some(LogicalType::timestamp(true, TimeUnit::MICROS)))
                .with_converted_type(ConvertedType::TIMESTAMP_MICROS),
        };
        let node = b
            .build()
            .map_err(|e| io::Error::other(format!("Parquet schema field build failed: {e}")))?;
        children.push(Arc::new(node));
    }
    let root = SchemaType::group_type_builder("dana_schema")
        .with_fields(children)
        .build()
        .map_err(|e| io::Error::other(format!("Parquet root schema build failed: {e}")))?;
    Ok(Arc::new(root))
}

fn estimate_row_bytes(batch: &ColumnBatch, row: usize) -> usize {
    let mut bytes = 0usize;
    for col in &batch.cols {
        if col.ty.nullable || col.validity.is_some() {
            bytes = bytes.saturating_add(1);
        }
        let valid = col.is_valid(row);
        let slot = match &col.data {
            ColumnData::Int(_)
            | ColumnData::Float(_)
            | ColumnData::Timestamp(_)
            | ColumnData::Duration(_) => 8,
            ColumnData::Decimal(_) => 16,
            ColumnData::Date(_) => 4,
            ColumnData::Bool(_) => 1,
            ColumnData::Text { .. } => {
                std::mem::size_of::<usize>()
                    + if valid {
                        col.data.text_at(row).map_or(0, str::len)
                    } else {
                        0
                    }
            }
            ColumnData::Bytes { .. } => {
                std::mem::size_of::<usize>()
                    + if valid {
                        col.data.bytes_at(row).map_or(0, <[u8]>::len)
                    } else {
                        0
                    }
            }
        };
        bytes = bytes.saturating_add(slot);
    }
    bytes
}
