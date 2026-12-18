#![forbid(unsafe_code)]

use crate::formats::{AdmissionState, RowOutcome, StreamSinks, source_extra_columns};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use crate::vm::budget::VmMemoryBudget;
use crate::vm::stream::IntoPushFlow;
use dana_core::ir::{Base, ExtraColumns, Payload, Source};
use parquet::basic::{
    ConvertedType, DecimalType, IntType, LogicalType, Repetition, TimeUnit, TimestampType,
    Type as PhysicalType,
};
use parquet::column::reader::ColumnReader;
use parquet::file::metadata::ParquetMetaData;
use parquet::file::reader::{ChunkReader, FileReader, SerializedFileReader};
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ColDecodeSpec {
    Int64Signed,
    Int64Unsigned,
    Int32Signed,
    Int32Unsigned,
    DecimalFixed(usize, i32),
    DecimalVar(i32),
    DecimalI64(i32),
    DecimalI32(i32),
    Float64,
    Float32,
    Bool,
    Text,
    Bytes,
    Date,
    TimestampMicros,
    TimestampMillis,
    TimestampNanos,
    Duration,
}

#[derive(Clone, Debug)]
struct LeafSpec {
    col_idx: usize,
    name: String,
    nullable_in_file: bool,
    decode: ColDecodeSpec,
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

fn validate_column_mapping(node: &SchemaType, base: Base) -> Result<ColDecodeSpec, String> {
    if node.is_group() {
        return Err(format!(
            "nested or repeated Parquet column '{}' is unsupported",
            node.name()
        ));
    }
    let info = node.get_basic_info();
    if info.has_repetition() && info.repetition() == Repetition::REPEATED {
        return Err(format!(
            "nested or repeated Parquet column '{}' is unsupported",
            node.name()
        ));
    }
    let pt = node.get_physical_type();
    let lt = info.logical_type_ref();
    let ct = info.converted_type();
    let name = node.name();

    match base {
        Base::Int => match (pt, lt, ct) {
            (
                PhysicalType::INT64,
                None
                | Some(LogicalType::Integer(IntType {
                    bit_width: 64,
                    is_signed: true,
                })),
                ConvertedType::NONE | ConvertedType::INT_64,
            ) => Ok(ColDecodeSpec::Int64Signed),
            (
                PhysicalType::INT64,
                Some(LogicalType::Integer(IntType {
                    bit_width: 64,
                    is_signed: false,
                })),
                _,
            )
            | (PhysicalType::INT64, None, ConvertedType::UINT_64) => {
                Ok(ColDecodeSpec::Int64Unsigned)
            }
            (
                PhysicalType::INT32,
                None
                | Some(LogicalType::Integer(IntType {
                    bit_width: 8 | 16 | 32,
                    is_signed: true,
                })),
                ConvertedType::NONE
                | ConvertedType::INT_8
                | ConvertedType::INT_16
                | ConvertedType::INT_32,
            ) => Ok(ColDecodeSpec::Int32Signed),
            (
                PhysicalType::INT32,
                Some(LogicalType::Integer(IntType {
                    bit_width: 8 | 16 | 32,
                    is_signed: false,
                })),
                _,
            )
            | (
                PhysicalType::INT32,
                None,
                ConvertedType::UINT_8 | ConvertedType::UINT_16 | ConvertedType::UINT_32,
            ) => Ok(ColDecodeSpec::Int32Unsigned),
            _ => Err(format!("Parquet column '{name}' is incompatible with Int")),
        },
        Base::Decimal => {
            let (scale, prec) = match lt {
                Some(LogicalType::Decimal(DecimalType { scale, precision })) => {
                    (*scale, *precision)
                }
                None if ct == ConvertedType::DECIMAL => (node.get_scale(), node.get_precision()),
                _ => {
                    return Err(format!(
                        "Parquet column '{name}' missing DECIMAL logical type"
                    ));
                }
            };
            if !(0..=18).contains(&scale) || prec <= 0 {
                return Err(format!(
                    "Parquet decimal column '{name}' scale {scale} precision {prec} out of Dana range"
                ));
            }
            match pt {
                PhysicalType::FIXED_LEN_BYTE_ARRAY => {
                    let raw_len = match node {
                        SchemaType::PrimitiveType { type_length, .. } => *type_length,
                        SchemaType::GroupType { .. } => 0,
                    };
                    let len = usize::try_from(raw_len)
                        .map_err(|_| "invalid decimal type_length".to_owned())?;
                    if !(1..=16).contains(&len) {
                        return Err(format!(
                            "Parquet decimal fixed length {len} exceeds 16 bytes"
                        ));
                    }
                    Ok(ColDecodeSpec::DecimalFixed(len, scale))
                }
                PhysicalType::BYTE_ARRAY => Ok(ColDecodeSpec::DecimalVar(scale)),
                PhysicalType::INT64 => Ok(ColDecodeSpec::DecimalI64(scale)),
                PhysicalType::INT32 => Ok(ColDecodeSpec::DecimalI32(scale)),
                _ => Err(format!(
                    "unsupported physical type for Parquet Decimal '{name}'"
                )),
            }
        }
        Base::Float => match (pt, lt, ct) {
            (PhysicalType::DOUBLE, None, ConvertedType::NONE) => Ok(ColDecodeSpec::Float64),
            (PhysicalType::FLOAT, None, ConvertedType::NONE) => Ok(ColDecodeSpec::Float32),
            _ => Err(format!(
                "Parquet column '{name}' is incompatible with Float"
            )),
        },
        Base::Bool => match (pt, lt, ct) {
            (PhysicalType::BOOLEAN, None, ConvertedType::NONE) => Ok(ColDecodeSpec::Bool),
            _ => Err(format!("Parquet column '{name}' is incompatible with Bool")),
        },
        Base::Text => match (pt, lt, ct) {
            (PhysicalType::BYTE_ARRAY, Some(LogicalType::String), _)
            | (PhysicalType::BYTE_ARRAY, None, ConvertedType::UTF8) => Ok(ColDecodeSpec::Text),
            _ => Err(format!(
                "Parquet column '{name}' missing STRING/UTF8 annotation for Text"
            )),
        },
        Base::Bytes => match (pt, lt, ct) {
            (PhysicalType::BYTE_ARRAY, None, ConvertedType::NONE) => Ok(ColDecodeSpec::Bytes),
            _ => Err(format!(
                "Parquet column '{name}' is incompatible with Bytes"
            )),
        },
        Base::Date => match (pt, lt, ct) {
            (PhysicalType::INT32, Some(LogicalType::Date), _)
            | (PhysicalType::INT32, None, ConvertedType::DATE) => Ok(ColDecodeSpec::Date),
            _ => Err(format!("Parquet column '{name}' missing DATE annotation")),
        },
        Base::Timestamp => match (pt, lt, ct) {
            (
                PhysicalType::INT64,
                Some(LogicalType::Timestamp(TimestampType {
                    unit: TimeUnit::MICROS,
                    ..
                })),
                _,
            )
            | (PhysicalType::INT64, None, ConvertedType::TIMESTAMP_MICROS) => {
                Ok(ColDecodeSpec::TimestampMicros)
            }
            (
                PhysicalType::INT64,
                Some(LogicalType::Timestamp(TimestampType {
                    unit: TimeUnit::MILLIS,
                    ..
                })),
                _,
            )
            | (PhysicalType::INT64, None, ConvertedType::TIMESTAMP_MILLIS) => {
                Ok(ColDecodeSpec::TimestampMillis)
            }
            (
                PhysicalType::INT64,
                Some(LogicalType::Timestamp(TimestampType {
                    unit: TimeUnit::NANOS,
                    ..
                })),
                _,
            ) => Ok(ColDecodeSpec::TimestampNanos),
            _ => Err(format!(
                "Parquet column '{name}' missing TIMESTAMP annotation"
            )),
        },
        Base::Duration => match (pt, lt, ct) {
            (
                PhysicalType::INT64,
                None
                | Some(LogicalType::Integer(IntType {
                    bit_width: 64,
                    is_signed: true,
                })),
                ConvertedType::NONE | ConvertedType::INT_64,
            ) => Ok(ColDecodeSpec::Duration),
            _ => Err(format!(
                "Parquet column '{name}' is incompatible with Duration"
            )),
        },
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

#[derive(Clone, Debug)]
enum DecodedCell {
    Val(Payload),
    BadDecode,
}

fn pull_column_cells(
    reader: &mut ColumnReader,
    spec: &LeafSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
) -> Result<(), String> {
    out.clear();
    if count == 0 {
        return Ok(());
    }
    let mut defs: Vec<i16> = if spec.nullable_in_file {
        Vec::with_capacity(count)
    } else {
        Vec::new()
    };

    macro_rules! read_typed {
        ($cr:expr, $vals:expr) => {{
            let def_opt = if spec.nullable_in_file {
                Some(&mut defs)
            } else {
                None
            };
            let (records, _n_vals, _n_levels) = $cr
                .read_records(count, def_opt, None, &mut $vals)
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            if records != count {
                return Err(format!(
                    "Parquet decode error on '{}': expected {count} values, got {records}",
                    spec.name
                ));
            }
        }};
    }

    macro_rules! map_cells {
        ($vals:expr, $conv:expr) => {{
            let mut vi = 0usize;
            for r in 0..count {
                if spec.nullable_in_file && defs.get(r).copied().unwrap_or(0) == 0 {
                    out.push(DecodedCell::Val(Payload::None));
                } else {
                    let v = $vals.get(vi).ok_or_else(|| {
                        format!(
                            "Parquet decode error on '{}': missing non-null value",
                            spec.name
                        )
                    })?;
                    vi += 1;
                    out.push($conv(v)?);
                }
            }
        }};
    }

    match (reader, spec.decode) {
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::Int64Signed) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| Ok::<_, String>(DecodedCell::Val(
                Payload::Int(*v)
            )));
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::Int64Unsigned) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| {
                let u = *v as u64;
                Ok::<_, String>(match i64::try_from(u) {
                    Ok(n) => DecodedCell::Val(Payload::Int(n)),
                    Err(_) => DecodedCell::BadDecode,
                })
            });
        }
        (ColumnReader::Int32ColumnReader(cr), ColDecodeSpec::Int32Signed) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i32| Ok::<_, String>(DecodedCell::Val(
                Payload::Int(i64::from(*v))
            )));
        }
        (ColumnReader::Int32ColumnReader(cr), ColDecodeSpec::Int32Unsigned) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i32| Ok::<_, String>(DecodedCell::Val(
                Payload::Int(i64::from(*v as u32))
            )));
        }
        (
            ColumnReader::FixedLenByteArrayColumnReader(cr),
            ColDecodeSpec::DecimalFixed(len, scale),
        ) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &parquet::data_type::FixedLenByteArray| {
                let raw = v.data();
                if raw.len() != len {
                    return Err(format!(
                        "Parquet decode error on '{}': fixed decimal length mismatch",
                        spec.name
                    ));
                }
                let d = scale_be_decimal(raw, scale, &spec.name)?;
                Ok::<_, String>(DecodedCell::Val(Payload::Decimal(d)))
            });
        }
        (ColumnReader::ByteArrayColumnReader(cr), ColDecodeSpec::DecimalVar(scale)) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &parquet::data_type::ByteArray| {
                let d = scale_be_decimal(v.data(), scale, &spec.name)?;
                Ok::<_, String>(DecodedCell::Val(Payload::Decimal(d)))
            });
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::DecimalI64(scale)) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| {
                let d = scale_i128_decimal(i128::from(*v), scale, &spec.name)?;
                Ok::<_, String>(DecodedCell::Val(Payload::Decimal(d)))
            });
        }
        (ColumnReader::Int32ColumnReader(cr), ColDecodeSpec::DecimalI32(scale)) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i32| {
                let d = scale_i128_decimal(i128::from(*v), scale, &spec.name)?;
                Ok::<_, String>(DecodedCell::Val(Payload::Decimal(d)))
            });
        }
        (ColumnReader::DoubleColumnReader(cr), ColDecodeSpec::Float64) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &f64| {
                if !v.is_finite() {
                    return Err(format!(
                        "Parquet decode error on '{}': non-finite f64 in Parquet Float column",
                        spec.name
                    ));
                }
                let bits = if *v == 0.0 { 0 } else { v.to_bits() };
                Ok::<_, String>(DecodedCell::Val(Payload::Float(bits)))
            });
        }
        (ColumnReader::FloatColumnReader(cr), ColDecodeSpec::Float32) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &f32| {
                let f = f64::from(*v);
                if !f.is_finite() {
                    return Err(format!(
                        "Parquet decode error on '{}': non-finite f32 in Parquet Float column",
                        spec.name
                    ));
                }
                let bits = if f == 0.0 { 0 } else { f.to_bits() };
                Ok::<_, String>(DecodedCell::Val(Payload::Float(bits)))
            });
        }
        (ColumnReader::BoolColumnReader(cr), ColDecodeSpec::Bool) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &bool| Ok::<_, String>(DecodedCell::Val(
                Payload::Bool(*v)
            )));
        }
        (ColumnReader::ByteArrayColumnReader(cr), ColDecodeSpec::Text) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &parquet::data_type::ByteArray| {
                let s = std::str::from_utf8(v.data()).map_err(|e| {
                    format!(
                        "Parquet decode error on '{}': invalid UTF-8 in Parquet Text: {e}",
                        spec.name
                    )
                })?;
                Ok::<_, String>(DecodedCell::Val(Payload::Text(s.to_owned())))
            });
        }
        (ColumnReader::ByteArrayColumnReader(cr), ColDecodeSpec::Bytes) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &parquet::data_type::ByteArray| {
                Ok::<_, String>(DecodedCell::Val(Payload::Bytes(v.data().to_vec())))
            });
        }
        (ColumnReader::Int32ColumnReader(cr), ColDecodeSpec::Date) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i32| Ok::<_, String>(DecodedCell::Val(
                Payload::Date(*v)
            )));
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::TimestampMicros) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| Ok::<_, String>(DecodedCell::Val(
                Payload::Timestamp(*v)
            )));
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::TimestampMillis) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| {
                let us = v.checked_mul(1_000).ok_or_else(|| {
                    format!(
                        "Parquet decode error on '{}': Parquet timestamp overflow",
                        spec.name
                    )
                })?;
                Ok::<_, String>(DecodedCell::Val(Payload::Timestamp(us)))
            });
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::TimestampNanos) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| {
                if v.rem_euclid(1_000) != 0 {
                    Ok::<_, String>(DecodedCell::BadDecode)
                } else {
                    Ok(DecodedCell::Val(Payload::Timestamp(v.div_euclid(1_000))))
                }
            });
        }
        (ColumnReader::Int64ColumnReader(cr), ColDecodeSpec::Duration) => {
            let mut vals = Vec::with_capacity(count);
            read_typed!(cr, vals);
            map_cells!(vals, |v: &i64| Ok::<_, String>(DecodedCell::Val(
                Payload::Duration(*v)
            )));
        }
        _ => {
            return Err(format!(
                "Parquet decode error on '{}': physical column reader mismatch",
                spec.name
            ));
        }
    }
    Ok(())
}

fn scale_be_decimal(raw: &[u8], scale: i32, col_name: &str) -> Result<i128, String> {
    if raw.is_empty() || raw.len() > 16 {
        return Err(format!(
            "Parquet decode error on '{col_name}': Parquet decimal byte length out of range 1..=16"
        ));
    }
    let sign_ext = if (raw[0] & 0x80) != 0 { 0xFF } else { 0x00 };
    let mut arr = [sign_ext; 16];
    arr[16 - raw.len()..].copy_from_slice(raw);
    scale_i128_decimal(i128::from_be_bytes(arr), scale, col_name)
}

fn scale_i128_decimal(val: i128, scale: i32, col_name: &str) -> Result<i128, String> {
    let factor = 10i128.pow((18 - scale) as u32);
    val.checked_mul(factor)
        .filter(|&n| n != i128::MIN)
        .ok_or_else(|| {
            format!("Parquet decode error on '{col_name}': Parquet decimal out of Dana domain")
        })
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
            for spec in &plan.specs {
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
                let mut bad_col: Option<&str> = None;
                for (ci, col) in col_batches.iter().enumerate() {
                    match &col[r] {
                        DecodedCell::Val(p) => row_buf[ci] = p.clone(),
                        DecodedCell::BadDecode => {
                            if bad_col.is_none() {
                                bad_col = Some(source.columns[ci].name.as_str());
                            }
                        }
                    }
                }
                if let Some(col_name) = bad_col {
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
