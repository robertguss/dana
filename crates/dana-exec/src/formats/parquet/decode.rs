#![forbid(unsafe_code)]

use dana_core::ir::{Base, Payload};
use parquet::basic::{
    ConvertedType, DecimalType, IntType, LogicalType, Repetition, TimeUnit, TimestampType,
    Type as PhysicalType,
};
use parquet::column::reader::{ColumnReader, ColumnReaderImpl};
use parquet::data_type::{ByteArray, DataType, FixedLenByteArray};
use parquet::schema::types::Type as SchemaType;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ColDecodeSpec {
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
pub(super) struct LeafSpec {
    pub(super) col_idx: usize,
    pub(super) name: String,
    pub(super) nullable_in_file: bool,
    pub(super) decode: ColDecodeSpec,
}

#[derive(Clone, Debug)]
pub(super) enum DecodedCell {
    Val(Payload),
    BadDecode,
}

pub(super) fn validate_column_mapping(
    node: &SchemaType,
    base: Base,
) -> Result<ColDecodeSpec, String> {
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
        Base::Int => validate_int_mapping(pt, lt, ct, name),
        Base::Decimal => validate_decimal_mapping(node, pt, lt, ct, name),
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
        Base::Timestamp => validate_timestamp_mapping(pt, lt, ct, name),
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

fn validate_int_mapping(
    pt: PhysicalType,
    lt: Option<&LogicalType>,
    ct: ConvertedType,
    name: &str,
) -> Result<ColDecodeSpec, String> {
    match (pt, lt, ct) {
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
        | (PhysicalType::INT64, None, ConvertedType::UINT_64) => Ok(ColDecodeSpec::Int64Unsigned),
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
    }
}

fn validate_decimal_mapping(
    node: &SchemaType,
    pt: PhysicalType,
    lt: Option<&LogicalType>,
    ct: ConvertedType,
    name: &str,
) -> Result<ColDecodeSpec, String> {
    let (scale, prec) = match lt {
        Some(LogicalType::Decimal(DecimalType { scale, precision })) => (*scale, *precision),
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
            let len =
                usize::try_from(raw_len).map_err(|_| "invalid decimal type_length".to_owned())?;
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

fn validate_timestamp_mapping(
    pt: PhysicalType,
    lt: Option<&LogicalType>,
    ct: ConvertedType,
    name: &str,
) -> Result<ColDecodeSpec, String> {
    match (pt, lt, ct) {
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
    }
}

fn read_and_map_column<T: DataType>(
    cr: &mut ColumnReaderImpl<T>,
    spec: &LeafSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
    mut conv: impl FnMut(&T::T) -> Result<DecodedCell, String>,
) -> Result<(), String> {
    let mut defs: Vec<i16> = if spec.nullable_in_file {
        Vec::with_capacity(count)
    } else {
        Vec::new()
    };
    let mut vals: Vec<T::T> = Vec::with_capacity(count);
    let def_opt = if spec.nullable_in_file {
        Some(&mut defs)
    } else {
        None
    };
    let (records, _n_vals, _n_levels) = cr
        .read_records(count, def_opt, None, &mut vals)
        .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
    if records != count {
        return Err(format!(
            "Parquet decode error on '{}': expected {count} values, got {records}",
            spec.name
        ));
    }
    let mut vi = 0usize;
    for r in 0..count {
        if spec.nullable_in_file && defs.get(r).copied().unwrap_or(0) == 0 {
            out.push(DecodedCell::Val(Payload::None));
        } else {
            let v = vals.get(vi).ok_or_else(|| {
                format!(
                    "Parquet decode error on '{}': missing non-null value",
                    spec.name
                )
            })?;
            vi += 1;
            out.push(conv(v)?);
        }
    }
    Ok(())
}

pub(super) fn pull_column_cells(
    reader: &mut ColumnReader,
    spec: &LeafSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
) -> Result<(), String> {
    out.clear();
    if count == 0 {
        return Ok(());
    }
    match (reader, spec.decode) {
        (ColumnReader::Int64ColumnReader(cr), decode) => {
            pull_i64_cells(cr, spec, decode, count, out)
        }
        (ColumnReader::Int32ColumnReader(cr), decode) => {
            pull_i32_cells(cr, spec, decode, count, out)
        }
        (ColumnReader::ByteArrayColumnReader(cr), decode) => {
            pull_byte_array_cells(cr, spec, decode, count, out)
        }
        (
            ColumnReader::FixedLenByteArrayColumnReader(cr),
            ColDecodeSpec::DecimalFixed(len, scale),
        ) => read_and_map_column(cr, spec, count, out, |v: &FixedLenByteArray| {
            let raw = v.data();
            if raw.len() != len {
                return Err(format!(
                    "Parquet decode error on '{}': fixed decimal length mismatch",
                    spec.name
                ));
            }
            let d = scale_be_decimal(raw, scale, &spec.name)?;
            Ok(DecodedCell::Val(Payload::Decimal(d)))
        }),
        (ColumnReader::DoubleColumnReader(cr), ColDecodeSpec::Float64) => {
            read_and_map_column(cr, spec, count, out, |v: &f64| {
                decode_finite_float(*v, "f64", &spec.name)
            })
        }
        (ColumnReader::FloatColumnReader(cr), ColDecodeSpec::Float32) => {
            read_and_map_column(cr, spec, count, out, |v: &f32| {
                decode_finite_float(f64::from(*v), "f32", &spec.name)
            })
        }
        (ColumnReader::BoolColumnReader(cr), ColDecodeSpec::Bool) => {
            read_and_map_column(cr, spec, count, out, |v: &bool| {
                Ok(DecodedCell::Val(Payload::Bool(*v)))
            })
        }
        _ => Err(format!(
            "Parquet decode error on '{}': physical column reader mismatch",
            spec.name
        )),
    }
}

fn pull_i64_cells(
    cr: &mut ColumnReaderImpl<parquet::data_type::Int64Type>,
    spec: &LeafSpec,
    decode: ColDecodeSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
) -> Result<(), String> {
    match decode {
        ColDecodeSpec::Int64Signed => read_and_map_column(cr, spec, count, out, |v: &i64| {
            Ok(DecodedCell::Val(Payload::Int(*v)))
        }),
        ColDecodeSpec::Int64Unsigned => read_and_map_column(cr, spec, count, out, |v: &i64| {
            let u = *v as u64;
            Ok(match i64::try_from(u) {
                Ok(n) => DecodedCell::Val(Payload::Int(n)),
                Err(_) => DecodedCell::BadDecode,
            })
        }),
        ColDecodeSpec::DecimalI64(scale) => read_and_map_column(cr, spec, count, out, |v: &i64| {
            let d = scale_i128_decimal(i128::from(*v), scale, &spec.name)?;
            Ok(DecodedCell::Val(Payload::Decimal(d)))
        }),
        ColDecodeSpec::TimestampMicros => read_and_map_column(cr, spec, count, out, |v: &i64| {
            Ok(DecodedCell::Val(Payload::Timestamp(*v)))
        }),
        ColDecodeSpec::TimestampMillis => read_and_map_column(cr, spec, count, out, |v: &i64| {
            let us = v.checked_mul(1_000).ok_or_else(|| {
                format!(
                    "Parquet decode error on '{}': Parquet timestamp overflow",
                    spec.name
                )
            })?;
            Ok(DecodedCell::Val(Payload::Timestamp(us)))
        }),
        ColDecodeSpec::TimestampNanos => read_and_map_column(cr, spec, count, out, |v: &i64| {
            if v.rem_euclid(1_000) != 0 {
                Ok(DecodedCell::BadDecode)
            } else {
                Ok(DecodedCell::Val(Payload::Timestamp(v.div_euclid(1_000))))
            }
        }),
        ColDecodeSpec::Duration => read_and_map_column(cr, spec, count, out, |v: &i64| {
            Ok(DecodedCell::Val(Payload::Duration(*v)))
        }),
        _ => Err(format!(
            "Parquet decode error on '{}': physical column reader mismatch",
            spec.name
        )),
    }
}

fn pull_i32_cells(
    cr: &mut ColumnReaderImpl<parquet::data_type::Int32Type>,
    spec: &LeafSpec,
    decode: ColDecodeSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
) -> Result<(), String> {
    match decode {
        ColDecodeSpec::Int32Signed => read_and_map_column(cr, spec, count, out, |v: &i32| {
            Ok(DecodedCell::Val(Payload::Int(i64::from(*v))))
        }),
        ColDecodeSpec::Int32Unsigned => read_and_map_column(cr, spec, count, out, |v: &i32| {
            Ok(DecodedCell::Val(Payload::Int(i64::from(*v as u32))))
        }),
        ColDecodeSpec::DecimalI32(scale) => read_and_map_column(cr, spec, count, out, |v: &i32| {
            let d = scale_i128_decimal(i128::from(*v), scale, &spec.name)?;
            Ok(DecodedCell::Val(Payload::Decimal(d)))
        }),
        ColDecodeSpec::Date => read_and_map_column(cr, spec, count, out, |v: &i32| {
            Ok(DecodedCell::Val(Payload::Date(*v)))
        }),
        _ => Err(format!(
            "Parquet decode error on '{}': physical column reader mismatch",
            spec.name
        )),
    }
}

fn pull_byte_array_cells(
    cr: &mut ColumnReaderImpl<parquet::data_type::ByteArrayType>,
    spec: &LeafSpec,
    decode: ColDecodeSpec,
    count: usize,
    out: &mut Vec<DecodedCell>,
) -> Result<(), String> {
    match decode {
        ColDecodeSpec::DecimalVar(scale) => {
            read_and_map_column(cr, spec, count, out, |v: &ByteArray| {
                let d = scale_be_decimal(v.data(), scale, &spec.name)?;
                Ok(DecodedCell::Val(Payload::Decimal(d)))
            })
        }
        ColDecodeSpec::Text => read_and_map_column(cr, spec, count, out, |v: &ByteArray| {
            let s = std::str::from_utf8(v.data()).map_err(|e| {
                format!(
                    "Parquet decode error on '{}': invalid UTF-8 in Parquet Text: {e}",
                    spec.name
                )
            })?;
            Ok(DecodedCell::Val(Payload::Text(s.to_owned())))
        }),
        ColDecodeSpec::Bytes => read_and_map_column(cr, spec, count, out, |v: &ByteArray| {
            Ok(DecodedCell::Val(Payload::Bytes(v.data().to_vec())))
        }),
        _ => Err(format!(
            "Parquet decode error on '{}': physical column reader mismatch",
            spec.name
        )),
    }
}

fn decode_finite_float(f: f64, kind: &str, col_name: &str) -> Result<DecodedCell, String> {
    if !f.is_finite() {
        return Err(format!(
            "Parquet decode error on '{col_name}': non-finite {kind} in Parquet Float column"
        ));
    }
    let bits = if f == 0.0 { 0 } else { f.to_bits() };
    Ok(DecodedCell::Val(Payload::Float(bits)))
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
