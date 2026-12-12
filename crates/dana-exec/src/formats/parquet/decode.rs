#![forbid(unsafe_code)]

use super::rle::unpack_plain_booleans;
use super::thrift::{LogicalType, PhysicalType, Repetition, SchemaElement, TimeUnit};
use dana_core::ir::{Base, Payload};
use std::io;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColDecodeSpec {
    Int64,
    Int32,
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
pub struct LeafSpec {
    pub col_idx: usize,
    pub name: String,
    pub base: Base,
    pub nullable_in_file: bool,
    pub decode: ColDecodeSpec,
}

#[derive(Clone, Debug)]
pub enum DictValues {
    Int(Vec<i64>),
    Decimal(Vec<i128>),
    Float(Vec<u64>),
    Text(Vec<String>),
    Bytes(Vec<Vec<u8>>),
    Date(Vec<i32>),
    Timestamp(Vec<i64>),
    Duration(Vec<i64>),
}

impl DictValues {
    #[must_use]
    pub fn len(&self) -> usize {
        match self {
            Self::Int(v) | Self::Timestamp(v) | Self::Duration(v) => v.len(),
            Self::Decimal(v) => v.len(),
            Self::Float(v) => v.len(),
            Self::Text(v) => v.len(),
            Self::Bytes(v) => v.len(),
            Self::Date(v) => v.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn payload_byte_cost(&self, idx: usize) -> io::Result<usize> {
        let base = std::mem::size_of::<Payload>();
        match self {
            Self::Text(v) => v
                .get(idx)
                .map(|s| base.saturating_add(s.len()))
                .ok_or_else(|| dict_oob(idx)),
            Self::Bytes(v) => v
                .get(idx)
                .map(|b| base.saturating_add(b.len()))
                .ok_or_else(|| dict_oob(idx)),
            Self::Int(v) | Self::Timestamp(v) | Self::Duration(v) => {
                v.get(idx).map(|_| base).ok_or_else(|| dict_oob(idx))
            }
            Self::Decimal(v) => v.get(idx).map(|_| base).ok_or_else(|| dict_oob(idx)),
            Self::Float(v) => v.get(idx).map(|_| base).ok_or_else(|| dict_oob(idx)),
            Self::Date(v) => v.get(idx).map(|_| base).ok_or_else(|| dict_oob(idx)),
        }
    }

    pub fn get_payload(&self, idx: usize) -> io::Result<Payload> {
        match self {
            Self::Int(v) => v
                .get(idx)
                .copied()
                .map(Payload::Int)
                .ok_or_else(|| dict_oob(idx)),
            Self::Decimal(v) => v
                .get(idx)
                .copied()
                .map(Payload::Decimal)
                .ok_or_else(|| dict_oob(idx)),
            Self::Float(v) => v
                .get(idx)
                .copied()
                .map(Payload::Float)
                .ok_or_else(|| dict_oob(idx)),
            Self::Text(v) => v
                .get(idx)
                .cloned()
                .map(Payload::Text)
                .ok_or_else(|| dict_oob(idx)),
            Self::Bytes(v) => v
                .get(idx)
                .cloned()
                .map(Payload::Bytes)
                .ok_or_else(|| dict_oob(idx)),
            Self::Date(v) => v
                .get(idx)
                .copied()
                .map(Payload::Date)
                .ok_or_else(|| dict_oob(idx)),
            Self::Timestamp(v) => v
                .get(idx)
                .copied()
                .map(Payload::Timestamp)
                .ok_or_else(|| dict_oob(idx)),
            Self::Duration(v) => v
                .get(idx)
                .copied()
                .map(Payload::Duration)
                .ok_or_else(|| dict_oob(idx)),
        }
    }
}

fn dict_oob(idx: usize) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("Parquet dictionary index {idx} out of bounds"),
    )
}

pub fn validate_column_mapping(
    el: &SchemaElement,
    base: Base,
    is_duration_col: bool,
) -> Result<ColDecodeSpec, String> {
    if el.num_children.is_some() || el.repetition_type == Some(Repetition::Repeated) {
        return Err(format!(
            "nested or repeated Parquet column '{}' is unsupported",
            el.name
        ));
    }
    let pt = el
        .physical_type
        .ok_or_else(|| format!("Parquet column '{}' missing physical type", el.name))?;
    let lt = &el.logical_type;
    let ct = el.converted_type;

    match base {
        Base::Int => match (pt, lt, ct) {
            (
                PhysicalType::Int64,
                None
                | Some(LogicalType::Int {
                    bit_width: 64,
                    is_signed: true,
                }),
                None | Some(18),
            ) => Ok(ColDecodeSpec::Int64),
            (
                PhysicalType::Int32,
                None
                | Some(LogicalType::Int {
                    bit_width: 32,
                    is_signed: true,
                }),
                None | Some(17),
            ) => Ok(ColDecodeSpec::Int32),
            _ => Err(format!(
                "Parquet column '{}' is incompatible with Int",
                el.name
            )),
        },
        Base::Decimal => {
            let (scale, prec) = match lt {
                Some(LogicalType::Decimal { scale, precision }) => (*scale, *precision),
                None if ct == Some(5) => (el.scale.unwrap_or(0), el.precision.unwrap_or(18)),
                _ => {
                    return Err(format!(
                        "Parquet column '{}' missing DECIMAL logical type",
                        el.name
                    ));
                }
            };
            if !(0..=18).contains(&scale) || prec <= 0 {
                return Err(format!(
                    "Parquet decimal column '{}' scale {scale} precision {prec} out of Dana range",
                    el.name
                ));
            }
            match pt {
                PhysicalType::FixedLenByteArray => {
                    let len = usize::try_from(el.type_length.unwrap_or(0))
                        .map_err(|_| "invalid decimal type_length".to_owned())?;
                    if !(1..=16).contains(&len) {
                        return Err(format!(
                            "Parquet decimal fixed length {len} exceeds 16 bytes"
                        ));
                    }
                    Ok(ColDecodeSpec::DecimalFixed(len, scale))
                }
                PhysicalType::ByteArray => Ok(ColDecodeSpec::DecimalVar(scale)),
                PhysicalType::Int64 => Ok(ColDecodeSpec::DecimalI64(scale)),
                PhysicalType::Int32 => Ok(ColDecodeSpec::DecimalI32(scale)),
                _ => Err(format!(
                    "unsupported physical type for Parquet Decimal '{}'",
                    el.name
                )),
            }
        }
        Base::Float => match (pt, lt, ct) {
            (PhysicalType::Double, None, None) => Ok(ColDecodeSpec::Float64),
            (PhysicalType::Float, None, None) => Ok(ColDecodeSpec::Float32),
            _ => Err(format!(
                "Parquet column '{}' is incompatible with Float",
                el.name
            )),
        },
        Base::Bool => match (pt, lt, ct) {
            (PhysicalType::Boolean, None, None) => Ok(ColDecodeSpec::Bool),
            _ => Err(format!(
                "Parquet column '{}' is incompatible with Bool",
                el.name
            )),
        },
        Base::Text => match (pt, lt, ct) {
            (PhysicalType::ByteArray, Some(LogicalType::String), _)
            | (PhysicalType::ByteArray, None, Some(0)) => Ok(ColDecodeSpec::Text),
            _ => Err(format!(
                "Parquet column '{}' missing STRING/UTF8 annotation for Text",
                el.name
            )),
        },
        Base::Bytes => match (pt, lt, ct) {
            (PhysicalType::ByteArray, None, None) => Ok(ColDecodeSpec::Bytes),
            _ => Err(format!(
                "Parquet column '{}' is incompatible with Bytes",
                el.name
            )),
        },
        Base::Date => match (pt, lt, ct) {
            (PhysicalType::Int32, Some(LogicalType::Date), _)
            | (PhysicalType::Int32, None, Some(6)) => Ok(ColDecodeSpec::Date),
            _ => Err(format!(
                "Parquet column '{}' missing DATE annotation",
                el.name
            )),
        },
        Base::Timestamp => match (pt, lt, ct) {
            (
                PhysicalType::Int64,
                Some(LogicalType::Timestamp {
                    is_adjusted_to_utc: true,
                    unit: TimeUnit::Micros,
                }),
                _,
            )
            | (PhysicalType::Int64, None, Some(10)) => Ok(ColDecodeSpec::TimestampMicros),
            (
                PhysicalType::Int64,
                Some(LogicalType::Timestamp {
                    is_adjusted_to_utc: true,
                    unit: TimeUnit::Millis,
                }),
                _,
            )
            | (PhysicalType::Int64, None, Some(9)) => Ok(ColDecodeSpec::TimestampMillis),
            (
                PhysicalType::Int64,
                Some(LogicalType::Timestamp {
                    is_adjusted_to_utc: true,
                    unit: TimeUnit::Nanos,
                }),
                _,
            ) => Ok(ColDecodeSpec::TimestampNanos),
            _ => Err(format!(
                "Parquet column '{}' missing UTC TIMESTAMP annotation",
                el.name
            )),
        },
        Base::Duration => match (pt, lt, ct) {
            (
                PhysicalType::Int64,
                None
                | Some(LogicalType::Int {
                    bit_width: 64,
                    is_signed: true,
                }),
                None | Some(18),
            ) => {
                let _ = is_duration_col;
                Ok(ColDecodeSpec::Duration)
            }
            _ => Err(format!(
                "Parquet column '{}' is incompatible with Duration",
                el.name
            )),
        },
    }
}

pub fn decode_plain_dictionary(
    spec: ColDecodeSpec,
    bytes: &[u8],
    count: usize,
) -> io::Result<DictValues> {
    let payloads = decode_plain_values(spec, bytes, count)?;
    Ok(match spec {
        ColDecodeSpec::Int64 | ColDecodeSpec::Int32 => DictValues::Int(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Int(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::DecimalFixed(..)
        | ColDecodeSpec::DecimalVar(_)
        | ColDecodeSpec::DecimalI64(_)
        | ColDecodeSpec::DecimalI32(_) => DictValues::Decimal(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Decimal(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Float64 | ColDecodeSpec::Float32 => DictValues::Float(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Float(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Text => DictValues::Text(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Text(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Bytes => DictValues::Bytes(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Bytes(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Date => DictValues::Date(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Date(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::TimestampMicros
        | ColDecodeSpec::TimestampMillis
        | ColDecodeSpec::TimestampNanos => DictValues::Timestamp(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Timestamp(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Duration => DictValues::Duration(
            payloads
                .into_iter()
                .map(|p| match p {
                    Payload::Duration(x) => Ok(x),
                    _ => Err(bad_payload()),
                })
                .collect::<io::Result<Vec<_>>>()?,
        ),
        ColDecodeSpec::Bool => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "dictionary page unsupported for Bool",
            ));
        }
    })
}

fn bad_payload() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "mismatched Parquet dictionary payload",
    )
}

pub fn decode_plain_values(
    spec: ColDecodeSpec,
    bytes: &[u8],
    count: usize,
) -> io::Result<Vec<Payload>> {
    if count == 0 {
        return Ok(Vec::new());
    }
    if spec == ColDecodeSpec::Bool {
        let (bools, _) = unpack_plain_booleans(bytes, count)?;
        return Ok(bools.into_iter().map(Payload::Bool).collect());
    }
    let mut out = Vec::with_capacity(count.min(65_536));
    let mut pos = 0usize;
    for _ in 0..count {
        let p = match spec {
            ColDecodeSpec::Int64 => Payload::Int(read_i64_le(bytes, &mut pos)?),
            ColDecodeSpec::Int32 => Payload::Int(i64::from(read_i32_le(bytes, &mut pos)?)),
            ColDecodeSpec::DecimalFixed(len, scale) => {
                let raw = read_slice(bytes, &mut pos, len)?;
                Payload::Decimal(scale_be_decimal(raw, scale)?)
            }
            ColDecodeSpec::DecimalVar(scale) => {
                let len = read_len_u32(bytes, &mut pos)?;
                let raw = read_slice(bytes, &mut pos, len)?;
                Payload::Decimal(scale_be_decimal(raw, scale)?)
            }
            ColDecodeSpec::DecimalI64(scale) => {
                let v = i128::from(read_i64_le(bytes, &mut pos)?);
                Payload::Decimal(scale_i128_decimal(v, scale)?)
            }
            ColDecodeSpec::DecimalI32(scale) => {
                let v = i128::from(read_i32_le(bytes, &mut pos)?);
                Payload::Decimal(scale_i128_decimal(v, scale)?)
            }
            ColDecodeSpec::Float64 => {
                let f = f64::from_bits(read_i64_le(bytes, &mut pos)? as u64);
                if !f.is_finite() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "non-finite f64 in Parquet Float column",
                    ));
                }
                Payload::Float(if f == 0.0 { 0 } else { f.to_bits() })
            }
            ColDecodeSpec::Float32 => {
                let f = f64::from(f32::from_bits(read_i32_le(bytes, &mut pos)? as u32));
                if !f.is_finite() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "non-finite f32 in Parquet Float column",
                    ));
                }
                Payload::Float(if f == 0.0 { 0 } else { f.to_bits() })
            }
            ColDecodeSpec::Text => {
                let len = read_len_u32(bytes, &mut pos)?;
                let raw = read_slice(bytes, &mut pos, len)?;
                let s = std::str::from_utf8(raw).map_err(|e| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid UTF-8 in Parquet Text: {e}"),
                    )
                })?;
                Payload::Text(s.to_owned())
            }
            ColDecodeSpec::Bytes => {
                let len = read_len_u32(bytes, &mut pos)?;
                let raw = read_slice(bytes, &mut pos, len)?;
                Payload::Bytes(raw.to_vec())
            }
            ColDecodeSpec::Date => Payload::Date(read_i32_le(bytes, &mut pos)?),
            ColDecodeSpec::TimestampMicros => Payload::Timestamp(read_i64_le(bytes, &mut pos)?),
            ColDecodeSpec::TimestampMillis => {
                let ms = read_i64_le(bytes, &mut pos)?;
                let us = ms.checked_mul(1_000).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "Parquet timestamp overflow")
                })?;
                Payload::Timestamp(us)
            }
            ColDecodeSpec::TimestampNanos => {
                let ns = read_i64_le(bytes, &mut pos)?;
                if ns.rem_euclid(1_000) != 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "sub-microsecond Parquet nanosecond timestamp cannot convert losslessly",
                    ));
                }
                Payload::Timestamp(ns.div_euclid(1_000))
            }
            ColDecodeSpec::Duration => Payload::Duration(read_i64_le(bytes, &mut pos)?),
            ColDecodeSpec::Bool => unreachable_bool(),
        };
        out.push(p);
    }
    Ok(out)
}

fn unreachable_bool() -> Payload {
    Payload::None
}

fn read_slice<'a>(bytes: &'a [u8], pos: &mut usize, len: usize) -> io::Result<&'a [u8]> {
    let end = pos
        .checked_add(len)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Parquet offset overflow"))?;
    let s = bytes.get(*pos..end).ok_or_else(|| {
        io::Error::new(io::ErrorKind::UnexpectedEof, "truncated Parquet page value")
    })?;
    *pos = end;
    Ok(s)
}

fn read_i32_le(bytes: &[u8], pos: &mut usize) -> io::Result<i32> {
    let s = read_slice(bytes, pos, 4)?;
    let arr: [u8; 4] = s.try_into().map_err(|_| bad_payload())?;
    Ok(i32::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], pos: &mut usize) -> io::Result<i64> {
    let s = read_slice(bytes, pos, 8)?;
    let arr: [u8; 8] = s.try_into().map_err(|_| bad_payload())?;
    Ok(i64::from_le_bytes(arr))
}

fn read_len_u32(bytes: &[u8], pos: &mut usize) -> io::Result<usize> {
    let s = read_slice(bytes, pos, 4)?;
    let arr: [u8; 4] = s.try_into().map_err(|_| bad_payload())?;
    Ok(u32::from_le_bytes(arr) as usize)
}

pub(super) fn scale_be_decimal(raw: &[u8], scale: i32) -> io::Result<i128> {
    if raw.is_empty() || raw.len() > 16 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Parquet decimal byte length out of range 1..=16",
        ));
    }
    let sign_ext = if (raw[0] & 0x80) != 0 { 0xFF } else { 0x00 };
    let mut arr = [sign_ext; 16];
    arr[16 - raw.len()..].copy_from_slice(raw);
    scale_i128_decimal(i128::from_be_bytes(arr), scale)
}

pub(super) fn scale_i128_decimal(val: i128, scale: i32) -> io::Result<i128> {
    let factor = 10i128.pow((18 - scale) as u32);
    let scaled = val
        .checked_mul(factor)
        .filter(|&n| n != i128::MIN)
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "Parquet decimal out of Dana domain",
            )
        })?;
    Ok(scaled)
}
