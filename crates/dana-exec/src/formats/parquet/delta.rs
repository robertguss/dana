#![forbid(unsafe_code)]

use super::cursor::{MAX_PAGE_UNCOMPRESSED_BYTES, MAX_PAGE_VALUES};
use super::decode::{ColDecodeSpec, scale_be_decimal, scale_i128_decimal};
use dana_core::ir::Payload;
use std::io;

const MAX_DELTA_BLOCK_SIZE: usize = 1_048_576;

pub fn decode_delta_binary_packed_i32(
    src: &[u8],
    expected_count: usize,
) -> io::Result<(Vec<i32>, usize)> {
    let (raw, consumed) = decode_delta_binary_packed_raw(src, expected_count, 32, true)?;
    let vals = raw.into_iter().map(|v| v as i32).collect();
    Ok((vals, consumed))
}

pub fn decode_delta_binary_packed_i64(
    src: &[u8],
    expected_count: usize,
) -> io::Result<(Vec<i64>, usize)> {
    decode_delta_binary_packed_raw(src, expected_count, 64, false)
}

pub fn decode_delta_binary_packed_values(
    spec: ColDecodeSpec,
    bytes: &[u8],
    count: usize,
) -> io::Result<Vec<Payload>> {
    if count == 0 {
        return Ok(Vec::new());
    }
    match spec {
        ColDecodeSpec::Int32 => {
            let (vals, _) = decode_delta_binary_packed_i32(bytes, count)?;
            Ok(vals
                .into_iter()
                .map(|v| Payload::Int(i64::from(v)))
                .collect())
        }
        ColDecodeSpec::Date => {
            let (vals, _) = decode_delta_binary_packed_i32(bytes, count)?;
            Ok(vals.into_iter().map(Payload::Date).collect())
        }
        ColDecodeSpec::DecimalI32(scale) => {
            let (vals, _) = decode_delta_binary_packed_i32(bytes, count)?;
            vals.into_iter()
                .map(|v| scale_i128_decimal(i128::from(v), scale).map(Payload::Decimal))
                .collect()
        }
        ColDecodeSpec::Int64 => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            Ok(vals.into_iter().map(Payload::Int).collect())
        }
        ColDecodeSpec::Duration => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            Ok(vals.into_iter().map(Payload::Duration).collect())
        }
        ColDecodeSpec::DecimalI64(scale) => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            vals.into_iter()
                .map(|v| scale_i128_decimal(i128::from(v), scale).map(Payload::Decimal))
                .collect()
        }
        ColDecodeSpec::TimestampMicros => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            Ok(vals.into_iter().map(Payload::Timestamp).collect())
        }
        ColDecodeSpec::TimestampMillis => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            vals.into_iter()
                .map(|ms| {
                    ms.checked_mul(1_000)
                        .map(Payload::Timestamp)
                        .ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "Parquet timestamp overflow")
                        })
                })
                .collect()
        }
        ColDecodeSpec::TimestampNanos => {
            let (vals, _) = decode_delta_binary_packed_i64(bytes, count)?;
            vals.into_iter()
                .map(|ns| {
                    if ns.rem_euclid(1_000) != 0 {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "sub-microsecond Parquet nanosecond timestamp cannot convert losslessly",
                        ));
                    }
                    Ok(Payload::Timestamp(ns.div_euclid(1_000)))
                })
                .collect()
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("DELTA_BINARY_PACKED unsupported for {spec:?}"),
        )),
    }
}

pub fn decode_delta_length_byte_array_values(
    spec: ColDecodeSpec,
    bytes: &[u8],
    count: usize,
) -> io::Result<Vec<Payload>> {
    if count == 0 {
        return Ok(Vec::new());
    }
    if !matches!(
        spec,
        ColDecodeSpec::Text | ColDecodeSpec::Bytes | ColDecodeSpec::DecimalVar(_)
    ) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("DELTA_LENGTH_BYTE_ARRAY unsupported for {spec:?}"),
        ));
    }
    let (slices, _) = decode_delta_length_slices(bytes, count)?;
    let mut out = Vec::with_capacity(count.min(65_536));
    let mut total_bytes = 0usize;
    for raw in slices {
        let cost = std::mem::size_of::<Payload>().saturating_add(raw.len());
        total_bytes = total_bytes.checked_add(cost).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_LENGTH_BYTE_ARRAY total size overflow",
            )
        })?;
        if total_bytes > MAX_PAGE_UNCOMPRESSED_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_LENGTH_BYTE_ARRAY output exceeds safety cap",
            ));
        }
        out.push(decode_byte_slice_payload(spec, raw)?);
    }
    Ok(out)
}

pub fn decode_delta_byte_array_values(
    spec: ColDecodeSpec,
    bytes: &[u8],
    count: usize,
) -> io::Result<Vec<Payload>> {
    if count == 0 {
        return Ok(Vec::new());
    }
    if !matches!(
        spec,
        ColDecodeSpec::Text
            | ColDecodeSpec::Bytes
            | ColDecodeSpec::DecimalVar(_)
            | ColDecodeSpec::DecimalFixed(_, _)
    ) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("DELTA_BYTE_ARRAY unsupported for {spec:?}"),
        ));
    }
    let (prefix_lens, c1) = decode_delta_binary_packed_i32(bytes, count)?;
    let suffix_bytes = bytes.get(c1..).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "truncated DELTA_BYTE_ARRAY suffix stream",
        )
    })?;
    let (suffixes, _) = decode_delta_length_slices(suffix_bytes, count)?;

    let mut out = Vec::with_capacity(count.min(65_536));
    let mut prev: Vec<u8> = Vec::new();
    let mut total_bytes = 0usize;
    for (plen_i32, suffix) in prefix_lens.into_iter().zip(suffixes) {
        let plen = usize::try_from(plen_i32).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "negative DELTA_BYTE_ARRAY prefix length",
            )
        })?;
        if plen > prev.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_BYTE_ARRAY prefix length exceeds previous value length",
            ));
        }
        let new_len = plen.checked_add(suffix.len()).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_BYTE_ARRAY reconstructed length overflow",
            )
        })?;
        total_bytes = total_bytes.checked_add(new_len).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_BYTE_ARRAY total size overflow",
            )
        })?;
        if total_bytes > MAX_PAGE_UNCOMPRESSED_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_BYTE_ARRAY output exceeds safety cap",
            ));
        }
        let mut cur = Vec::with_capacity(new_len);
        cur.extend_from_slice(&prev[..plen]);
        cur.extend_from_slice(suffix);
        out.push(decode_byte_slice_payload(spec, &cur)?);
        prev = cur;
    }
    Ok(out)
}

fn decode_byte_slice_payload(spec: ColDecodeSpec, raw: &[u8]) -> io::Result<Payload> {
    match spec {
        ColDecodeSpec::Text => {
            let s = std::str::from_utf8(raw).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid UTF-8 in Parquet Text: {e}"),
                )
            })?;
            Ok(Payload::Text(s.to_owned()))
        }
        ColDecodeSpec::Bytes => Ok(Payload::Bytes(raw.to_vec())),
        ColDecodeSpec::DecimalVar(scale) => Ok(Payload::Decimal(scale_be_decimal(raw, scale)?)),
        ColDecodeSpec::DecimalFixed(fixed_len, scale) => {
            if raw.len() != fixed_len {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "DELTA_BYTE_ARRAY fixed-length mismatch: expected {fixed_len}, got {}",
                        raw.len()
                    ),
                ));
            }
            Ok(Payload::Decimal(scale_be_decimal(raw, scale)?))
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("unsupported byte array delta spec {spec:?}"),
        )),
    }
}

fn decode_delta_length_slices(src: &[u8], count: usize) -> io::Result<(Vec<&[u8]>, usize)> {
    let (lengths, mut pos) = decode_delta_binary_packed_i32(src, count)?;
    let mut out = Vec::with_capacity(count.min(65_536));
    for len_i32 in lengths {
        let len = usize::try_from(len_i32).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "negative DELTA_LENGTH_BYTE_ARRAY element length",
            )
        })?;
        let slice = read_slice(src, &mut pos, len)?;
        out.push(slice);
    }
    Ok((out, pos))
}

fn decode_delta_binary_packed_raw(
    src: &[u8],
    expected_count: usize,
    max_bw: u8,
    wrap_32: bool,
) -> io::Result<(Vec<i64>, usize)> {
    if expected_count > MAX_PAGE_VALUES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "DELTA_BINARY_PACKED count exceeds safety cap",
        ));
    }
    let mut pos = 0usize;
    let block_size = read_uleb128_usize(src, &mut pos)?;
    let miniblock_count = read_uleb128_usize(src, &mut pos)?;
    let total_count = read_uleb128_usize(src, &mut pos)?;
    let first_val = zigzag_decode_i64(read_uleb128(src, &mut pos)?);

    if block_size == 0
        || block_size > MAX_DELTA_BLOCK_SIZE
        || !block_size.is_multiple_of(128)
        || miniblock_count == 0
        || !block_size.is_multiple_of(miniblock_count)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid DELTA_BINARY_PACKED block geometry",
        ));
    }
    let values_per_mb = block_size / miniblock_count;
    if values_per_mb == 0 || !values_per_mb.is_multiple_of(32) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid DELTA_BINARY_PACKED miniblock size",
        ));
    }
    if total_count != expected_count {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "DELTA_BINARY_PACKED value count mismatch: expected {expected_count}, got {total_count}"
            ),
        ));
    }
    if total_count == 0 {
        return Ok((Vec::new(), pos));
    }

    let mut out = Vec::with_capacity(total_count.min(65_536));
    let mut cur = if wrap_32 {
        i64::from(first_val as i32)
    } else {
        first_val
    };
    out.push(cur);

    let mut unpacked = Vec::with_capacity(values_per_mb);
    while out.len() < total_count {
        let min_delta = zigzag_decode_i64(read_uleb128(src, &mut pos)?);
        let bit_widths = read_slice(src, &mut pos, miniblock_count)?;
        for &bw_byte in bit_widths {
            if out.len() >= total_count {
                break;
            }
            if bw_byte > max_bw {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("DELTA_BINARY_PACKED bit_width {bw_byte} exceeds {max_bw}"),
                ));
            }
            let bw = usize::from(bw_byte);
            let mb_bytes = (values_per_mb / 8).checked_mul(bw).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "DELTA_BINARY_PACKED miniblock byte size overflow",
                )
            })?;
            let packed = read_slice(src, &mut pos, mb_bytes)?;
            let take = values_per_mb.min(total_count - out.len());
            if bw == 0 {
                for _ in 0..take {
                    cur = step_delta(cur, min_delta, 0, wrap_32);
                    out.push(cur);
                }
            } else {
                unpacked.clear();
                unpack_bits_u64(packed, bw, take, &mut unpacked);
                for &d in &unpacked {
                    cur = step_delta(cur, min_delta, d, wrap_32);
                    out.push(cur);
                }
            }
        }
    }
    Ok((out, pos))
}

fn step_delta(cur: i64, min_delta: i64, delta: u64, wrap_32: bool) -> i64 {
    if wrap_32 {
        let c = (cur as i32)
            .wrapping_add(min_delta as i32)
            .wrapping_add(delta as i32);
        i64::from(c)
    } else {
        cur.wrapping_add(min_delta).wrapping_add(delta as i64)
    }
}

fn unpack_bits_u64(packed: &[u8], bw: usize, count: usize, out: &mut Vec<u64>) {
    let mut bit_pos = 0usize;
    for _ in 0..count {
        let mut rem_bits = bw;
        let mut acc = 0u64;
        let mut out_shift = 0usize;
        while rem_bits > 0 {
            let byte_idx = bit_pos / 8;
            let bit_off = bit_pos % 8;
            let avail = 8 - bit_off;
            let take = rem_bits.min(avail);
            let mask = ((1u16 << take) - 1) as u8;
            let bits = (packed[byte_idx] >> bit_off) & mask;
            acc |= u64::from(bits) << out_shift;
            bit_pos += take;
            out_shift += take;
            rem_bits -= take;
        }
        out.push(acc);
    }
}

fn zigzag_decode_i64(u: u64) -> i64 {
    ((u >> 1) as i64) ^ (-((u & 1) as i64))
}

fn read_uleb128(src: &[u8], pos: &mut usize) -> io::Result<u64> {
    let mut res = 0u64;
    let mut shift = 0u32;
    loop {
        let b = *src.get(*pos).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "truncated DELTA_BINARY_PACKED varint",
            )
        })?;
        *pos += 1;
        if shift == 63 && (b & 0xFE) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "DELTA_BINARY_PACKED varint overflow",
            ));
        }
        res |= u64::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return Ok(res);
        }
        shift += 7;
    }
}

fn read_uleb128_usize(src: &[u8], pos: &mut usize) -> io::Result<usize> {
    let v = read_uleb128(src, pos)?;
    usize::try_from(v).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "DELTA_BINARY_PACKED size exceeds usize",
        )
    })
}

fn read_slice<'a>(src: &'a [u8], pos: &mut usize, len: usize) -> io::Result<&'a [u8]> {
    let end = pos.checked_add(len).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "DELTA_BINARY_PACKED offset overflow",
        )
    })?;
    let s = src.get(*pos..end).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "truncated DELTA_BINARY_PACKED buffer",
        )
    })?;
    *pos = end;
    Ok(s)
}
