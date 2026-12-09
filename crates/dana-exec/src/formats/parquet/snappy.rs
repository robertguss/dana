#![forbid(unsafe_code)]

use std::io;

pub fn snappy_decompress(
    src: &[u8],
    expected_uncompressed: usize,
    max_output_bytes: usize,
) -> io::Result<Vec<u8>> {
    let mut pos = 0usize;
    let decl_len = read_snappy_varint(src, &mut pos)?;
    if decl_len > max_output_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Snappy uncompressed size exceeds safety cap",
        ));
    }
    if decl_len != expected_uncompressed {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "Snappy Parquet page size mismatch: expected {expected_uncompressed}, got {decl_len}"
            ),
        ));
    }

    let mut out = Vec::with_capacity(decl_len);
    while pos < src.len() {
        let tag = src[pos];
        pos += 1;
        match tag & 0x03 {
            0x00 => {
                let len_code = usize::from(tag >> 2);
                let lit_len = if len_code < 60 {
                    len_code + 1
                } else {
                    let extra = len_code - 59;
                    let raw = read_slice(src, &mut pos, extra)?;
                    let mut acc = 0u32;
                    for (i, &b) in raw.iter().enumerate() {
                        acc |= u32::from(b) << (i * 8);
                    }
                    usize::try_from(acc)
                        .ok()
                        .and_then(|v| v.checked_add(1))
                        .ok_or_else(|| {
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                "Snappy literal length overflow",
                            )
                        })?
                };
                if lit_len > decl_len - out.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Snappy literal exceeds declared uncompressed length",
                    ));
                }
                let lit = read_slice(src, &mut pos, lit_len)?;
                out.extend_from_slice(lit);
            }
            0x01 => {
                let copy_len = usize::from((tag >> 2) & 0x07) + 4;
                let low = read_u8(src, &mut pos)?;
                let offset = (usize::from((tag >> 5) & 0x07) << 8) | usize::from(low);
                copy_backref(&mut out, offset, copy_len, decl_len)?;
            }
            0x02 => {
                let copy_len = usize::from(tag >> 2) + 1;
                let raw = read_slice(src, &mut pos, 2)?;
                let offset = usize::from(u16::from_le_bytes([raw[0], raw[1]]));
                copy_backref(&mut out, offset, copy_len, decl_len)?;
            }
            _ => {
                let copy_len = usize::from(tag >> 2) + 1;
                let raw = read_slice(src, &mut pos, 4)?;
                let offset = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as usize;
                copy_backref(&mut out, offset, copy_len, decl_len)?;
            }
        }
    }

    if out.len() != decl_len {
        return Err(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            format!(
                "truncated Snappy stream: expected {decl_len} bytes, got {}",
                out.len()
            ),
        ));
    }
    Ok(out)
}

fn copy_backref(
    out: &mut Vec<u8>,
    offset: usize,
    copy_len: usize,
    decl_len: usize,
) -> io::Result<()> {
    if offset == 0 || offset > out.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid Snappy backreference offset",
        ));
    }
    if copy_len > decl_len - out.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Snappy backreference exceeds declared uncompressed length",
        ));
    }
    let start = out.len() - offset;
    if offset >= copy_len {
        out.extend_from_within(start..start + copy_len);
    } else {
        let mut rem = copy_len;
        while rem > 0 {
            let take = rem.min(out.len() - start);
            out.extend_from_within(start..start + take);
            rem -= take;
        }
    }
    Ok(())
}

fn read_snappy_varint(src: &[u8], pos: &mut usize) -> io::Result<usize> {
    let mut val = 0u32;
    let mut shift = 0u32;
    loop {
        let b = read_u8(src, pos)?;
        if shift == 28 && (b & 0xF0) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Snappy uncompressed length varint overflow",
            ));
        }
        val |= u32::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return usize::try_from(val).map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Snappy uncompressed length exceeds usize",
                )
            });
        }
        shift += 7;
    }
}

fn read_u8(src: &[u8], pos: &mut usize) -> io::Result<u8> {
    let b = *src
        .get(*pos)
        .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated Snappy input"))?;
    *pos += 1;
    Ok(b)
}

fn read_slice<'a>(src: &'a [u8], pos: &mut usize, len: usize) -> io::Result<&'a [u8]> {
    let end = pos.checked_add(len).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "Snappy input offset overflow")
    })?;
    let s = src
        .get(*pos..end)
        .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated Snappy input"))?;
    *pos = end;
    Ok(s)
}
