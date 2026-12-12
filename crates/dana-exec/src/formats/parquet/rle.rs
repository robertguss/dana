#![forbid(unsafe_code)]

use super::cursor::MAX_PAGE_VALUES;
use std::io;

#[must_use]
pub fn bit_width_for_max(max_val: u32) -> u8 {
    if max_val == 0 {
        0
    } else {
        (32 - max_val.leading_zeros()) as u8
    }
}

pub fn encode_rle_hybrid(values: &[u32], bit_width: u8, out: &mut Vec<u8>) -> io::Result<()> {
    if bit_width > 32 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("invalid RLE bit_width {bit_width}"),
        ));
    }
    if values.is_empty() {
        return Ok(());
    }
    if bit_width == 0 {
        for &v in values {
            if v != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "non-zero value for 0-bit RLE stream",
                ));
            }
        }
        write_uvarint(out, (values.len() as u64) << 1);
        return Ok(());
    }
    let max_allowed = if bit_width == 32 {
        u32::MAX
    } else {
        (1u32 << bit_width) - 1
    };
    for &v in values {
        if v > max_allowed {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "RLE value exceeds bit_width",
            ));
        }
    }

    let mut i = 0usize;
    while i < values.len() {
        let val = values[i];
        let mut run_len = 1usize;
        while i + run_len < values.len() && values[i + run_len] == val {
            run_len += 1;
        }
        if run_len >= 8 || i + run_len == values.len() {
            write_uvarint(out, (run_len as u64) << 1);
            let byte_width = (bit_width as usize).div_ceil(8);
            let le = val.to_le_bytes();
            out.extend_from_slice(&le[..byte_width]);
            i += run_len;
        } else {
            let start = i;
            let mut groups = 0usize;
            while i < values.len() {
                let rem = values.len() - i;
                let mut same = 1usize;
                while same < rem && values[i + same] == values[i] {
                    same += 1;
                }
                if same >= 8 && groups > 0 {
                    break;
                }
                let take = rem.min(8);
                i += take;
                groups += 1;
                if groups == 63 {
                    break;
                }
            }
            write_uvarint(out, ((groups as u64) << 1) | 1);
            let mut packed_idx = start;
            for _ in 0..groups {
                let mut group_vals = [0u32; 8];
                for slot in &mut group_vals {
                    if packed_idx < i {
                        *slot = values[packed_idx];
                        packed_idx += 1;
                    }
                }
                pack_8_values(&group_vals, bit_width, out);
            }
        }
    }
    Ok(())
}

fn pack_8_values(vals: &[u32; 8], bit_width: u8, out: &mut Vec<u8>) {
    let bw = bit_width as usize;
    let total_bytes = bw;
    let start_len = out.len();
    out.resize(start_len + total_bytes, 0);
    let dst = &mut out[start_len..];
    let mut bit_pos = 0usize;
    for &v in vals {
        let mut rem_bits = bw;
        let mut cur_val = v;
        while rem_bits > 0 {
            let byte_idx = bit_pos / 8;
            let bit_off = bit_pos % 8;
            let avail = 8 - bit_off;
            let take = rem_bits.min(avail);
            let mask = (1u32 << take) - 1;
            dst[byte_idx] |= ((cur_val & mask) as u8) << bit_off;
            cur_val >>= take;
            bit_pos += take;
            rem_bits -= take;
        }
    }
}

pub fn decode_rle_hybrid(
    src: &[u8],
    bit_width: u8,
    num_values: usize,
) -> io::Result<(Vec<u32>, usize)> {
    if bit_width > 32 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid RLE bit_width {bit_width}"),
        ));
    }
    if num_values > MAX_PAGE_VALUES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "RLE num_values exceeds safety cap",
        ));
    }
    let mut out = Vec::with_capacity(num_values.min(65_536));
    if num_values == 0 {
        return Ok((out, 0));
    }
    if bit_width == 0 && src.is_empty() {
        out.resize(num_values, 0);
        return Ok((out, 0));
    }
    let mut pos = 0usize;
    let max_allowed = if bit_width == 32 {
        u32::MAX
    } else {
        (1u32 << bit_width) - 1
    };
    let byte_width = (bit_width as usize).div_ceil(8);

    while out.len() < num_values {
        let header = read_uvarint(src, &mut pos)?;
        if (header & 1) == 0 {
            let count = usize::try_from(header >> 1).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "RLE run count overflow")
            })?;
            if count == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "zero-length RLE run",
                ));
            }
            let end = pos
                .checked_add(byte_width)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "RLE offset overflow"))?;
            let raw = src.get(pos..end).ok_or_else(|| {
                io::Error::new(io::ErrorKind::UnexpectedEof, "truncated RLE value")
            })?;
            pos = end;
            let mut buf = [0u8; 4];
            buf[..byte_width].copy_from_slice(raw);
            let val = u32::from_le_bytes(buf);
            if val > max_allowed {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "RLE value exceeds bit_width",
                ));
            }
            let take = count.min(num_values - out.len());
            out.resize(out.len() + take, val);
        } else {
            let num_groups = usize::try_from(header >> 1).map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "bit-packed group count overflow",
                )
            })?;
            if num_groups == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "zero-group bit-packed run",
                ));
            }
            let bw = bit_width as usize;
            let needed_bytes = num_groups.checked_mul(bw).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "bit-packed byte overflow")
            })?;
            let end = pos.checked_add(needed_bytes).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "bit-packed offset overflow")
            })?;
            let packed = src.get(pos..end).ok_or_else(|| {
                io::Error::new(io::ErrorKind::UnexpectedEof, "truncated bit-packed run")
            })?;
            pos = end;
            if bw == 0 {
                let take = num_groups.saturating_mul(8).min(num_values - out.len());
                out.resize(out.len() + take, 0);
            } else {
                for g in 0..num_groups {
                    let group_bytes = &packed[g * bw..(g + 1) * bw];
                    let unpacked = unpack_8_values(group_bytes, bw);
                    let take = 8.min(num_values - out.len());
                    out.extend_from_slice(&unpacked[..take]);
                    if out.len() == num_values {
                        break;
                    }
                }
            }
        }
    }
    Ok((out, pos))
}

fn unpack_8_values(bytes: &[u8], bw: usize) -> [u32; 8] {
    let mut vals = [0u32; 8];
    let mut bit_pos = 0usize;
    for slot in &mut vals {
        let mut rem_bits = bw;
        let mut acc = 0u32;
        let mut out_shift = 0usize;
        while rem_bits > 0 {
            let byte_idx = bit_pos / 8;
            let bit_off = bit_pos % 8;
            let avail = 8 - bit_off;
            let take = rem_bits.min(avail);
            let mask = ((1u16 << take) - 1) as u8;
            let bits = (bytes[byte_idx] >> bit_off) & mask;
            acc |= u32::from(bits) << out_shift;
            bit_pos += take;
            out_shift += take;
            rem_bits -= take;
        }
        *slot = acc;
    }
    vals
}

pub fn pack_plain_booleans(bools: &[bool], out: &mut Vec<u8>) {
    if bools.is_empty() {
        return;
    }
    let start = out.len();
    out.resize(start + bools.len().div_ceil(8), 0);
    let dst = &mut out[start..];
    for (i, &b) in bools.iter().enumerate() {
        if b {
            dst[i / 8] |= 1u8 << (i % 8);
        }
    }
}

pub fn unpack_plain_booleans(src: &[u8], count: usize) -> io::Result<(Vec<bool>, usize)> {
    let needed = count.div_ceil(8);
    if src.len() < needed {
        return Err(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "truncated PLAIN boolean buffer",
        ));
    }
    let mut out = Vec::with_capacity(count.min(65_536));
    for i in 0..count {
        out.push(((src[i / 8] >> (i % 8)) & 1) != 0);
    }
    Ok((out, needed))
}

fn write_uvarint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push(((n as u8) & 0x7F) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn read_uvarint(src: &[u8], pos: &mut usize) -> io::Result<u64> {
    let mut res = 0u64;
    let mut shift = 0u32;
    loop {
        let b = *src
            .get(*pos)
            .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated RLE varint"))?;
        *pos += 1;
        if shift == 63 && (b & 0xFE) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "RLE varint overflow",
            ));
        }
        res |= u64::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return Ok(res);
        }
        shift += 7;
    }
}
