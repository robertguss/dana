#![forbid(unsafe_code)]

use super::decode::{
    ColDecodeSpec, DictValues, LeafSpec, decode_plain_dictionary, decode_plain_values,
};
use super::delta::{
    decode_delta_binary_packed_values, decode_delta_byte_array_values,
    decode_delta_length_byte_array_values,
};
use super::rle::decode_rle_hybrid;
use super::snappy::snappy_decompress;
use super::thrift::{ColumnChunk, CompactReader, CompressionCodec, Encoding, PageHeader, PageType};
use crate::ffi::{gzip_decompress_block, zstd_decompress_block};
use dana_core::ir::Payload;
use std::io::{self, Read, Seek, SeekFrom};

pub(super) const MAX_FOOTER_BYTES: usize = 64 * 1024 * 1024;
pub(super) const MAX_PAGE_UNCOMPRESSED_BYTES: usize = 64 * 1024 * 1024;
pub(super) const MAX_PAGE_VALUES: usize = 2_097_152;

pub(super) struct ColumnChunkCursor<'a> {
    spec: &'a LeafSpec,
    codec: CompressionCodec,
    next_offset: u64,
    remaining_rows: usize,
    dict: Option<DictValues>,
    page_buf: Vec<Payload>,
    page_pos: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PageMode {
    Decode,
    ValidateFraming,
}

impl<'a> ColumnChunkCursor<'a> {
    pub(super) fn new(
        chunk: &ColumnChunk,
        spec: &'a LeafSpec,
        expected_rows: usize,
    ) -> io::Result<Self> {
        let cm = chunk
            .meta_data
            .as_ref()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing ColumnMetaData"))?;
        let codec = validate_read_codec(cm.codec)?;
        let start_off = match cm.dictionary_page_offset {
            Some(d) if d > 0 && d < cm.data_page_offset => d,
            _ => cm.data_page_offset,
        };
        if start_off < 4 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid Parquet column chunk offset",
            ));
        }
        Ok(Self {
            spec,
            codec,
            next_offset: start_off as u64,
            remaining_rows: expected_rows,
            dict: None,
            page_buf: Vec::new(),
            page_pos: 0,
        })
    }

    pub(super) fn pull_into<R: Read + Seek>(
        &mut self,
        reader: &mut R,
        count: usize,
        dst: &mut Vec<Payload>,
    ) -> io::Result<()> {
        dst.clear();
        while dst.len() < count {
            if self.page_pos < self.page_buf.len() {
                let avail = self.page_buf.len() - self.page_pos;
                let take = avail.min(count - dst.len());
                for slot in &mut self.page_buf[self.page_pos..self.page_pos + take] {
                    dst.push(std::mem::replace(slot, Payload::None));
                }
                self.page_pos += take;
                if self.page_pos == self.page_buf.len() {
                    if self.page_buf.capacity() > 8192 {
                        self.page_buf = Vec::new();
                    } else {
                        self.page_buf.clear();
                    }
                    self.page_pos = 0;
                }
            } else {
                self.load_next_data_page(reader, PageMode::Decode)?;
            }
        }
        Ok(())
    }

    pub(super) fn validate_framing<R: Read + Seek>(&mut self, reader: &mut R) -> io::Result<()> {
        while self.remaining_rows > 0 {
            self.load_next_data_page(reader, PageMode::ValidateFraming)?;
        }
        self.finish_row_group()
    }

    pub(super) fn finish_row_group(&self) -> io::Result<()> {
        if self.remaining_rows != 0 || self.page_pos != self.page_buf.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Parquet column row count mismatch at end of row group",
            ));
        }
        Ok(())
    }

    fn load_next_data_page<R: Read + Seek>(
        &mut self,
        reader: &mut R,
        mode: PageMode,
    ) -> io::Result<()> {
        if self.remaining_rows == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Parquet column ended before row group",
            ));
        }
        reader.seek(SeekFrom::Start(self.next_offset))?;
        loop {
            let ph = read_next_page_header(reader)?;
            if ph.compressed_page_size < 0 || ph.uncompressed_page_size < 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "negative Parquet page size",
                ));
            }
            let comp_sz = ph.compressed_page_size as usize;
            let uncomp_sz = ph.uncompressed_page_size as usize;
            if uncomp_sz > MAX_PAGE_UNCOMPRESSED_BYTES || comp_sz > MAX_PAGE_UNCOMPRESSED_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Parquet page size exceeds safety cap",
                ));
            }
            let mut raw_comp = vec![0u8; comp_sz];
            reader.read_exact(&mut raw_comp)?;
            self.next_offset = reader.stream_position()?;

            match ph.page_type {
                PageType::DictionaryPage => {
                    let dph = ph.dictionary_page_header.ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "missing DictionaryPageHeader")
                    })?;
                    if !matches!(dph.encoding, Encoding::Plain | Encoding::PlainDictionary) {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("unsupported Parquet dictionary encoding {:?}", dph.encoding),
                        ));
                    }
                    let dict_count = usize::try_from(dph.num_values).map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "negative dictionary count")
                    })?;
                    if dict_count > MAX_PAGE_VALUES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet dictionary count exceeds safety cap",
                        ));
                    }
                    let uncomp = decompress_page(&raw_comp, uncomp_sz, self.codec)?;
                    if mode == PageMode::Decode {
                        self.dict = Some(decode_plain_dictionary(
                            self.spec.decode,
                            &uncomp,
                            dict_count,
                        )?);
                    }
                }
                PageType::DataPage => {
                    let dph = ph.data_page_header.ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "missing DataPageHeader")
                    })?;
                    let page_vals = usize::try_from(dph.num_values).map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "negative page num_values")
                    })?;
                    if page_vals > MAX_PAGE_VALUES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet DataPage num_values exceeds safety cap",
                        ));
                    }
                    if page_vals > self.remaining_rows {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet DataPage num_values exceeds row group count",
                        ));
                    }
                    let uncomp = decompress_page(&raw_comp, uncomp_sz, self.codec)?;
                    let mut pos = 0usize;
                    let (present_mask, present_count) = if self.spec.nullable_in_file {
                        if dph.definition_level_encoding != Encoding::Rle {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "unsupported definition level encoding {:?}",
                                    dph.definition_level_encoding
                                ),
                            ));
                        }
                        if pos + 4 > uncomp.len() {
                            return Err(io::Error::new(
                                io::ErrorKind::UnexpectedEof,
                                "missing definition level length",
                            ));
                        }
                        let def_len =
                            u32::from_le_bytes([uncomp[0], uncomp[1], uncomp[2], uncomp[3]])
                                as usize;
                        pos += 4;
                        let def_end = pos.checked_add(def_len).ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "definition level overflow")
                        })?;
                        let def_slice = uncomp.get(pos..def_end).ok_or_else(|| {
                            io::Error::new(
                                io::ErrorKind::UnexpectedEof,
                                "truncated definition level bytes",
                            )
                        })?;
                        pos = def_end;
                        let (levels, _) = decode_rle_hybrid(def_slice, 1, page_vals)?;
                        let mut p_cnt = 0usize;
                        let mask: Vec<bool> = levels
                            .into_iter()
                            .map(|lv| {
                                let valid = lv == 1;
                                if valid {
                                    p_cnt += 1;
                                }
                                valid
                            })
                            .collect();
                        (Some(mask), p_cnt)
                    } else {
                        (None, page_vals)
                    };
                    self.page_buf.clear();
                    self.page_pos = 0;
                    if mode == PageMode::Decode {
                        decode_page_values(
                            PageDecodeReq {
                                spec: self.spec.decode,
                                encoding: dph.encoding,
                                is_v2: false,
                                val_bytes: &uncomp[pos..],
                                present_count,
                                page_vals,
                                present_mask: present_mask.as_deref(),
                                dict: self.dict.as_ref(),
                            },
                            &mut self.page_buf,
                        )?;
                    }
                    self.remaining_rows -= page_vals;
                    if mode == PageMode::ValidateFraming || !self.page_buf.is_empty() {
                        return Ok(());
                    }
                }
                PageType::DataPageV2 => {
                    let dph2 = ph.data_page_header_v2.ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "missing DataPageHeaderV2")
                    })?;
                    if dph2.repetition_levels_byte_length != 0 {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "repeated DataPageV2 is unsupported",
                        ));
                    }
                    let page_vals = usize::try_from(dph2.num_values).map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "negative v2 num_values")
                    })?;
                    if page_vals > MAX_PAGE_VALUES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet DataPageV2 num_values exceeds safety cap",
                        ));
                    }
                    let page_rows = usize::try_from(dph2.num_rows).map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "negative v2 num_rows")
                    })?;
                    let page_nulls = usize::try_from(dph2.num_nulls).map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "negative v2 num_nulls")
                    })?;
                    if page_rows != page_vals {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "flat Parquet DataPageV2 num_rows must equal num_values",
                        ));
                    }
                    if page_vals > self.remaining_rows {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet DataPageV2 num_values exceeds row group count",
                        ));
                    }
                    let def_len =
                        usize::try_from(dph2.definition_levels_byte_length).map_err(|_| {
                            io::Error::new(io::ErrorKind::InvalidData, "negative v2 def_len")
                        })?;
                    if def_len > raw_comp.len() || def_len > uncomp_sz {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "invalid v2 definition_levels_byte_length",
                        ));
                    }
                    let (present_mask, present_count) = if self.spec.nullable_in_file {
                        let (levels, _) = decode_rle_hybrid(&raw_comp[..def_len], 1, page_vals)?;
                        let mut p_cnt = 0usize;
                        let mask: Vec<bool> = levels
                            .into_iter()
                            .map(|lv| {
                                let valid = lv == 1;
                                if valid {
                                    p_cnt += 1;
                                }
                                valid
                            })
                            .collect();
                        (Some(mask), p_cnt)
                    } else {
                        (None, page_vals)
                    };
                    if page_nulls != page_vals - present_count {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet DataPageV2 num_nulls mismatch",
                        ));
                    }
                    let is_comp = dph2.is_compressed.unwrap_or(true);
                    let val_comp = &raw_comp[def_len..];
                    let val_uncomp_sz = uncomp_sz - def_len;
                    let val_bytes = if val_uncomp_sz == 0 && val_comp.is_empty() {
                        Vec::new()
                    } else if is_comp {
                        decompress_page(val_comp, val_uncomp_sz, self.codec)?
                    } else {
                        if val_comp.len() != val_uncomp_sz {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "uncompressed DataPageV2 size mismatch",
                            ));
                        }
                        val_comp.to_vec()
                    };
                    self.page_buf.clear();
                    self.page_pos = 0;
                    if mode == PageMode::Decode {
                        decode_page_values(
                            PageDecodeReq {
                                spec: self.spec.decode,
                                encoding: dph2.encoding,
                                is_v2: true,
                                val_bytes: &val_bytes,
                                present_count,
                                page_vals,
                                present_mask: present_mask.as_deref(),
                                dict: self.dict.as_ref(),
                            },
                            &mut self.page_buf,
                        )?;
                    }
                    self.remaining_rows -= page_vals;
                    if mode == PageMode::ValidateFraming || !self.page_buf.is_empty() {
                        return Ok(());
                    }
                }
                PageType::IndexPage => {}
            }
        }
    }
}

struct PageDecodeReq<'a> {
    spec: ColDecodeSpec,
    encoding: Encoding,
    is_v2: bool,
    val_bytes: &'a [u8],
    present_count: usize,
    page_vals: usize,
    present_mask: Option<&'a [bool]>,
    dict: Option<&'a DictValues>,
}

fn decode_page_values(req: PageDecodeReq<'_>, out: &mut Vec<Payload>) -> io::Result<()> {
    let decoded_present = match req.encoding {
        Encoding::Plain => decode_plain_values(req.spec, req.val_bytes, req.present_count)?,
        Encoding::RleDictionary | Encoding::PlainDictionary => {
            let dict = req.dict.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "dictionary-encoded Parquet page missing dictionary page",
                )
            })?;
            if req.present_count == 0 {
                Vec::new()
            } else {
                let bw = *req.val_bytes.first().ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "missing RLE dictionary bit_width",
                    )
                })?;
                if bw > 32 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid RLE dictionary bit_width {bw}"),
                    ));
                }
                let (indices, _) = decode_rle_hybrid(&req.val_bytes[1..], bw, req.present_count)?;
                let mut vals = Vec::with_capacity(req.present_count.min(65_536));
                let mut total_bytes = 0usize;
                for idx in indices {
                    let idx_usize = idx as usize;
                    let cost = dict.payload_byte_cost(idx_usize)?;
                    total_bytes = total_bytes.checked_add(cost).ok_or_else(|| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet dictionary page byte count overflow",
                        )
                    })?;
                    if total_bytes > MAX_PAGE_UNCOMPRESSED_BYTES {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "Parquet dictionary page expansion exceeds safety cap",
                        ));
                    }
                    vals.push(dict.get_payload(idx_usize)?);
                }
                vals
            }
        }
        Encoding::Rle if req.spec == ColDecodeSpec::Bool => {
            if req.present_count == 0 {
                Vec::new()
            } else {
                let slice = if req.is_v2 {
                    req.val_bytes
                } else {
                    if req.val_bytes.len() < 4 {
                        return Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "missing RLE boolean length prefix",
                        ));
                    }
                    let decl_len = u32::from_le_bytes([
                        req.val_bytes[0],
                        req.val_bytes[1],
                        req.val_bytes[2],
                        req.val_bytes[3],
                    ]) as usize;
                    let end = 4usize.checked_add(decl_len).ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "RLE boolean length overflow")
                    })?;
                    req.val_bytes.get(4..end).ok_or_else(|| {
                        io::Error::new(io::ErrorKind::UnexpectedEof, "truncated RLE boolean page")
                    })?
                };
                let (bits, _) = decode_rle_hybrid(slice, 1, req.present_count)?;
                bits.into_iter().map(|b| Payload::Bool(b != 0)).collect()
            }
        }
        Encoding::DeltaBinaryPacked => {
            decode_delta_binary_packed_values(req.spec, req.val_bytes, req.present_count)?
        }
        Encoding::DeltaLengthByteArray => {
            decode_delta_length_byte_array_values(req.spec, req.val_bytes, req.present_count)?
        }
        Encoding::DeltaByteArray => {
            decode_delta_byte_array_values(req.spec, req.val_bytes, req.present_count)?
        }
        other => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported Parquet page encoding {other:?}"),
            ));
        }
    };

    if let Some(mask) = req.present_mask {
        let mut it = decoded_present.into_iter();
        for &valid in mask {
            if valid {
                out.push(it.next().ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "short Parquet value stream")
                })?);
            } else {
                out.push(Payload::None);
            }
        }
    } else {
        if decoded_present.len() != req.page_vals {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Parquet required page count mismatch",
            ));
        }
        out.extend(decoded_present);
    }
    Ok(())
}

fn read_next_page_header<R: Read + Seek>(reader: &mut R) -> io::Result<PageHeader> {
    let start = reader.stream_position()?;
    let mut cap = 4096usize;
    loop {
        reader.seek(SeekFrom::Start(start))?;
        let mut buf = vec![0u8; cap];
        let mut read = 0usize;
        while read < cap {
            let n = reader.read(&mut buf[read..])?;
            if n == 0 {
                break;
            }
            read += n;
        }
        if read == 0 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "unexpected EOF reading Parquet PageHeader",
            ));
        }
        let mut cr = CompactReader::new(&buf[..read]);
        match cr.read_page_header() {
            Ok(ph) => {
                reader.seek(SeekFrom::Start(start + cr.position() as u64))?;
                return Ok(ph);
            }
            Err(e)
                if e.kind() == io::ErrorKind::UnexpectedEof
                    && read == cap
                    && cap < MAX_FOOTER_BYTES =>
            {
                cap *= 2;
            }
            Err(e) => return Err(e),
        }
    }
}

fn validate_read_codec(codec: CompressionCodec) -> io::Result<CompressionCodec> {
    match codec {
        CompressionCodec::Uncompressed
        | CompressionCodec::Snappy
        | CompressionCodec::Gzip
        | CompressionCodec::Zstd => Ok(codec),
        other => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "unsupported Parquet compression codec {other:?} (only UNCOMPRESSED, SNAPPY, GZIP, ZSTD are supported)"
            ),
        )),
    }
}

fn decompress_page(
    compressed: &[u8],
    expected_uncompressed: usize,
    codec: CompressionCodec,
) -> io::Result<Vec<u8>> {
    let out = match codec {
        CompressionCodec::Uncompressed => {
            if compressed.len() != expected_uncompressed {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "uncompressed Parquet page size mismatch: expected {expected_uncompressed}, got {}",
                        compressed.len()
                    ),
                ));
            }
            compressed.to_vec()
        }
        CompressionCodec::Snappy => snappy_decompress(
            compressed,
            expected_uncompressed,
            MAX_PAGE_UNCOMPRESSED_BYTES,
        )?,
        CompressionCodec::Gzip => {
            let raw = gzip_decompress_block(compressed, MAX_PAGE_UNCOMPRESSED_BYTES)?;
            if raw.len() != expected_uncompressed {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "gzip Parquet page size mismatch: expected {expected_uncompressed}, got {}",
                        raw.len()
                    ),
                ));
            }
            raw
        }
        CompressionCodec::Zstd => zstd_decompress_block(
            compressed,
            expected_uncompressed,
            MAX_PAGE_UNCOMPRESSED_BYTES,
        )?,
        other => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported Parquet compression codec {other:?}"),
            ));
        }
    };
    Ok(out)
}
