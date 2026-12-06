#![forbid(unsafe_code)]

use super::ParquetCompression;
use super::decode::{
    ColDecodeSpec, DictValues, LeafSpec, decode_plain_dictionary, decode_plain_values,
    validate_column_mapping,
};
use super::rle::decode_rle_hybrid;
use super::stats::{RowGroupPred, row_group_may_match};
use super::thrift::{
    ColumnChunk, CompactReader, Encoding, FileMetaData, PageHeader, PageType, Repetition,
    Statistics,
};
use crate::ffi::{gzip_decompress_block, zstd_decompress_block};
use crate::formats::{AdmissionState, StreamSinks, exact_header_permutation};
use crate::frontend::json::{self, Json};
use crate::ir::{Base, Expr, Field, Payload, ScalarTy, Source, Term};
use crate::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE};
use std::collections::BTreeSet;
use std::io::{self, Read, Seek, SeekFrom};

const MAX_FOOTER_BYTES: usize = 64 * 1024 * 1024;
const MAX_PAGE_UNCOMPRESSED_BYTES: usize = 64 * 1024 * 1024;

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

fn build_leaf_specs(
    info: &ParquetFileInfo,
    expected: &[(&str, Base)],
) -> Result<Vec<LeafSpec>, String> {
    let meta = &info.meta;
    if meta.schema.len() < 2 {
        return Err("Parquet schema must contain a root group and at least one leaf column".into());
    }
    let root = &meta.schema[0];
    if root.physical_type.is_some() || root.num_children != Some((meta.schema.len() - 1) as i32) {
        return Err("nested Parquet schemas are not supported".into());
    }
    let leaves = &meta.schema[1..];
    let expected_names: Vec<&str> = expected.iter().map(|(n, _)| *n).collect();
    let actual_names: Vec<&str> = leaves.iter().map(|s| s.name.as_str()).collect();
    let perm = exact_header_permutation(&expected_names, &actual_names)?;

    let mut specs = Vec::with_capacity(expected.len());
    for ((raw_name, base), &leaf_idx) in expected.iter().zip(&perm) {
        let el = &leaves[leaf_idx];
        let is_dur = info.duration_cols.contains(*raw_name);
        let decode = validate_column_mapping(el, *base, is_dur)?;
        specs.push(LeafSpec {
            col_idx: leaf_idx,
            name: (*raw_name).to_owned(),
            base: *base,
            nullable_in_file: el.repetition_type == Some(Repetition::Optional),
            decode,
        });
    }
    Ok(specs)
}

fn collect_expr_field_names(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.4 {
        Term::Lit(_) => {}
        Term::Field(n) => {
            out.insert(n.clone());
        }
        Term::If(c, t, f) => {
            collect_expr_field_names(c, out);
            collect_expr_field_names(t, out);
            collect_expr_field_names(f, out);
        }
        Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => collect_expr_field_names(a, out),
        Term::Bin(_, a, b) => {
            collect_expr_field_names(a, out);
            collect_expr_field_names(b, out);
        }
        Term::Interpolate(_, parts) => {
            for (expr, _) in parts {
                collect_expr_field_names(expr, out);
            }
        }
    }
}

fn placeholder_valid_payload(ty: ScalarTy) -> Payload {
    if ty.1 {
        return Payload::None;
    }
    match ty.0 {
        Base::Int => Payload::Int(0),
        Base::Decimal => Payload::Decimal(0),
        Base::Float => Payload::Float(0),
        Base::Bool => Payload::Bool(false),
        Base::Text => Payload::Text(String::new()),
        Base::Bytes => Payload::Bytes(Vec::new()),
        Base::Date => Payload::Date(0),
        Base::Timestamp => Payload::Timestamp(0),
        Base::Duration => Payload::Duration(0),
    }
}

pub fn stream_parquet_source<R: Read + Seek, FOk, FBad>(
    reader: &mut R,
    source: &Source,
    projected_source_cols: Option<&[usize]>,
    predicate: Option<&RowGroupPred>,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let info = read_parquet_metadata(reader)?;
    let expected: Vec<(&str, Base)> = source.2.iter().map(|c| (c.1.as_str(), c.2.0)).collect();
    let specs = build_leaf_specs(&info, &expected)?;

    let read_cols: Vec<usize> = match projected_source_cols {
        Some(proj) if !sinks.collect_bad => {
            let mut adm_names = BTreeSet::new();
            for col in &source.2 {
                if let Some(cond) = &col.6 {
                    collect_expr_field_names(cond, &mut adm_names);
                }
            }
            for key in &source.3 {
                for k in key {
                    adm_names.insert(k.clone());
                }
            }
            (0..source.2.len())
                .filter(|&ci| {
                    let col = &source.2[ci];
                    proj.contains(&ci)
                        || adm_names.contains(&col.0)
                        || (!col.2.1 && specs[ci].nullable_in_file)
                        || matches!(col.2.0, Base::Date | Base::Timestamp)
                })
                .collect()
        }
        _ => (0..source.2.len()).collect(),
    };

    let mut admit = AdmissionState::with_projection(
        source,
        projected_source_cols,
        sinks.collect_ok,
        sinks.collect_bad,
        DEFAULT_BATCH_SIZE,
    );
    let mut rec_line = 0usize;

    for rg in &info.meta.row_groups {
        if rg.columns.len() != info.meta.schema.len() - 1 {
            return Err("Parquet RowGroup column count mismatch".into());
        }
        if !sinks.collect_bad
            && info.meta.has_type_defined_column_orders
            && let Some(pred) = predicate
        {
            let lookup = |col_name: &str| -> Option<(ColDecodeSpec, Option<&Statistics>)> {
                let src_ci = source.2.iter().position(|c| c.0 == col_name)?;
                let spec = &specs[src_ci];
                let st = rg.columns[spec.col_idx]
                    .meta_data
                    .as_ref()
                    .and_then(|cm| cm.statistics.as_ref());
                Some((spec.decode, st))
            };
            if !row_group_may_match(pred, rg.num_rows, &lookup) {
                rec_line += usize::try_from(rg.num_rows).unwrap_or(0);
                continue;
            }
        }

        let rg_rows = usize::try_from(rg.num_rows)
            .map_err(|_| "Parquet RowGroup row count overflow".to_owned())?;
        if rg_rows == 0 {
            continue;
        }
        let mut decoded_cols: Vec<Vec<Payload>> = Vec::with_capacity(read_cols.len());
        for &src_ci in &read_cols {
            let spec = &specs[src_ci];
            let chunk = &rg.columns[spec.col_idx];
            let col_vals = read_column_chunk(reader, chunk, spec, rg_rows)
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            decoded_cols.push(col_vals);
        }

        let mut col_iters: Vec<_> = decoded_cols.into_iter().map(Vec::into_iter).collect();
        let mut row_buf: Vec<Payload> = source
            .2
            .iter()
            .map(|c| placeholder_valid_payload(c.2))
            .collect();
        for _ in 0..rg_rows {
            rec_line += 1;
            for (pos, &src_ci) in read_cols.iter().enumerate() {
                row_buf[src_ci] = col_iters[pos].next().unwrap_or(Payload::None);
            }
            let _ = admit.admit_decoded_row(rec_line, &row_buf, sinks.on_ok, sinks.on_bad)?;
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
    let expected: Vec<(&str, Base)> = fields.iter().map(|f| (f.0.as_str(), f.1.0)).collect();
    let specs = build_leaf_specs(&info, &expected)?;
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.1).collect();
    let mut batches = Vec::new();

    for rg in &info.meta.row_groups {
        if rg.columns.len() != info.meta.schema.len() - 1 {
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
        let mut decoded_cols: Vec<Vec<Payload>> = Vec::with_capacity(specs.len());
        for spec in &specs {
            let chunk = &rg.columns[spec.col_idx];
            let col_vals = read_column_chunk(reader, chunk, spec, rg_rows)
                .map_err(|e| format!("Parquet decode error on '{}': {e}", spec.name))?;
            decoded_cols.push(col_vals);
        }
        let mut col_iters: Vec<_> = decoded_cols.into_iter().map(Vec::into_iter).collect();
        let mut bb = BatchBuilder::new(tys.clone(), DEFAULT_BATCH_SIZE);
        let mut row_buf = vec![Payload::None; fields.len()];
        for _ in 0..rg_rows {
            for (ci, f) in fields.iter().enumerate() {
                let p = col_iters[ci].next().unwrap_or(Payload::None);
                let v = crate::ir::Value(f.1, p.clone());
                if !v.valid() {
                    return Err(format!("invalid scalar payload in column '{}'", f.0));
                }
                row_buf[ci] = p;
            }
            bb.push_payloads(&row_buf);
            if bb.is_full()
                && let Some(batch) = bb.flush()
            {
                batches.push(batch);
            }
        }
        if let Some(batch) = bb.flush() {
            batches.push(batch);
        }
    }
    Ok(batches)
}

fn read_column_chunk<R: Read + Seek>(
    reader: &mut R,
    chunk: &ColumnChunk,
    spec: &LeafSpec,
    expected_rows: usize,
) -> io::Result<Vec<Payload>> {
    let cm = chunk
        .meta_data
        .as_ref()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing ColumnMetaData"))?;
    let comp = ParquetCompression::from_codec(cm.codec)
        .map_err(|msg| io::Error::new(io::ErrorKind::InvalidData, msg))?;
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
    reader.seek(SeekFrom::Start(start_off as u64))?;

    let mut dict: Option<DictValues> = None;
    let mut out = Vec::with_capacity(expected_rows.min(65_536));

    while out.len() < expected_rows {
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
                let uncomp = decompress_page(&raw_comp, uncomp_sz, comp)?;
                dict = Some(decode_plain_dictionary(spec.decode, &uncomp, dict_count)?);
            }
            PageType::DataPage => {
                let dph = ph.data_page_header.ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "missing DataPageHeader")
                })?;
                let page_vals = usize::try_from(dph.num_values).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "negative page num_values")
                })?;
                if page_vals > expected_rows.saturating_sub(out.len()) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Parquet DataPage num_values exceeds row group count",
                    ));
                }
                let uncomp = decompress_page(&raw_comp, uncomp_sz, comp)?;
                let mut pos = 0usize;
                let (present_mask, present_count) = if spec.nullable_in_file {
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
                        u32::from_le_bytes([uncomp[0], uncomp[1], uncomp[2], uncomp[3]]) as usize;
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
                decode_page_values(
                    PageDecodeReq {
                        spec: spec.decode,
                        encoding: dph.encoding,
                        is_v2: false,
                        val_bytes: &uncomp[pos..],
                        present_count,
                        page_vals,
                        present_mask: present_mask.as_deref(),
                        dict: dict.as_ref(),
                    },
                    &mut out,
                )?;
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
                if page_vals > expected_rows.saturating_sub(out.len()) {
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
                let (present_mask, present_count) = if spec.nullable_in_file {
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
                let is_comp = dph2.is_compressed.unwrap_or(true);
                let val_comp = &raw_comp[def_len..];
                let val_uncomp_sz = uncomp_sz - def_len;
                let val_bytes = if is_comp {
                    decompress_page(val_comp, val_uncomp_sz, comp)?
                } else {
                    if val_comp.len() != val_uncomp_sz {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "uncompressed DataPageV2 size mismatch",
                        ));
                    }
                    val_comp.to_vec()
                };
                decode_page_values(
                    PageDecodeReq {
                        spec: spec.decode,
                        encoding: dph2.encoding,
                        is_v2: true,
                        val_bytes: &val_bytes,
                        present_count,
                        page_vals,
                        present_mask: present_mask.as_deref(),
                        dict: dict.as_ref(),
                    },
                    &mut out,
                )?;
            }
            PageType::IndexPage => {}
        }
    }

    if out.len() != expected_rows {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "Parquet column row count mismatch: expected {expected_rows}, got {}",
                out.len()
            ),
        ));
    }
    Ok(out)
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
                for idx in indices {
                    vals.push(dict.get_payload(idx as usize)?);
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

fn decompress_page(
    compressed: &[u8],
    expected_uncompressed: usize,
    codec: ParquetCompression,
) -> io::Result<Vec<u8>> {
    let out = match codec {
        ParquetCompression::Uncompressed => {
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
        ParquetCompression::Gzip => {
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
        ParquetCompression::Zstd => zstd_decompress_block(
            compressed,
            expected_uncompressed,
            MAX_PAGE_UNCOMPRESSED_BYTES,
        )?,
    };
    Ok(out)
}
