#![forbid(unsafe_code)]

#[path = "common/parquet.rs"]
mod parquet_test;

use dana_core::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, ExtraColumns, Field, Gen, Grain, Label, Payload,
    Risk, ScalarTy, Source, SourceTy, TableTy, Trust,
};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::decode::ColDecodeSpec;
use dana_exec::formats::parquet::delta::{
    decode_delta_binary_packed_i32, decode_delta_binary_packed_i64,
    decode_delta_binary_packed_values, decode_delta_byte_array_values,
    decode_delta_length_byte_array_values,
};
use dana_exec::formats::parquet::reader::stream_parquet_source;
use dana_exec::formats::parquet::snappy::snappy_decompress;
use dana_exec::formats::parquet::thrift::{
    ColumnChunk, ColumnMetaData, CompactWriter, CompressionCodec, DataPageHeader, DataPageHeaderV2,
    Encoding, FileMetaData, LogicalType, PageHeader, PageType, PhysicalType, Repetition, RowGroup,
    SchemaElement,
};
use dana_exec::vm::batch::{ColumnBatch, batches_to_rows};
use parquet_test::read_parquet_fields;
use std::error::Error;
use std::io::Cursor;

fn encode_uvarint(mut v: u64, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn encode_zigzag_i64(v: i64, out: &mut Vec<u8>) {
    let zz = ((v << 1) ^ (v >> 63)) as u64;
    encode_uvarint(zz, out);
}

fn snappy_emit_literal(bytes: &[u8], out: &mut Vec<u8>) {
    let len = bytes.len();
    if len == 0 {
        return;
    }
    let n = len - 1;
    if n < 60 {
        out.push((n as u8) << 2);
    } else if n < 256 {
        out.push(60 << 2);
        out.push(n as u8);
    } else if n < 65_536 {
        out.push(61 << 2);
        out.extend_from_slice(&(n as u16).to_le_bytes());
    } else {
        out.push(63 << 2);
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }
    out.extend_from_slice(bytes);
}

fn snappy_compress_simple(src: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_uvarint(src.len() as u64, &mut out);
    let mut i = 0usize;
    let mut lit_start = 0usize;
    while i < src.len() {
        let mut best_len = 0usize;
        let mut best_off = 0usize;
        if i >= 1 && i + 4 <= src.len() {
            let max_off = i.min(2047);
            for off in 1..=max_off.min(64) {
                let mut m = 0usize;
                while i + m < src.len() && m < 64 && src[i - off + (m % off)] == src[i + m] {
                    m += 1;
                }
                if m >= 4 && m > best_len {
                    best_len = m;
                    best_off = off;
                }
            }
        }
        if best_len >= 4 {
            if lit_start < i {
                snappy_emit_literal(&src[lit_start..i], &mut out);
            }
            if best_len <= 11 && best_off < 2048 {
                let tag =
                    0x01 | (((best_len - 4) as u8) << 2) | ((((best_off >> 8) & 0x07) as u8) << 5);
                out.push(tag);
                out.push((best_off & 0xFF) as u8);
            } else {
                let tag = 0x02 | (((best_len - 1) as u8) << 2);
                out.push(tag);
                out.extend_from_slice(&(best_off as u16).to_le_bytes());
            }
            i += best_len;
            lit_start = i;
        } else {
            i += 1;
        }
    }
    if lit_start < src.len() {
        snappy_emit_literal(&src[lit_start..], &mut out);
    }
    out
}

fn encode_delta_binary_packed_generic(
    vals: &[i64],
    block_size: usize,
    miniblocks: usize,
    is_i32: bool,
    junk_unused_widths: bool,
) -> Vec<u8> {
    let mut out = Vec::new();
    encode_uvarint(block_size as u64, &mut out);
    encode_uvarint(miniblocks as u64, &mut out);
    encode_uvarint(vals.len() as u64, &mut out);
    if vals.is_empty() {
        encode_zigzag_i64(0, &mut out);
        return out;
    }
    encode_zigzag_i64(vals[0], &mut out);
    let mut deltas = Vec::with_capacity(vals.len().saturating_sub(1));
    for pair in vals.windows(2) {
        let d = if is_i32 {
            i64::from((pair[1] as i32).wrapping_sub(pair[0] as i32))
        } else {
            pair[1].wrapping_sub(pair[0])
        };
        deltas.push(d);
    }
    let vals_per_mini = block_size / miniblocks;
    let mut idx = 0usize;
    while idx < deltas.len() {
        let blk_end = (idx + block_size).min(deltas.len());
        let blk = &deltas[idx..blk_end];
        let min_d = *blk.iter().min().unwrap_or(&0);
        encode_zigzag_i64(min_d, &mut out);
        let rel: Vec<u64> = blk
            .iter()
            .map(|&d| {
                if is_i32 {
                    u64::from((d as i32).wrapping_sub(min_d as i32) as u32)
                } else {
                    d.wrapping_sub(min_d) as u64
                }
            })
            .collect();
        let active_minis = rel.len().div_ceil(vals_per_mini);
        let mut widths = vec![0u8; miniblocks];
        for (mi, chunk) in rel.chunks(vals_per_mini).enumerate() {
            let max_v = chunk.iter().copied().max().unwrap_or(0);
            widths[mi] = if max_v == 0 {
                0
            } else {
                (64 - max_v.leading_zeros()) as u8
            };
        }
        if junk_unused_widths {
            for w in widths.iter_mut().skip(active_minis) {
                *w = 250;
            }
        }
        out.extend_from_slice(&widths);
        for (mi, chunk) in rel.chunks(vals_per_mini).enumerate() {
            let bw = usize::from(widths[mi]);
            if bw == 0 {
                continue;
            }
            let total_bits = vals_per_mini * bw;
            let mut packed = vec![0u8; total_bits / 8];
            let mut bit_pos = 0usize;
            for i in 0..vals_per_mini {
                let val = chunk.get(i).copied().unwrap_or(0);
                for b in 0..bw {
                    if ((val >> b) & 1) != 0 {
                        packed[(bit_pos + b) / 8] |= 1u8 << ((bit_pos + b) % 8);
                    }
                }
                bit_pos += bw;
            }
            out.extend_from_slice(&packed);
        }
        idx = blk_end;
    }
    out
}

fn encode_delta_length_byte_array(items: &[&[u8]]) -> Vec<u8> {
    let lens: Vec<i64> = items.iter().map(|b| b.len() as i64).collect();
    let mut out = encode_delta_binary_packed_generic(&lens, 128, 4, true, false);
    for b in items {
        out.extend_from_slice(b);
    }
    out
}

fn encode_delta_byte_array(items: &[&[u8]]) -> Vec<u8> {
    let mut prefixes = Vec::with_capacity(items.len());
    let mut suffixes: Vec<&[u8]> = Vec::with_capacity(items.len());
    let mut prev: &[u8] = &[];
    for &item in items {
        let shared = prev
            .iter()
            .zip(item.iter())
            .take_while(|(a, b)| a == b)
            .count();
        prefixes.push(shared as i64);
        suffixes.push(&item[shared..]);
        prev = item;
    }
    let mut out = encode_delta_binary_packed_generic(&prefixes, 128, 4, true, false);
    out.extend_from_slice(&encode_delta_length_byte_array(&suffixes));
    out
}

#[test]
fn snappy_roundtrip_all_tags_rle_and_dos_bounds() -> Result<(), Box<dyn Error>> {
    assert_eq!(snappy_decompress(&[0x00], 0, 1024)?, Vec::<u8>::new());

    let short = b"hello snappy";
    let comp_short = snappy_compress_simple(short);
    assert_eq!(snappy_decompress(&comp_short, short.len(), 1024)?, short);

    let mut mixed = Vec::new();
    for i in 0..500u32 {
        mixed.extend_from_slice(format!("record_{i:04}_repeat_repeat_").as_bytes());
    }
    let comp_mixed = snappy_compress_simple(&mixed);
    assert!(comp_mixed.len() < mixed.len() / 2);
    assert_eq!(
        snappy_decompress(&comp_mixed, mixed.len(), mixed.len())?,
        mixed
    );

    let big_lit: Vec<u8> = (0..70_000u32)
        .map(|i| (i.wrapping_mul(31) & 0xFF) as u8)
        .collect();
    let mut big_comp = Vec::new();
    encode_uvarint(big_lit.len() as u64, &mut big_comp);
    snappy_emit_literal(&big_lit, &mut big_comp);
    assert_eq!(
        snappy_decompress(&big_comp, big_lit.len(), 128 * 1024)?,
        big_lit
    );

    let mut rle = Vec::new();
    encode_uvarint(67, &mut rle);
    snappy_emit_literal(b"abc", &mut rle);
    rle.push(0x02 | (63 << 2));
    rle.extend_from_slice(&3u16.to_le_bytes());
    let dec_rle = snappy_decompress(&rle, 67, 1024)?;
    assert_eq!(dec_rle.len(), 67);
    assert!(dec_rle.starts_with(b"abcabcabc"));

    let mut copy4 = Vec::new();
    encode_uvarint(8, &mut copy4);
    snappy_emit_literal(b"WXYZ", &mut copy4);
    copy4.push(0x03 | (3 << 2));
    copy4.extend_from_slice(&4u32.to_le_bytes());
    assert_eq!(snappy_decompress(&copy4, 8, 1024)?, b"WXYZWXYZ");

    let valid_4k = vec![b'Z'; 4096];
    let comp_4k = snappy_compress_simple(&valid_4k);
    let cap_4k_err = snappy_decompress(&comp_4k, 4096, 1024)
        .err()
        .ok_or("Snappy DoS cap must reject payload exceeding max_output_bytes")?;
    assert!(
        cap_4k_err.to_string().contains("safety cap"),
        "{cap_4k_err}"
    );

    let mut bomb = Vec::new();
    encode_uvarint(2 * 1024 * 1024 * 1024, &mut bomb);
    let cap_err = snappy_decompress(&bomb, 2 * 1024 * 1024 * 1024, 1024 * 1024)
        .err()
        .ok_or("Snappy DoS cap must reject oversized declaration")?;
    assert!(cap_err.to_string().contains("safety cap"), "{cap_err}");

    assert!(snappy_decompress(&comp_short, short.len() + 1, 1024).is_err());
    assert!(snappy_decompress(&[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01], 0, 1024).is_err());

    let mut zero_off = Vec::new();
    encode_uvarint(8, &mut zero_off);
    snappy_emit_literal(b"abcd", &mut zero_off);
    zero_off.push(0x02 | (3 << 2));
    zero_off.extend_from_slice(&0u16.to_le_bytes());
    assert!(snappy_decompress(&zero_off, 8, 1024).is_err());

    let mut oob_off = Vec::new();
    encode_uvarint(8, &mut oob_off);
    snappy_emit_literal(b"abcd", &mut oob_off);
    oob_off.push(0x02 | (3 << 2));
    oob_off.extend_from_slice(&5u16.to_le_bytes());
    assert!(snappy_decompress(&oob_off, 8, 1024).is_err());

    let mut overflow_out = Vec::new();
    encode_uvarint(3, &mut overflow_out);
    snappy_emit_literal(b"abcd", &mut overflow_out);
    assert!(snappy_decompress(&overflow_out, 3, 1024).is_err());
    Ok(())
}

#[test]
fn delta_encodings_wrapping_trailing_widths_and_dos_bounds() -> Result<(), Box<dyn Error>> {
    let wrap_i32 = vec![i32::MIN, i32::MAX, i32::MIN, 0, -1, 1, 42];
    let enc_i32 = encode_delta_binary_packed_generic(
        &wrap_i32.iter().map(|&v| i64::from(v)).collect::<Vec<_>>(),
        128,
        4,
        true,
        true,
    );
    let (dec_i32, _) = decode_delta_binary_packed_i32(&enc_i32, wrap_i32.len())?;
    assert_eq!(dec_i32, wrap_i32);

    let wrap_i64 = vec![i64::MIN, i64::MAX, i64::MIN, 0, 1_000_000_000_000, -5];
    let enc_i64 = encode_delta_binary_packed_generic(&wrap_i64, 128, 4, false, true);
    let (dec_i64, _) = decode_delta_binary_packed_i64(&enc_i64, wrap_i64.len())?;
    assert_eq!(dec_i64, wrap_i64);

    let single = encode_delta_binary_packed_generic(&[999], 128, 4, false, false);
    assert_eq!(decode_delta_binary_packed_i64(&single, 1)?.0, vec![999]);

    let multi: Vec<i64> = (0..300).map(|i| (i * 17) - 500).collect();
    let enc_multi = encode_delta_binary_packed_generic(&multi, 128, 4, false, true);
    assert_eq!(
        decode_delta_binary_packed_i64(&enc_multi, multi.len())?.0,
        multi
    );

    let bad_nanos = encode_delta_binary_packed_generic(&[1_000_000_001], 128, 4, false, false);
    assert!(
        decode_delta_binary_packed_values(ColDecodeSpec::TimestampNanos, &bad_nanos, 1).is_err()
    );
    let ok_nanos = encode_delta_binary_packed_generic(&[1_000_000_000], 128, 4, false, false);
    assert_eq!(
        decode_delta_binary_packed_values(ColDecodeSpec::TimestampNanos, &ok_nanos, 1)?,
        vec![Payload::Timestamp(1_000_000)]
    );

    let dlba = encode_delta_length_byte_array(&[b"", b"hello", "aé🚀".as_bytes()]);
    assert_eq!(
        decode_delta_length_byte_array_values(ColDecodeSpec::Text, &dlba, 3)?,
        vec![
            Payload::Text(String::new()),
            Payload::Text("hello".into()),
            Payload::Text("aé🚀".into()),
        ]
    );
    let bad_utf8 = encode_delta_length_byte_array(&[&[0xFF, 0xFE]]);
    assert!(decode_delta_length_byte_array_values(ColDecodeSpec::Text, &bad_utf8, 1).is_err());

    let dba = encode_delta_byte_array(&[
        b"org/department/alpha",
        b"org/department/beta",
        b"org/finance/gamma",
    ]);
    assert_eq!(
        decode_delta_byte_array_values(ColDecodeSpec::Text, &dba, 3)?,
        vec![
            Payload::Text("org/department/alpha".into()),
            Payload::Text("org/department/beta".into()),
            Payload::Text("org/finance/gamma".into()),
        ]
    );

    let dec1 = 12345i64.to_be_bytes();
    let dec2 = 12399i64.to_be_bytes();
    let dba_dec = encode_delta_byte_array(&[&dec1, &dec2]);
    assert_eq!(
        decode_delta_byte_array_values(ColDecodeSpec::DecimalFixed(8, 2), &dba_dec, 2)?,
        vec![
            Payload::Decimal(12_345 * 10_000_000_000_000_000),
            Payload::Decimal(12_399 * 10_000_000_000_000_000),
        ]
    );

    let big_seed = vec![b'A'; 1_048_576];
    let mut bomb_prefixes = Vec::with_capacity(70);
    let mut bomb_suffixes: Vec<&[u8]> = Vec::with_capacity(70);
    bomb_prefixes.push(0i64);
    bomb_suffixes.push(&big_seed);
    for _ in 1..70 {
        bomb_prefixes.push(1_048_576i64);
        bomb_suffixes.push(b"");
    }
    let mut bomb_bytes = encode_delta_binary_packed_generic(&bomb_prefixes, 128, 4, true, false);
    bomb_bytes.extend_from_slice(&encode_delta_length_byte_array(&bomb_suffixes));
    let bomb_err = decode_delta_byte_array_values(ColDecodeSpec::Bytes, &bomb_bytes, 70)
        .err()
        .ok_or("DELTA_BYTE_ARRAY prefix amplification must trip cap")?;
    assert!(bomb_err.to_string().contains("safety cap"), "{bomb_err}");
    Ok(())
}

fn write_data_page_v2(
    buf: &mut Vec<u8>,
    num_values: i32,
    num_nulls: i32,
    def_levels: &[u8],
    values_raw: &[u8],
    encoding: Encoding,
    compress_snappy: bool,
) {
    let (val_payload, is_compressed) = if compress_snappy && !values_raw.is_empty() {
        (snappy_compress_simple(values_raw), true)
    } else {
        (values_raw.to_vec(), false)
    };
    let uncomp_sz = (def_levels.len() + values_raw.len()) as i32;
    let comp_sz = (def_levels.len() + val_payload.len()) as i32;
    let ph = PageHeader {
        page_type: PageType::DataPageV2,
        uncompressed_page_size: uncomp_sz,
        compressed_page_size: comp_sz,
        crc: None,
        data_page_header: None,
        dictionary_page_header: None,
        data_page_header_v2: Some(DataPageHeaderV2 {
            num_values,
            num_nulls,
            num_rows: num_values,
            encoding,
            definition_levels_byte_length: def_levels.len() as i32,
            repetition_levels_byte_length: 0,
            is_compressed: Some(is_compressed),
            statistics: None,
        }),
    };
    let mut w = CompactWriter::new();
    w.write_page_header(&ph);
    buf.extend_from_slice(&w.into_bytes());
    buf.extend_from_slice(def_levels);
    buf.extend_from_slice(&val_payload);
}

fn write_data_page_v1_snappy(
    buf: &mut Vec<u8>,
    num_values: i32,
    raw_page: &[u8],
    encoding: Encoding,
) {
    let comp = snappy_compress_simple(raw_page);
    let ph = PageHeader {
        page_type: PageType::DataPage,
        uncompressed_page_size: raw_page.len() as i32,
        compressed_page_size: comp.len() as i32,
        crc: None,
        data_page_header: Some(DataPageHeader {
            num_values,
            encoding,
            definition_level_encoding: Encoding::Rle,
            repetition_level_encoding: Encoding::Rle,
            statistics: None,
        }),
        dictionary_page_header: None,
        data_page_header_v2: None,
    };
    let mut w = CompactWriter::new();
    w.write_page_header(&ph);
    buf.extend_from_slice(&w.into_bytes());
    buf.extend_from_slice(&comp);
}

fn build_synthetic_snappy_delta_nested_parquet() -> Vec<u8> {
    let mut file = b"PAR1".to_vec();

    let id_vals = encode_delta_binary_packed_generic(&[10, 20, 30], 128, 4, false, true);
    let id_off = file.len() as i64;
    write_data_page_v1_snappy(&mut file, 3, &id_vals, Encoding::DeltaBinaryPacked);
    let id_len = file.len() as i64 - id_off;

    let nested_a_vals = encode_delta_binary_packed_generic(&[1, 2, 3], 128, 4, false, false);
    let nested_a_off = file.len() as i64;
    write_data_page_v2(
        &mut file,
        3,
        0,
        &[],
        &nested_a_vals,
        Encoding::DeltaBinaryPacked,
        true,
    );
    let nested_a_len = file.len() as i64 - nested_a_off;

    let nested_b_vals = encode_delta_byte_array(&[b"x", b"y", b"z"]);
    let nested_b_off = file.len() as i64;
    write_data_page_v2(
        &mut file,
        3,
        0,
        &[],
        &nested_b_vals,
        Encoding::DeltaByteArray,
        true,
    );
    let nested_b_len = file.len() as i64 - nested_b_off;

    let opt_defs = [0x06u8, 0x00u8];
    let opt_off = file.len() as i64;
    write_data_page_v2(
        &mut file,
        3,
        3,
        &opt_defs,
        &[],
        Encoding::DeltaLengthByteArray,
        true,
    );
    let opt_len = file.len() as i64 - opt_off;

    let lbl_vals = encode_delta_byte_array(&[b"team/alpha", b"team/beta", b"team/gamma"]);
    let lbl_off = file.len() as i64;
    write_data_page_v2(
        &mut file,
        3,
        0,
        &[],
        &lbl_vals,
        Encoding::DeltaByteArray,
        true,
    );
    let lbl_len = file.len() as i64 - lbl_off;

    let schema = vec![
        SchemaElement {
            name: "schema".into(),
            num_children: Some(4),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: Some(Repetition::Required),
            name: "id".into(),
            ..SchemaElement::default()
        },
        SchemaElement {
            repetition_type: Some(Repetition::Optional),
            name: "nested_extra".into(),
            num_children: Some(2),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: Some(Repetition::Required),
            name: "a".into(),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: Some(Repetition::Required),
            name: "b".into(),
            converted_type: Some(0),
            logical_type: Some(LogicalType::String),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: Some(Repetition::Optional),
            name: "all_null_note".into(),
            converted_type: Some(0),
            logical_type: Some(LogicalType::String),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: Some(Repetition::Required),
            name: "label".into(),
            converted_type: Some(0),
            logical_type: Some(LogicalType::String),
            ..SchemaElement::default()
        },
    ];
    let mk_chunk =
        |pt: PhysicalType, path: &[&str], enc: Encoding, off: i64, len: i64| ColumnChunk {
            file_path: None,
            file_offset: off,
            meta_data: Some(ColumnMetaData {
                physical_type: pt,
                encodings: vec![enc],
                path_in_schema: path.iter().map(|s| (*s).to_owned()).collect(),
                codec: CompressionCodec::Snappy,
                num_values: 3,
                total_uncompressed_size: len,
                total_compressed_size: len,
                key_value_metadata: vec![],
                data_page_offset: off,
                index_page_offset: None,
                dictionary_page_offset: None,
                statistics: None,
            }),
        };
    let meta = FileMetaData {
        version: 2,
        schema,
        num_rows: 3,
        row_groups: vec![RowGroup {
            columns: vec![
                mk_chunk(
                    PhysicalType::Int64,
                    &["id"],
                    Encoding::DeltaBinaryPacked,
                    id_off,
                    id_len,
                ),
                mk_chunk(
                    PhysicalType::Int64,
                    &["nested_extra", "a"],
                    Encoding::DeltaBinaryPacked,
                    nested_a_off,
                    nested_a_len,
                ),
                mk_chunk(
                    PhysicalType::ByteArray,
                    &["nested_extra", "b"],
                    Encoding::DeltaByteArray,
                    nested_b_off,
                    nested_b_len,
                ),
                mk_chunk(
                    PhysicalType::ByteArray,
                    &["all_null_note"],
                    Encoding::DeltaLengthByteArray,
                    opt_off,
                    opt_len,
                ),
                mk_chunk(
                    PhysicalType::ByteArray,
                    &["label"],
                    Encoding::DeltaByteArray,
                    lbl_off,
                    lbl_len,
                ),
            ],
            total_byte_size: file.len() as i64,
            num_rows: 3,
            file_offset: None,
            total_compressed_size: None,
            ordinal: Some(0),
        }],
        key_value_metadata: vec![],
        created_by: Some("dana-test".into()),
        has_type_defined_column_orders: false,
    };

    let mut fw = CompactWriter::new();
    fw.write_file_metadata(&meta);
    let footer = fw.into_bytes();
    let flen = footer.len() as u32;
    file.extend_from_slice(&footer);
    file.extend_from_slice(&flen.to_le_bytes());
    file.extend_from_slice(b"PAR1");
    file
}

#[test]
fn synthetic_snappy_delta_v2_and_nested_extra_subtree_parquet() -> Result<(), Box<dyn Error>> {
    let raw = build_synthetic_snappy_delta_nested_parquet();
    let trusted = Label {
        tags: vec![],
        trust: Trust::Trusted,
    };
    let mk_col = |name: &str, ty: ScalarTy| IrColumn {
        name: name.into(),
        raw: name.into(),
        ty,
        label: trusted.clone(),
        risk: Risk::Current,
        person: false,
        predicate: None,
    };
    let cols = vec![
        mk_col("id", ScalarTy::required(Base::Int)),
        mk_col("all_null_note", ScalarTy::optional(Base::Text)),
        mk_col("label", ScalarTy::required(Base::Text)),
    ];
    let fields: Vec<Field> = cols
        .iter()
        .map(|c| Field {
            name: c.name.clone(),
            ty: c.ty,
            label: c.label.clone(),
            grain: ColGrain {
                risk: c.risk,
                origins: vec![],
            },
            generation: Gen::Raw,
        })
        .collect();
    let ty = TableTy {
        fields: fields.clone(),
        membership: trusted.clone(),
        order: trusted.clone(),
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        outcome: trusted,
    };
    assert!(read_parquet_fields(&mut Cursor::new(&raw), &fields).is_err());

    let run = |bytes: &[u8],
               extra: ExtraColumns|
     -> Result<(Vec<ColumnBatch>, Vec<ColumnBatch>), String> {
        let src = Source {
            name: "s".into(),
            ty: SourceTy(
                Adapter::File("synth.parquet".into(), extra),
                ty.clone(),
                None,
            ),
            columns: cols.clone(),
            keys: vec![],
        };
        let mut ok_b = Vec::new();
        let mut bad_b = Vec::new();
        let mut on_ok = |b: ColumnBatch| {
            ok_b.push(b);
            Ok(())
        };
        let mut on_bad = |b: ColumnBatch| {
            bad_b.push(b);
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: true,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        stream_parquet_source(&mut Cursor::new(bytes), &src, None, &mut sinks)?;
        Ok((ok_b, bad_b))
    };

    let (ok_batches, bad_batches) = run(&raw, ExtraColumns::Ignore)?;
    assert!(bad_batches.is_empty());
    let rows = batches_to_rows(&ok_batches);
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0][0].1, Payload::Int(10));
    assert_eq!(rows[0][1].1, Payload::None);
    assert_eq!(rows[0][2].1, Payload::Text("team/alpha".into()));
    assert_eq!(rows[2][0].1, Payload::Int(30));
    assert_eq!(rows[2][2].1, Payload::Text("team/gamma".into()));

    let (ok_q, bad_q) = run(&raw, ExtraColumns::Quarantine)?;
    assert!(ok_q.is_empty());
    let q_rows = batches_to_rows(&bad_q);
    assert_eq!(q_rows.len(), 3);
    assert_eq!(q_rows[0][2].1, Payload::Text("shape".into()));

    let mut corrupt = raw;
    corrupt[10] ^= 0xFF;
    assert!(run(&corrupt, ExtraColumns::Quarantine).is_err());
    Ok(())
}
