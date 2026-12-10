#![forbid(unsafe_code)]

use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Risk, ScalarTy, Trust};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::delta::decode_delta_binary_packed_i64;
use dana_exec::formats::parquet::reader::read_parquet_batches;
use dana_exec::formats::parquet::rle::{decode_rle_hybrid, encode_rle_hybrid};
use dana_exec::formats::parquet::thrift::{
    ColumnChunk, ColumnMetaData, CompactReader, CompactWriter, CompressionCodec, DataPageHeader,
    DataPageHeaderV2, DictionaryPageHeader, Encoding, FileMetaData, LogicalType, PageHeader,
    PageType, PhysicalType, Repetition, RowGroup, SchemaElement,
};
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dana_r2_pq_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_field(name: &str, ty: ScalarTy) -> Field {
    Field {
        name: name.to_owned(),
        ty,
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    }
}

fn finish_parquet(mut body: Vec<u8>, meta: &FileMetaData) -> Vec<u8> {
    let mut fw = CompactWriter::new();
    fw.write_file_metadata(meta);
    let footer = fw.into_bytes();
    body.extend_from_slice(&footer);
    body.extend_from_slice(&(footer.len() as u32).to_le_bytes());
    body.extend_from_slice(b"PAR1");
    body
}

#[test]
fn c5_parquet_root_children_i32_max_rejected_without_oom() -> Result<(), Box<dyn Error>> {
    let meta = FileMetaData {
        version: 1,
        schema: vec![
            SchemaElement {
                physical_type: None,
                type_length: None,
                repetition_type: None,
                name: "root".into(),
                num_children: Some(i32::MAX),
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::Int64),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "id".into(),
                num_children: None,
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
        ],
        num_rows: 0,
        row_groups: vec![],
        key_value_metadata: vec![],
        created_by: None,
        has_type_defined_column_orders: false,
    };
    let bytes = finish_parquet(b"PAR1".to_vec(), &meta);
    let field = make_field("id", ScalarTy::required(Base::Int));
    let mut cur = Cursor::new(bytes);
    let err = read_parquet_batches(&mut cur, &[field], None)
        .err()
        .ok_or("root.num_children = i32::MAX must be rejected")?;
    assert!(err.contains("root schema children"), "{err}");
    Ok(())
}

#[test]
fn c5_parquet_rle_dictionary_expansion_byte_cap_rejected() -> Result<(), Box<dyn Error>> {
    let mut buf = b"PAR1".to_vec();
    let dict_off = buf.len() as i64;
    let one_mib_str = vec![b'A'; 1024 * 1024];
    let mut dict_body = Vec::with_capacity(4 + one_mib_str.len());
    dict_body.extend_from_slice(&(one_mib_str.len() as u32).to_le_bytes());
    dict_body.extend_from_slice(&one_mib_str);
    let dict_hdr = PageHeader {
        page_type: PageType::DictionaryPage,
        uncompressed_page_size: dict_body.len() as i32,
        compressed_page_size: dict_body.len() as i32,
        crc: None,
        data_page_header: None,
        dictionary_page_header: Some(DictionaryPageHeader {
            num_values: 1,
            encoding: Encoding::Plain,
            is_sorted: None,
        }),
        data_page_header_v2: None,
    };
    let mut cw = CompactWriter::new();
    cw.write_page_header(&dict_hdr);
    buf.extend_from_slice(&cw.into_bytes());
    buf.extend_from_slice(&dict_body);

    let data_off = buf.len() as i64;
    let rows = 100usize;
    let mut rle_body = vec![0u8];
    encode_rle_hybrid(&vec![0u32; rows], 0, &mut rle_body)?;
    let data_hdr = PageHeader {
        page_type: PageType::DataPage,
        uncompressed_page_size: rle_body.len() as i32,
        compressed_page_size: rle_body.len() as i32,
        crc: None,
        data_page_header: Some(DataPageHeader {
            num_values: rows as i32,
            encoding: Encoding::RleDictionary,
            definition_level_encoding: Encoding::Rle,
            repetition_level_encoding: Encoding::Rle,
            statistics: None,
        }),
        dictionary_page_header: None,
        data_page_header_v2: None,
    };
    let mut dw = CompactWriter::new();
    dw.write_page_header(&data_hdr);
    buf.extend_from_slice(&dw.into_bytes());
    buf.extend_from_slice(&rle_body);
    let col_len = buf.len() as i64 - dict_off;

    let meta = FileMetaData {
        version: 1,
        schema: vec![
            SchemaElement {
                physical_type: None,
                type_length: None,
                repetition_type: None,
                name: "root".into(),
                num_children: Some(1),
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::ByteArray),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "s".into(),
                num_children: None,
                converted_type: Some(0),
                scale: None,
                precision: None,
                field_id: None,
                logical_type: Some(LogicalType::String),
            },
        ],
        num_rows: rows as i64,
        row_groups: vec![RowGroup {
            columns: vec![ColumnChunk {
                file_path: None,
                file_offset: dict_off,
                meta_data: Some(ColumnMetaData {
                    physical_type: PhysicalType::ByteArray,
                    encodings: vec![Encoding::Plain, Encoding::RleDictionary],
                    path_in_schema: vec!["s".into()],
                    codec: CompressionCodec::Uncompressed,
                    num_values: rows as i64,
                    total_uncompressed_size: col_len,
                    total_compressed_size: col_len,
                    key_value_metadata: vec![],
                    data_page_offset: data_off,
                    index_page_offset: None,
                    dictionary_page_offset: Some(dict_off),
                    statistics: None,
                }),
            }],
            total_byte_size: col_len,
            num_rows: rows as i64,
            file_offset: Some(dict_off),
            total_compressed_size: Some(col_len),
            ordinal: Some(0),
        }],
        key_value_metadata: vec![],
        created_by: None,
        has_type_defined_column_orders: false,
    };
    let bytes = finish_parquet(buf, &meta);
    let field = make_field("s", ScalarTy::required(Base::Text));
    let mut cur = Cursor::new(bytes);
    let err = read_parquet_batches(&mut cur, &[field], None)
        .err()
        .ok_or("100 MiB RleDictionary expansion must be rejected")?;
    assert!(err.contains("safety cap"), "{err}");
    Ok(())
}

#[test]
fn c5_parquet_page_num_values_cap_and_varint_overflow_rejected() -> Result<(), Box<dyn Error>> {
    let mut buf = b"PAR1".to_vec();
    let col_off = buf.len() as i64;
    let huge_vals = 3_000_000i32;
    let ph = PageHeader {
        page_type: PageType::DataPage,
        uncompressed_page_size: 4,
        compressed_page_size: 4,
        crc: None,
        data_page_header: Some(DataPageHeader {
            num_values: huge_vals,
            encoding: Encoding::Rle,
            definition_level_encoding: Encoding::Rle,
            repetition_level_encoding: Encoding::Rle,
            statistics: None,
        }),
        dictionary_page_header: None,
        data_page_header_v2: None,
    };
    let mut cw = CompactWriter::new();
    cw.write_page_header(&ph);
    buf.extend_from_slice(&cw.into_bytes());
    buf.extend_from_slice(&[0, 0, 0, 0]);
    let col_len = buf.len() as i64 - col_off;
    let meta = FileMetaData {
        version: 1,
        schema: vec![
            SchemaElement {
                physical_type: None,
                type_length: None,
                repetition_type: None,
                name: "root".into(),
                num_children: Some(1),
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::Boolean),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "b".into(),
                num_children: None,
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
        ],
        num_rows: i64::from(huge_vals),
        row_groups: vec![RowGroup {
            columns: vec![ColumnChunk {
                file_path: None,
                file_offset: col_off,
                meta_data: Some(ColumnMetaData {
                    physical_type: PhysicalType::Boolean,
                    encodings: vec![Encoding::Rle],
                    path_in_schema: vec!["b".into()],
                    codec: CompressionCodec::Uncompressed,
                    num_values: i64::from(huge_vals),
                    total_uncompressed_size: col_len,
                    total_compressed_size: col_len,
                    key_value_metadata: vec![],
                    data_page_offset: col_off,
                    index_page_offset: None,
                    dictionary_page_offset: None,
                    statistics: None,
                }),
            }],
            total_byte_size: col_len,
            num_rows: i64::from(huge_vals),
            file_offset: Some(col_off),
            total_compressed_size: Some(col_len),
            ordinal: Some(0),
        }],
        key_value_metadata: vec![],
        created_by: None,
        has_type_defined_column_orders: false,
    };
    let bytes = finish_parquet(buf, &meta);
    let field = make_field("b", ScalarTy::required(Base::Bool));
    let mut cur = Cursor::new(bytes);
    let err = read_parquet_batches(&mut cur, &[field], None)
        .err()
        .ok_or("page num_values > MAX_PAGE_VALUES must be rejected")?;
    assert!(err.contains("safety cap"), "{err}");

    assert!(decode_rle_hybrid(&[], 0, 3_000_000).is_err());
    assert!(decode_delta_binary_packed_i64(&[], 3_000_000).is_err());

    let tenth_byte_overflow = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
    let rle_err = decode_rle_hybrid(&tenth_byte_overflow, 1, 1)
        .err()
        .ok_or("10th-byte RLE uvarint overflow must fail")?;
    assert!(rle_err.to_string().contains("overflow"), "{rle_err}");

    let mut thrift_buf = vec![0x16];
    thrift_buf.extend_from_slice(&tenth_byte_overflow);
    thrift_buf.push(0x00);
    let mut cr = CompactReader::new(&thrift_buf);
    let thrift_err = cr
        .read_file_metadata()
        .err()
        .ok_or("10th-byte thrift uvarint overflow must fail")?;
    assert!(thrift_err.to_string().contains("overflow"), "{thrift_err}");
    Ok(())
}

#[test]
fn l3_parquet_data_page_v2_num_rows_and_num_nulls_validated() -> Result<(), Box<dyn Error>> {
    for (num_rows, num_nulls, expect_substr) in [
        (99, 0, "num_rows"),
        (2, 1, "num_nulls"),
    ] {
        let mut buf = b"PAR1".to_vec();
        let col_off = buf.len() as i64;
        let mut raw = Vec::new();
        raw.extend_from_slice(&1i64.to_le_bytes());
        raw.extend_from_slice(&2i64.to_le_bytes());
        let ph = PageHeader {
            page_type: PageType::DataPageV2,
            uncompressed_page_size: raw.len() as i32,
            compressed_page_size: raw.len() as i32,
            crc: None,
            data_page_header: None,
            dictionary_page_header: None,
            data_page_header_v2: Some(DataPageHeaderV2 {
                num_values: 2,
                num_nulls,
                num_rows,
                encoding: Encoding::Plain,
                definition_levels_byte_length: 0,
                repetition_levels_byte_length: 0,
                is_compressed: Some(false),
                statistics: None,
            }),
        };
        let mut cw = CompactWriter::new();
        cw.write_page_header(&ph);
        buf.extend_from_slice(&cw.into_bytes());
        buf.extend_from_slice(&raw);
        let col_len = buf.len() as i64 - col_off;
        let meta = FileMetaData {
            version: 1,
            schema: vec![
                SchemaElement {
                    physical_type: None,
                    type_length: None,
                    repetition_type: None,
                    name: "root".into(),
                    num_children: Some(1),
                    converted_type: None,
                    scale: None,
                    precision: None,
                    field_id: None,
                    logical_type: None,
                },
                SchemaElement {
                    physical_type: Some(PhysicalType::Int64),
                    type_length: None,
                    repetition_type: Some(Repetition::Required),
                    name: "id".into(),
                    num_children: None,
                    converted_type: None,
                    scale: None,
                    precision: None,
                    field_id: None,
                    logical_type: None,
                },
            ],
            num_rows: 2,
            row_groups: vec![RowGroup {
                columns: vec![ColumnChunk {
                    file_path: None,
                    file_offset: col_off,
                    meta_data: Some(ColumnMetaData {
                        physical_type: PhysicalType::Int64,
                        encodings: vec![Encoding::Plain],
                        path_in_schema: vec!["id".into()],
                        codec: CompressionCodec::Uncompressed,
                        num_values: 2,
                        total_uncompressed_size: col_len,
                        total_compressed_size: col_len,
                        key_value_metadata: vec![],
                        data_page_offset: col_off,
                        index_page_offset: None,
                        dictionary_page_offset: None,
                        statistics: None,
                    }),
                }],
                total_byte_size: col_len,
                num_rows: 2,
                file_offset: Some(col_off),
                total_compressed_size: Some(col_len),
                ordinal: Some(0),
            }],
            key_value_metadata: vec![],
            created_by: None,
            has_type_defined_column_orders: false,
        };
        let bytes = finish_parquet(buf, &meta);
        let field = make_field("id", ScalarTy::required(Base::Int));
        let mut cur = Cursor::new(bytes);
        let err = read_parquet_batches(&mut cur, &[field], None)
            .err()
            .ok_or("mismatched DataPageV2 header must fail")?;
        assert!(err.contains(expect_substr), "{err}");
    }
    Ok(())
}

#[test]
fn m1_parquet_extra_columns_quarantine_with_nan_quarantines_as_shape()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("m1_extra_nan")?;
    let mut buf = b"PAR1".to_vec();
    let mut write_plain = |raw: &[u8]| -> (i64, i64) {
        let start = buf.len() as i64;
        let ph = PageHeader {
            page_type: PageType::DataPage,
            uncompressed_page_size: raw.len() as i32,
            compressed_page_size: raw.len() as i32,
            crc: None,
            data_page_header: Some(DataPageHeader {
                num_values: 2,
                encoding: Encoding::Plain,
                definition_level_encoding: Encoding::Rle,
                repetition_level_encoding: Encoding::Rle,
                statistics: None,
            }),
            dictionary_page_header: None,
            data_page_header_v2: None,
        };
        let mut cw = CompactWriter::new();
        cw.write_page_header(&ph);
        buf.extend_from_slice(&cw.into_bytes());
        buf.extend_from_slice(raw);
        (start, buf.len() as i64 - start)
    };
    let mut ids = Vec::new();
    ids.extend_from_slice(&1i64.to_le_bytes());
    ids.extend_from_slice(&2i64.to_le_bytes());
    let mut scores = Vec::new();
    scores.extend_from_slice(&f64::NAN.to_bits().to_le_bytes());
    scores.extend_from_slice(&2.5f64.to_bits().to_le_bytes());
    let (c0_off, c0_len) = write_plain(&ids);
    let (c1_off, c1_len) = write_plain(&scores);
    let (c2_off, c2_len) = write_plain(&ids);
    let total_sz = c0_len + c1_len + c2_len;
    let meta = FileMetaData {
        version: 1,
        schema: vec![
            SchemaElement {
                physical_type: None,
                type_length: None,
                repetition_type: None,
                name: "root".into(),
                num_children: Some(3),
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::Int64),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "id".into(),
                num_children: None,
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::Double),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "score".into(),
                num_children: None,
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
            SchemaElement {
                physical_type: Some(PhysicalType::Int64),
                type_length: None,
                repetition_type: Some(Repetition::Required),
                name: "rogue".into(),
                num_children: None,
                converted_type: None,
                scale: None,
                precision: None,
                field_id: None,
                logical_type: None,
            },
        ],
        num_rows: 2,
        row_groups: vec![RowGroup {
            columns: vec![
                ColumnChunk {
                    file_path: None,
                    file_offset: c0_off,
                    meta_data: Some(ColumnMetaData {
                        physical_type: PhysicalType::Int64,
                        encodings: vec![Encoding::Plain],
                        path_in_schema: vec!["id".into()],
                        codec: CompressionCodec::Uncompressed,
                        num_values: 2,
                        total_uncompressed_size: c0_len,
                        total_compressed_size: c0_len,
                        key_value_metadata: vec![],
                        data_page_offset: c0_off,
                        index_page_offset: None,
                        dictionary_page_offset: None,
                        statistics: None,
                    }),
                },
                ColumnChunk {
                    file_path: None,
                    file_offset: c1_off,
                    meta_data: Some(ColumnMetaData {
                        physical_type: PhysicalType::Double,
                        encodings: vec![Encoding::Plain],
                        path_in_schema: vec!["score".into()],
                        codec: CompressionCodec::Uncompressed,
                        num_values: 2,
                        total_uncompressed_size: c1_len,
                        total_compressed_size: c1_len,
                        key_value_metadata: vec![],
                        data_page_offset: c1_off,
                        index_page_offset: None,
                        dictionary_page_offset: None,
                        statistics: None,
                    }),
                },
                ColumnChunk {
                    file_path: None,
                    file_offset: c2_off,
                    meta_data: Some(ColumnMetaData {
                        physical_type: PhysicalType::Int64,
                        encodings: vec![Encoding::Plain],
                        path_in_schema: vec!["rogue".into()],
                        codec: CompressionCodec::Uncompressed,
                        num_values: 2,
                        total_uncompressed_size: c2_len,
                        total_compressed_size: c2_len,
                        key_value_metadata: vec![],
                        data_page_offset: c2_off,
                        index_page_offset: None,
                        dictionary_page_offset: None,
                        statistics: None,
                    }),
                },
            ],
            total_byte_size: total_sz,
            num_rows: 2,
            file_offset: Some(c0_off),
            total_compressed_size: Some(total_sz),
            ordinal: Some(0),
        }],
        key_value_metadata: vec![],
        created_by: None,
        has_type_defined_column_orders: false,
    };
    fs::write(dir.0.join("extra_nan.parquet"), finish_parquet(buf, &meta))?;

    let lock = parse_lock(
        br#"file "extra_nan.parquet" {
  row []
  order []
  id: bigint []
  score: double []
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "extra_nan.parquet" []"#)?;
    let job = dir.0.join("q.dana");
    fs::write(
        &job,
        r#"schema Row { id: Int score: Float }
source s = file("extra_nan.parquet", extra_columns: quarantine) as Row
sink bad_out = stdout from s.bad
"#,
    )?;
    let out = run_with_config_opts(
        &RunConfig {
            file: job,
            policy,
            lock: Some(lock),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )?;
    assert!(out.contains("1,\"\",shape"), "{out}");
    assert!(out.contains("2,\"\",shape"), "{out}");
    Ok(())
}
