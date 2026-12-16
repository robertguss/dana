#![forbid(unsafe_code)]

use crate::{make_col, make_file_source, plain_field};
use dana_core::ir::{Adapter, Base, ExtraColumns, Payload, Trust};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::reader::{parquet_bytes, stream_parquet_source};
use dana_exec::vm::batch::{ColumnBatch, batches_to_rows};
use parquet::basic::{
    Compression, Encoding, LogicalType, Repetition, TimeUnit, Type as PhysicalType,
};
use parquet::data_type::{ByteArray, ByteArrayType, DoubleType, Int32Type, Int64Type};
use parquet::file::properties::{WriterProperties, WriterVersion};
use parquet::file::writer::SerializedFileWriter;
use parquet::schema::types::{ColumnPath, Type as SchemaType};
use std::error::Error;
use std::sync::Arc;

pub(crate) fn build_synthetic_snappy_delta_nested_parquet() -> Result<Vec<u8>, Box<dyn Error>> {
    let nested_leaf = Arc::new(
        SchemaType::primitive_type_builder("leaf", PhysicalType::INT32)
            .with_repetition(Repetition::OPTIONAL)
            .build()?,
    );
    let nested_group = Arc::new(
        SchemaType::group_type_builder("extra_nested")
            .with_repetition(Repetition::OPTIONAL)
            .with_fields(vec![nested_leaf])
            .build()?,
    );
    let schema = Arc::new(
        SchemaType::group_type_builder("root")
            .with_fields(vec![
                Arc::new(
                    SchemaType::primitive_type_builder("id", PhysicalType::INT64)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::integer(64, true)))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("note", PhysicalType::BYTE_ARRAY)
                        .with_repetition(Repetition::OPTIONAL)
                        .with_logical_type(Some(LogicalType::String))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("label", PhysicalType::BYTE_ARRAY)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::String))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("score", PhysicalType::DOUBLE)
                        .with_repetition(Repetition::REQUIRED)
                        .build()?,
                ),
                nested_group,
            ])
            .build()?,
    );
    let props = Arc::new(
        WriterProperties::builder()
            .set_writer_version(WriterVersion::PARQUET_2_0)
            .set_compression(Compression::SNAPPY)
            .set_dictionary_enabled(false)
            .set_column_encoding(ColumnPath::from("id"), Encoding::DELTA_BINARY_PACKED)
            .set_column_encoding(ColumnPath::from("note"), Encoding::DELTA_LENGTH_BYTE_ARRAY)
            .set_column_encoding(ColumnPath::from("label"), Encoding::DELTA_BYTE_ARRAY)
            .set_column_encoding(ColumnPath::from("score"), Encoding::BYTE_STREAM_SPLIT)
            .build(),
    );
    let mut writer = SerializedFileWriter::new(Vec::new(), schema, props)?;
    let mut rg = writer.next_row_group()?;
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int64Type>()
            .write_batch(&[10, 20, 30], None, None)?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<ByteArrayType>().write_batch(
            &[ByteArray::from("alpha"), ByteArray::from("gamma")],
            Some(&[1, 0, 1]),
            None,
        )?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<ByteArrayType>().write_batch(
            &[
                ByteArray::from("prefix_001"),
                ByteArray::from("prefix_002"),
                ByteArray::from("prefix_003"),
            ],
            None,
            None,
        )?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<DoubleType>()
            .write_batch(&[1.25, 2.5, 3.75], None, None)?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int32Type>()
            .write_batch(&[7, 9], Some(&[2, 0, 2]), None)?;
        cw.close()?;
    }
    rg.close()?;
    Ok(writer.into_inner()?)
}

#[test]
fn synthetic_snappy_delta_v2_and_nested_extra_subtree_parquet() -> Result<(), Box<dyn Error>> {
    let bytes = build_synthetic_snappy_delta_nested_parquet()?;
    let cols = vec![
        make_col("id", "id", Base::Int, false),
        make_col("note", "note", Base::Text, true),
        make_col("label", "label", Base::Text, false),
        make_col("score", "score", Base::Float, false),
    ];

    let strict_src = make_file_source("strict", "syn.parquet", cols.clone(), vec![]);
    let mut dummy_ok = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut dummy_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut dummy_ok,
        on_bad: &mut dummy_bad,
    };
    assert!(stream_parquet_source(parquet_bytes(&bytes), &strict_src, None, &mut sinks).is_err());

    let mut ignore_src = make_file_source("ignore", "syn.parquet", cols, vec![]);
    ignore_src.ty.0 = Adapter::File("syn.parquet".into(), ExtraColumns::Ignore);
    let mut ok_batches = Vec::new();
    let mut bad_batches = Vec::new();
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        ok_batches.push(b);
        Ok(())
    };
    let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
        bad_batches.push(b);
        Ok(())
    };
    let mut sinks_ign = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    stream_parquet_source(parquet_bytes(&bytes), &ignore_src, None, &mut sinks_ign)?;
    assert!(bad_batches.is_empty());
    let rows = batches_to_rows(&ok_batches);
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0][0].1, Payload::Int(10));
    assert_eq!(rows[0][1].1, Payload::Text("alpha".into()));
    assert_eq!(rows[1][1].1, Payload::None);
    assert_eq!(rows[2][2].1, Payload::Text("prefix_003".into()));
    assert_eq!(rows[2][3].1, Payload::Float(3.75f64.to_bits()));
    Ok(())
}

#[test]
fn parquet_int_widths_uint64_overflow_and_naive_timestamps() -> Result<(), Box<dyn Error>> {
    let schema = Arc::new(
        SchemaType::group_type_builder("root")
            .with_fields(vec![
                Arc::new(
                    SchemaType::primitive_type_builder("i8c", PhysicalType::INT32)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::integer(8, true)))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("u32c", PhysicalType::INT32)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::integer(32, false)))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("u64c", PhysicalType::INT64)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::integer(64, false)))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("naive_us", PhysicalType::INT64)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::timestamp(false, TimeUnit::MICROS)))
                        .build()?,
                ),
                Arc::new(
                    SchemaType::primitive_type_builder("naive_ns", PhysicalType::INT64)
                        .with_repetition(Repetition::REQUIRED)
                        .with_logical_type(Some(LogicalType::timestamp(false, TimeUnit::NANOS)))
                        .build()?,
                ),
            ])
            .build()?,
    );
    let props = Arc::new(WriterProperties::builder().build());
    let mut writer = SerializedFileWriter::new(Vec::new(), schema, props)?;
    let mut rg = writer.next_row_group()?;
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int32Type>()
            .write_batch(&[-5, 12, 7], None, None)?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int32Type>()
            .write_batch(&[u32::MAX as i32, 42, 99], None, None)?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int64Type>()
            .write_batch(&[100, u64::MAX as i64, 200], None, None)?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int64Type>().write_batch(
            &[
                1_700_000_000_000_000,
                1_700_000_000_000_000,
                1_700_000_000_000_000,
            ],
            None,
            None,
        )?;
        cw.close()?;
    }
    if let Some(mut cw) = rg.next_column()? {
        cw.typed::<Int64Type>().write_batch(
            &[
                1_700_000_000_000_000_000,
                1_700_000_000_000_000_000,
                1_700_000_000_000_000_500,
            ],
            None,
            None,
        )?;
        cw.close()?;
    }
    rg.close()?;
    let bytes = writer.into_inner()?;

    let _ = plain_field("i8c", Base::Int, false, Trust::Trusted);
    let cols = vec![
        make_col("i8c", "i8c", Base::Int, false),
        make_col("u32c", "u32c", Base::Int, false),
        make_col("u64c", "u64c", Base::Int, false),
        make_col("naive_us", "naive_us", Base::Timestamp, false),
        make_col("naive_ns", "naive_ns", Base::Timestamp, false),
    ];
    let src = make_file_source("wide", "wide.parquet", cols, vec![]);
    let mut ok_batches = Vec::new();
    let mut bad_batches = Vec::new();
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        ok_batches.push(b);
        Ok(())
    };
    let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
        bad_batches.push(b);
        Ok(())
    };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    stream_parquet_source(parquet_bytes(&bytes), &src, None, &mut sinks)?;

    let ok_rows = batches_to_rows(&ok_batches);
    let bad_rows = batches_to_rows(&bad_batches);
    assert_eq!(ok_rows.len(), 1);
    assert_eq!(ok_rows[0][0].1, Payload::Int(-5));
    assert_eq!(ok_rows[0][1].1, Payload::Int(i64::from(u32::MAX)));
    assert_eq!(ok_rows[0][2].1, Payload::Int(100));
    assert_eq!(ok_rows[0][3].1, Payload::Timestamp(1_700_000_000_000_000));
    assert_eq!(ok_rows[0][4].1, Payload::Timestamp(1_700_000_000_000_000));
    assert_eq!(bad_rows.len(), 2);
    assert_eq!(bad_rows[0][1].1, Payload::Text("u64c".into()));
    assert_eq!(bad_rows[1][1].1, Payload::Text("naive_ns".into()));
    Ok(())
}
