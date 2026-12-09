#![forbid(unsafe_code)]

use crate::{make_col, make_file_source, parse_dec, plain_field};
use dana_core::ir::{Base, Field, Payload, ScalarTy, Trust};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::{read_parquet_batches, stream_parquet_source};
use dana_exec::formats::parquet::stats::RowGroupPred;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::vm::batch::{BatchBuilder, ColumnBatch, batches_to_rows};
use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;

pub(crate) fn has_pyarrow() -> bool {
    Command::new("python3")
        .args(["-c", "import pyarrow, pyarrow.parquet"])
        .output()
        .is_ok_and(|o| o.status.success())
}

pub(crate) fn verify_duckdb_parquet_interop(
    dir: &Path,
    fields: &[Field],
) -> Result<(), Box<dyn Error>> {
    for codec in ["UNCOMPRESSED", "GZIP", "ZSTD"] {
        let dana_p = dir.join(match codec {
            "UNCOMPRESSED" => "dana_Uncompressed.parquet",
            "GZIP" => "dana_Gzip.parquet",
            _ => "dana_Zstd.parquet",
        });
        let q = format!(
            "SELECT count(*), min(c_int), max(c_int), min(c_dec)::VARCHAR, max(c_txt), min(c_date)::VARCHAR FROM read_parquet('{}');",
            dana_p.to_str().ok_or("utf8")?
        );
        let out = Command::new("duckdb")
            .args(["-csv", "-noheader", "-c", &q])
            .output()?;
        assert!(
            out.status.success(),
            "duckdb failed reading {}: {:?}",
            dana_p.display(),
            out
        );
        let res = String::from_utf8(out.stdout)?.trim().to_owned();
        assert_eq!(res, "3,10,100,-12.345000000000000000,beta,1969-12-27");

        let duck_p = dir.join(format!("duck_{codec}.parquet"));
        let export_sql = format!(
            "COPY (SELECT 7::BIGINT AS c_int, 1.250000000000000000::DECIMAL(38,18) AS c_dec, 2.5::DOUBLE AS c_flt, true AS c_bool, 'hello' AS c_txt, '\\xDE\\xAD'::BLOB AS c_bin, DATE '2026-03-04' AS c_date, TIMESTAMPTZ '2026-03-04 05:06:07Z' AS c_ts, 123456::BIGINT AS c_dur UNION ALL SELECT 9::BIGINT, NULL::DECIMAL(38,18), NULL::DOUBLE, NULL::BOOLEAN, NULL::VARCHAR, NULL::BLOB, NULL::DATE, NULL::TIMESTAMPTZ, NULL::BIGINT) TO '{}' (FORMAT PARQUET, COMPRESSION '{codec}');",
            duck_p.to_str().ok_or("utf8")?
        );
        let exp = Command::new("duckdb").args(["-c", &export_sql]).output()?;
        assert!(exp.status.success(), "duckdb export failed: {:?}", exp);
        let mut rf = fs::File::open(&duck_p)?;
        let read_b = read_parquet_batches(&mut rf, fields, None)?;
        let rows = batches_to_rows(&read_b);
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0][0].1, Payload::Int(7));
        assert_eq!(rows[0][1].1, Payload::Decimal(parse_dec("1.25")?));
        assert_eq!(rows[0][2].1, Payload::Float(2.5f64.to_bits()));
        assert_eq!(rows[0][3].1, Payload::Bool(true));
        assert_eq!(rows[0][4].1, Payload::Text("hello".into()));
        assert_eq!(rows[0][5].1, Payload::Bytes(vec![0xDE, 0xAD]));
        assert!(matches!(rows[0][6].1, Payload::Date(_)));
        assert!(matches!(rows[0][7].1, Payload::Timestamp(_)));
        assert_eq!(rows[0][8].1, Payload::Duration(123_456));
        assert_eq!(rows[1][1].1, Payload::None);
    }

    let snappy_p = dir.join("duck_snappy.parquet");
    let snappy_sql = format!(
        "COPY (SELECT i::BIGINT AS c_int, (i * 0.25)::DECIMAL(18,2) AS c_dec, ('row_' || i::VARCHAR) AS c_txt, CASE WHEN i % 3 = 0 THEN NULL ELSE DATE '2026-01-01' + i::INTEGER END AS c_date FROM range(1, 200) t(i)) TO '{}' (FORMAT PARQUET, COMPRESSION 'SNAPPY', PARQUET_VERSION V2);",
        snappy_p.to_str().ok_or("utf8")?
    );
    let sp = Command::new("duckdb").args(["-c", &snappy_sql]).output()?;
    assert!(
        sp.status.success(),
        "duckdb snappy v2 export failed: {:?}",
        sp
    );
    let mut rf = fs::File::open(&snappy_p)?;
    let snappy_fields = vec![
        plain_field("c_int", Base::Int, false, Trust::Trusted),
        plain_field("c_dec", Base::Decimal, false, Trust::Trusted),
        plain_field("c_txt", Base::Text, false, Trust::Untrusted),
        plain_field("c_date", Base::Date, true, Trust::Trusted),
    ];
    let snappy_rows = batches_to_rows(&read_parquet_batches(&mut rf, &snappy_fields, None)?);
    assert_eq!(snappy_rows.len(), 199);
    assert_eq!(snappy_rows[0][0].1, Payload::Int(1));
    assert_eq!(snappy_rows[0][1].1, Payload::Decimal(parse_dec("0.25")?));
    assert_eq!(snappy_rows[0][2].1, Payload::Text("row_1".into()));
    assert_eq!(snappy_rows[2][3].1, Payload::None);
    assert_eq!(snappy_rows[198][0].1, Payload::Int(199));
    assert_eq!(snappy_rows[198][2].1, Payload::Text("row_199".into()));

    let brotli_p = dir.join("duck_brotli.parquet");
    let brotli_sql = format!(
        "COPY (SELECT 1::BIGINT AS x) TO '{}' (FORMAT PARQUET, COMPRESSION 'BROTLI');",
        brotli_p.to_str().ok_or("utf8")?
    );
    let bp = Command::new("duckdb").args(["-c", &brotli_sql]).output()?;
    assert!(bp.status.success());
    let mut brf = fs::File::open(&brotli_p)?;
    let x_fields = vec![plain_field("x", Base::Int, false, Trust::Trusted)];
    assert!(read_parquet_batches(&mut brf, &x_fields, None).is_err());

    let nested_p = dir.join("duck_nested.parquet");
    let nested_sql = format!(
        "COPY (SELECT 7::BIGINT AS id, {{'a': 1, 'b': 'x'}} AS s) TO '{}' (FORMAT PARQUET, COMPRESSION 'SNAPPY');",
        nested_p.to_str().ok_or("utf8")?
    );
    let np = Command::new("duckdb").args(["-c", &nested_sql]).output()?;
    assert!(np.status.success());
    let mut nrf = fs::File::open(&nested_p)?;
    let nested_fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("s", Base::Text, false, Trust::Untrusted),
    ];
    assert!(read_parquet_batches(&mut nrf, &nested_fields, None).is_err());
    let mut ignore_src = make_file_source(
        "nested_ignore",
        "duck_nested.parquet",
        vec![make_col("id", "id", Base::Int, false)],
        vec![vec!["id".into()]],
    );
    ignore_src.ty.0 = dana_core::ir::Adapter::File(
        "duck_nested.parquet".into(),
        dana_core::ir::ExtraColumns::Ignore,
    );
    let mut ok_nested = Vec::new();
    let mut on_ok_n = |b: ColumnBatch| -> Result<(), String> {
        ok_nested.push(b);
        Ok(())
    };
    let mut on_bad_n = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut sinks_n = StreamSinks {
        collect_ok: true,
        collect_bad: false,
        on_ok: &mut on_ok_n,
        on_bad: &mut on_bad_n,
    };
    let mut nrf2 = fs::File::open(&nested_p)?;
    stream_parquet_source(&mut nrf2, &ignore_src, None, &mut sinks_n)?;
    let nested_ok_rows = batches_to_rows(&ok_nested);
    assert_eq!(nested_ok_rows.len(), 1);
    assert_eq!(nested_ok_rows[0][0].1, Payload::Int(7));

    let dec64_p = dir.join("duck_dec64_stats.parquet");
    let dec64_sql = format!(
        "COPY (SELECT 1::INTEGER AS k, 25.50::DECIMAL(18,2) AS amt, 1.5::REAL AS flt) TO '{}' (FORMAT PARQUET, COMPRESSION 'ZSTD');",
        dec64_p.to_str().ok_or("utf8")?
    );
    let dp = Command::new("duckdb").args(["-c", &dec64_sql]).output()?;
    assert!(dp.status.success(), "duckdb dec64 export failed: {:?}", dp);
    let dec64_fields = vec![
        plain_field("k", Base::Int, false, Trust::Trusted),
        plain_field("amt", Base::Decimal, false, Trust::Trusted),
        plain_field("flt", Base::Float, false, Trust::Trusted),
    ];
    let pred_hit = dana_exec::formats::parquet::stats::RowGroupPred::And(
        Box::new(dana_exec::formats::parquet::stats::RowGroupPred::Ge(
            "amt".into(),
            Payload::Decimal(parse_dec("20.0")?),
        )),
        Box::new(dana_exec::formats::parquet::stats::RowGroupPred::And(
            Box::new(dana_exec::formats::parquet::stats::RowGroupPred::Eq(
                "k".into(),
                Payload::Int(1),
            )),
            Box::new(dana_exec::formats::parquet::stats::RowGroupPred::Ge(
                "flt".into(),
                Payload::Float(1.0f64.to_bits()),
            )),
        )),
    );
    let mut drf = fs::File::open(&dec64_p)?;
    let hit_rows = batches_to_rows(&read_parquet_batches(
        &mut drf,
        &dec64_fields,
        Some(&pred_hit),
    )?);
    assert_eq!(hit_rows.len(), 1);
    assert_eq!(hit_rows[0][1].1, Payload::Decimal(parse_dec("25.5")?));

    let pred_miss = dana_exec::formats::parquet::stats::RowGroupPred::Gt(
        "amt".into(),
        Payload::Decimal(parse_dec("30.0")?),
    );
    let mut drf2 = fs::File::open(&dec64_p)?;
    let miss_rows = batches_to_rows(&read_parquet_batches(
        &mut drf2,
        &dec64_fields,
        Some(&pred_miss),
    )?);
    assert!(miss_rows.is_empty());
    Ok(())
}

pub(crate) fn verify_pyarrow_parquet_interop(
    dir: &Path,
    fields: &[Field],
) -> Result<(), Box<dyn Error>> {
    let py_check = r#"
import sys, pyarrow.parquet as pq, pyarrow as pa
from decimal import Decimal
for name in ['dana_Uncompressed.parquet', 'dana_Gzip.parquet', 'dana_Zstd.parquet']:
    t = pq.read_table(sys.argv[1] + '/' + name)
    assert t.num_rows == 3
    assert t.column('c_int').to_pylist() == [10, 20, 100]
tbl = pa.table({
    'c_int': pa.array([7, 9], type=pa.int64()),
    'c_dec': pa.array([Decimal('1.25'), None], type=pa.decimal128(38, 18)),
    'c_flt': pa.array([2.5, None], type=pa.float64()),
    'c_bool': pa.array([True, None], type=pa.bool_()),
    'c_txt': pa.array(['hello', None], type=pa.string()),
    'c_bin': pa.array([b'\xde\xad', None], type=pa.binary()),
    'c_date': pa.array([20516, None], type=pa.date32()),
    'c_ts': pa.array([1772600767000000, None], type=pa.timestamp('us', tz='UTC')),
    'c_dur': pa.array([123456, None], type=pa.int64()),
})
for codec, fname in [('NONE', 'py_NONE.parquet'), ('GZIP', 'py_GZIP.parquet'), ('ZSTD', 'py_ZSTD.parquet'), ('SNAPPY', 'py_SNAPPY.parquet')]:
    pq.write_table(tbl, sys.argv[1] + '/' + fname, compression=codec)
delta_tbl = pa.table({
    'i32': pa.array([i * 3 - 50 for i in range(160)], type=pa.int32()),
    'i64': pa.array([10_000_000_000 + i * 7 for i in range(160)], type=pa.int64()),
    'd32': pa.array([20000 + i if i % 5 != 0 else None for i in range(160)], type=pa.date32()),
    'ts': pa.array([1772600767000000 + i * 1000 for i in range(160)], type=pa.timestamp('us', tz='UTC')),
    'dlba': pa.array([f'val_{i:03d}' if i % 7 != 0 else None for i in range(160)], type=pa.string()),
    'dba': pa.array([f'prefix_common_{i:04d}' for i in range(160)], type=pa.string()),
    'dec': pa.array([Decimal(f'{i}.25') for i in range(160)], type=pa.decimal128(18, 2)),
})
pq.write_table(
    delta_tbl,
    sys.argv[1] + '/py_delta_snappy_v2.parquet',
    compression='SNAPPY',
    data_page_version='2.0',
    use_dictionary=False,
    column_encoding={
        'i32': 'DELTA_BINARY_PACKED',
        'i64': 'DELTA_BINARY_PACKED',
        'd32': 'DELTA_BINARY_PACKED',
        'ts': 'DELTA_BINARY_PACKED',
        'dlba': 'DELTA_LENGTH_BYTE_ARRAY',
        'dba': 'DELTA_BYTE_ARRAY',
        'dec': 'DELTA_BYTE_ARRAY',
    },
)
pq.write_table(pa.table({'x': [1]}), sys.argv[1] + '/py_BROTLI.parquet', compression='BROTLI')
tbl_dec = pa.table({
    'k': pa.array([1], type=pa.int32()),
    'amt': pa.array([Decimal('25.50')], type=pa.decimal128(18, 2)),
    'flt': pa.array([1.5], type=pa.float32()),
})
pq.write_table(tbl_dec, sys.argv[1] + '/py_dec_stats.parquet', compression='ZSTD')
"#;
    let st = Command::new("python3")
        .args(["-c", py_check, dir.to_str().ok_or("utf8")?])
        .output()?;
    assert!(st.status.success(), "pyarrow failed: {:?}", st);
    for fname in [
        "py_NONE.parquet",
        "py_GZIP.parquet",
        "py_ZSTD.parquet",
        "py_SNAPPY.parquet",
    ] {
        let mut rf = fs::File::open(dir.join(fname))?;
        let read_b = read_parquet_batches(&mut rf, fields, None)?;
        let rows = batches_to_rows(&read_b);
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0][0].1, Payload::Int(7));
        assert_eq!(rows[0][1].1, Payload::Decimal(parse_dec("1.25")?));
        assert_eq!(rows[0][2].1, Payload::Float(2.5f64.to_bits()));
        assert_eq!(rows[0][3].1, Payload::Bool(true));
        assert_eq!(rows[0][4].1, Payload::Text("hello".into()));
        assert_eq!(rows[0][5].1, Payload::Bytes(vec![0xDE, 0xAD]));
        assert_eq!(rows[0][6].1, Payload::Date(20_516));
        assert_eq!(rows[0][7].1, Payload::Timestamp(1_772_600_767_000_000));
        assert_eq!(rows[0][8].1, Payload::Duration(123_456));
    }
    let delta_fields = vec![
        plain_field("i32", Base::Int, false, Trust::Trusted),
        plain_field("i64", Base::Int, false, Trust::Trusted),
        plain_field("d32", Base::Date, true, Trust::Trusted),
        plain_field("ts", Base::Timestamp, false, Trust::Trusted),
        plain_field("dlba", Base::Text, true, Trust::Untrusted),
        plain_field("dba", Base::Text, false, Trust::Untrusted),
        plain_field("dec", Base::Decimal, false, Trust::Trusted),
    ];
    let mut drf_delta = fs::File::open(dir.join("py_delta_snappy_v2.parquet"))?;
    let delta_rows = batches_to_rows(&read_parquet_batches(&mut drf_delta, &delta_fields, None)?);
    assert_eq!(delta_rows.len(), 160);
    assert_eq!(delta_rows[0][0].1, Payload::Int(-50));
    assert_eq!(delta_rows[0][1].1, Payload::Int(10_000_000_000));
    assert_eq!(delta_rows[0][2].1, Payload::None);
    assert_eq!(delta_rows[1][2].1, Payload::Date(20_001));
    assert_eq!(
        delta_rows[0][3].1,
        Payload::Timestamp(1_772_600_767_000_000)
    );
    assert_eq!(delta_rows[0][4].1, Payload::None);
    assert_eq!(delta_rows[1][4].1, Payload::Text("val_001".into()));
    assert_eq!(
        delta_rows[159][5].1,
        Payload::Text("prefix_common_0159".into())
    );
    assert_eq!(delta_rows[159][6].1, Payload::Decimal(parse_dec("159.25")?));

    let mut brf = fs::File::open(dir.join("py_BROTLI.parquet"))?;
    let x_fields = vec![plain_field("x", Base::Int, false, Trust::Trusted)];
    assert!(read_parquet_batches(&mut brf, &x_fields, None).is_err());

    let dec_fields = vec![
        plain_field("k", Base::Int, false, Trust::Trusted),
        plain_field("amt", Base::Decimal, false, Trust::Trusted),
        plain_field("flt", Base::Float, false, Trust::Trusted),
    ];
    let pred_hit = RowGroupPred::Ge("amt".into(), Payload::Decimal(parse_dec("20.0")?));
    let mut drf = fs::File::open(dir.join("py_dec_stats.parquet"))?;
    let hit_rows = batches_to_rows(&read_parquet_batches(
        &mut drf,
        &dec_fields,
        Some(&pred_hit),
    )?);
    assert_eq!(hit_rows.len(), 1);
    assert_eq!(hit_rows[0][1].1, Payload::Decimal(parse_dec("25.5")?));

    let pred_miss = RowGroupPred::Gt("amt".into(), Payload::Decimal(parse_dec("30.0")?));
    let mut drf2 = fs::File::open(dir.join("py_dec_stats.parquet"))?;
    let miss_rows = batches_to_rows(&read_parquet_batches(
        &mut drf2,
        &dec_fields,
        Some(&pred_miss),
    )?);
    assert!(miss_rows.is_empty());
    Ok(())
}

pub(crate) fn verify_parquet_all_null_ne_and_projected_quarantine(
    dir: &Path,
) -> Result<(), Box<dyn Error>> {
    let file_fields = vec![
        plain_field("id", Base::Int, true, Trust::Trusted),
        plain_field("req_txt", Base::Text, true, Trust::Untrusted),
    ];
    let tys: Vec<ScalarTy> = file_fields.iter().map(|f| f.ty).collect();

    let mut rg1 = BatchBuilder::new(tys.clone(), 4);
    rg1.push_payloads(&[Payload::Int(1), Payload::None]);
    rg1.push_payloads(&[Payload::None, Payload::Text("bad_id".into())]);
    let b_rg1 = rg1.flush().ok_or("missing rg1")?;

    let mut rg2 = BatchBuilder::new(tys, 4);
    rg2.push_payloads(&[Payload::Int(2), Payload::Text("keep".into())]);
    let b_rg2 = rg2.flush().ok_or("missing rg2")?;

    let path = dir.join("all_null_and_quarantine.parquet");
    {
        let f = fs::File::create(&path)?;
        let mut pw = ParquetWriter::new(f, file_fields.clone(), ParquetCompression::Zstd)?;
        pw.write_batch(&b_rg1)?;
        pw.flush_row_group()?;
        pw.write_batch(&b_rg2)?;
        pw.finish()?;
    }

    let mut rf = fs::File::open(&path)?;
    let ne_pred = RowGroupPred::Ne("req_txt".into(), Payload::Text("keep".into()));
    let ne_batches = read_parquet_batches(&mut rf, &file_fields, Some(&ne_pred))?;
    let ne_rows = batches_to_rows(&ne_batches);
    assert_eq!(ne_rows.len(), 2);
    assert_eq!(ne_rows[0][0].1, Payload::Int(1));
    assert_eq!(ne_rows[1][0].1, Payload::None);

    let strict_src = make_file_source(
        "strict_p",
        "strict.parquet",
        vec![
            make_col("id", "id", Base::Int, false),
            make_col("req_txt", "req_txt", Base::Text, false),
        ],
        vec![vec!["id".into()]],
    );
    let mut ok_proj = Vec::new();
    let mut noop_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        ok_proj.push(b);
        Ok(())
    };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: false,
        on_ok: &mut on_ok,
        on_bad: &mut noop_bad,
    };
    let mut rf2 = fs::File::open(&path)?;
    stream_parquet_source(&mut rf2, &strict_src, Some(&[0]), &mut sinks)?;
    let ok_rows = batches_to_rows(&ok_proj);
    assert_eq!(ok_rows.len(), 1);
    assert_eq!(ok_rows[0].len(), 1);
    assert_eq!(ok_rows[0][0].1, Payload::Int(2));
    Ok(())
}

#[test]
fn parquet_projection_rejects_unprojected_nan_value() -> Result<(), Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("dana-parq-nan-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    let fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("score", Base::Float, false, Trust::Trusted),
    ];
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();
    let sentinel_bits: u64 = 0x3ff2_3456_789a_bcde;
    let mut bb = BatchBuilder::new(tys, 4);
    bb.push_payloads(&[Payload::Int(1), Payload::Float(sentinel_bits)]);
    bb.push_payloads(&[Payload::Int(2), Payload::Float(2.0f64.to_bits())]);
    let batch = bb.flush().ok_or("missing batch")?;

    let path = dir.join("unprojected_nan.parquet");
    {
        let f = fs::File::create(&path)?;
        let mut pw = ParquetWriter::new(f, fields, ParquetCompression::Uncompressed)?;
        pw.write_batch(&batch)?;
        pw.finish()?;
    }

    let mut raw = fs::read(&path)?;
    let needle = sentinel_bits.to_le_bytes();
    let pos = raw
        .windows(8)
        .position(|w| w == needle)
        .ok_or("sentinel float bytes not found in uncompressed parquet")?;
    raw[pos..pos + 8].copy_from_slice(&f64::NAN.to_bits().to_le_bytes());
    fs::write(&path, &raw)?;

    let src = make_file_source(
        "nan_src",
        "unprojected_nan.parquet",
        vec![
            make_col("id", "id", Base::Int, false),
            make_col("score", "score", Base::Float, false),
        ],
        vec![vec!["id".into()]],
    );
    let mut ok_proj = Vec::new();
    let mut bad_proj = Vec::new();
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        ok_proj.push(b);
        Ok(())
    };
    let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
        bad_proj.push(b);
        Ok(())
    };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    let mut rf = fs::File::open(&path)?;
    let err = stream_parquet_source(&mut rf, &src, Some(&[0]), &mut sinks)
        .err()
        .ok_or("unprojected NaN in Parquet Float column must fail")?;
    assert!(err.contains("score"), "unexpected error: {err}");
    assert!(err.contains("non-finite"), "unexpected error: {err}");
    assert!(ok_proj.is_empty());
    assert!(bad_proj.is_empty());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
