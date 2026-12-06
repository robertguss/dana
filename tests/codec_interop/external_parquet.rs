#![forbid(unsafe_code)]

use crate::{parse_dec, plain_field};
use dana::formats::parquet::reader::read_parquet_batches;
use dana::ir::{Base, Field, Payload, Trust};
use dana::vm::batch::batches_to_rows;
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
        "COPY (SELECT 1::BIGINT AS x) TO '{}' (FORMAT PARQUET, COMPRESSION 'SNAPPY');",
        snappy_p.to_str().ok_or("utf8")?
    );
    let sp = Command::new("duckdb").args(["-c", &snappy_sql]).output()?;
    assert!(sp.status.success());
    let mut rf = fs::File::open(&snappy_p)?;
    let x_fields = vec![plain_field("x", Base::Int, false, Trust::Trusted)];
    assert!(read_parquet_batches(&mut rf, &x_fields, None).is_err());

    let nested_p = dir.join("duck_nested.parquet");
    let nested_sql = format!(
        "COPY (SELECT {{'a': 1}} AS s) TO '{}' (FORMAT PARQUET);",
        nested_p.to_str().ok_or("utf8")?
    );
    let np = Command::new("duckdb").args(["-c", &nested_sql]).output()?;
    assert!(np.status.success());
    let mut nrf = fs::File::open(&nested_p)?;
    let nested_fields = vec![plain_field("s", Base::Text, false, Trust::Untrusted)];
    assert!(read_parquet_batches(&mut nrf, &nested_fields, None).is_err());
    Ok(())
}

pub(crate) fn verify_pyarrow_parquet_interop(
    dir: &Path,
    fields: &[Field],
) -> Result<(), Box<dyn Error>> {
    let py_check = r#"
import sys, pyarrow.parquet as pq, pyarrow as pa
for name in ['dana_Uncompressed.parquet', 'dana_Gzip.parquet', 'dana_Zstd.parquet']:
    t = pq.read_table(sys.argv[1] + '/' + name)
    assert t.num_rows == 3
    assert t.column('c_int').to_pylist() == [10, 20, 100]
tbl = pa.table({
    'c_int': pa.array([7, 9], type=pa.int64()),
    'c_dec': pa.array([1250000000000000000, None], type=pa.decimal128(38, 18)),
    'c_flt': pa.array([2.5, None], type=pa.float64()),
    'c_bool': pa.array([True, None], type=pa.bool_()),
    'c_txt': pa.array(['hello', None], type=pa.string()),
    'c_bin': pa.array([b'\xde\xad', None], type=pa.binary()),
    'c_date': pa.array([20516, None], type=pa.date32()),
    'c_ts': pa.array([1772600767000000, None], type=pa.timestamp('us', tz='UTC')),
    'c_dur': pa.array([123456, None], type=pa.int64()),
})
for codec, fname in [('NONE', 'py_NONE.parquet'), ('GZIP', 'py_GZIP.parquet'), ('ZSTD', 'py_ZSTD.parquet')]:
    pq.write_table(tbl, sys.argv[1] + '/' + fname, compression=codec)
pq.write_table(pa.table({'x': [1]}), sys.argv[1] + '/py_SNAPPY.parquet', compression='SNAPPY')
"#;
    let st = Command::new("python3")
        .args(["-c", py_check, dir.to_str().ok_or("utf8")?])
        .output()?;
    assert!(st.status.success(), "pyarrow failed: {:?}", st);
    for fname in ["py_NONE.parquet", "py_GZIP.parquet", "py_ZSTD.parquet"] {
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
    let mut srf = fs::File::open(dir.join("py_SNAPPY.parquet"))?;
    let x_fields = vec![plain_field("x", Base::Int, false, Trust::Trusted)];
    assert!(read_parquet_batches(&mut srf, &x_fields, None).is_err());
    Ok(())
}
