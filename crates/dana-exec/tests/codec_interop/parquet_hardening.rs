#![forbid(unsafe_code)]

use crate::parquet_test::read_parquet_fields;
use crate::temp::TempDir;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::{parquet_bytes, read_parquet_metadata};
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::runtime::{RunConfig, run_with_config};
use dana_exec::vm::batch::BatchBuilder;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;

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

#[test]
fn c5_parquet_malformed_footer_and_truncated_files_rejected_without_oom()
-> Result<(), Box<dyn Error>> {
    let mut huge_footer = b"PAR1".to_vec();
    huge_footer.extend_from_slice(&(128u32 * 1024 * 1024).to_le_bytes());
    huge_footer.extend_from_slice(b"PAR1");
    assert!(read_parquet_metadata(parquet_bytes(&huge_footer)).is_err());

    let fields = vec![make_field("id", ScalarTy::required(Base::Int))];
    assert!(read_parquet_fields(parquet_bytes(b"PAR1badPAR1"), &fields).is_err());
    assert!(read_parquet_fields(parquet_bytes(&huge_footer), &fields).is_err());
    Ok(())
}

#[test]
fn m1_parquet_extra_columns_quarantine_with_nan_quarantines_as_shape() -> Result<(), Box<dyn Error>>
{
    let dir = TempDir::new("m1_extra_nan")?;
    let fields = vec![
        make_field("id", ScalarTy::required(Base::Int)),
        make_field("score", ScalarTy::required(Base::Float)),
        make_field("extra", ScalarTy::required(Base::Int)),
    ];
    let mut bb = BatchBuilder::new(fields.iter().map(|f| f.ty).collect(), 4);
    bb.push_payloads(&[
        Payload::Int(1),
        Payload::Float(f64::NAN.to_bits()),
        Payload::Int(1),
    ]);
    bb.push_payloads(&[
        Payload::Int(2),
        Payload::Float(2.5f64.to_bits()),
        Payload::Int(2),
    ]);
    let batch = bb.flush().ok_or("missing batch")?;
    let mut pw = ParquetWriter::new(Vec::new(), fields, ParquetCompression::Uncompressed)?;
    pw.write_batch(&batch)?;
    let raw = pw.finish()?;
    fs::write(dir.join("extra_nan.parquet"), &raw)?;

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
    let job = dir.join("q.dana");
    fs::write(
        &job,
        r#"schema Row {
  id: Int
  score: Float
}
source s = file("extra_nan.parquet", extra_columns: quarantine) as Row
sink bad = stdout from s.bad
"#,
    )?;
    let out = run_with_config(&RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    })?;
    assert!(out.contains("1,\"\",shape"), "{out}");
    assert!(out.contains("2,\"\",shape"), "{out}");
    Ok(())
}
