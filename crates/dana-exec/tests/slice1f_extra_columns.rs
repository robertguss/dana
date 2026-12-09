#![forbid(unsafe_code)]

use dana_core::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, ExtraColumns, Field, Gen, Grain, Label, Payload,
    Risk, ScalarTy, Source, SourceTy, TableTy, Trust,
};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::stream_parquet_source;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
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
            "dana_slice1f_extra_{tag}_{}_{id}",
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

fn plain_field(name: &str, base: Base, nullable: bool, trust: Trust) -> Field {
    Field {
        name: name.into(),
        ty: ScalarTy { base, nullable },
        label: Label {
            tags: vec![],
            trust,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    }
}

fn make_col(name: &str, raw: &str, base: Base, nullable: bool) -> IrColumn {
    IrColumn {
        name: name.into(),
        raw: raw.into(),
        ty: ScalarTy { base, nullable },
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        risk: Risk::Current,
        person: false,
        predicate: None,
    }
}

fn make_file_source(path: &str, extra: ExtraColumns, cols: Vec<IrColumn>) -> Source {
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
        fields,
        membership: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        order: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        outcome: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
    };
    Source {
        name: "src".into(),
        ty: SourceTy(Adapter::File(path.into(), extra), ty, None),
        columns: cols,
        keys: vec![],
    }
}

type Rows = Vec<Vec<Payload>>;

#[test]
fn extra_columns_csv_tsv_json_jsonl_and_parquet() -> Result<(), Box<dyn Error>> {
    let cols = || {
        vec![
            make_col("id", "id", Base::Int, false),
            make_col("name", "name", Base::Text, false),
        ]
    };

    let csv_extra = b"id,secret_extra_hdr,name\n1,drop1,alice\n2,drop2\n3,drop3,carol\n";
    let tsv_extra = b"id\tsecret_extra_hdr\tname\n1\tdrop1\talice\n2\tdrop2\tcarol\n";

    let run_csv = |data: &[u8], delim: u8, extra: ExtraColumns| -> Result<(Rows, Rows), String> {
        let src = make_file_source("in.csv", extra, cols());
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
        stream_csv_source(
            Cursor::new(data),
            &src,
            delim,
            DEFAULT_BATCH_SIZE,
            &mut sinks,
        )?;
        let ok_rows = batches_to_rows(&ok_b)
            .into_iter()
            .map(|r| r.into_iter().map(|v| v.1).collect())
            .collect();
        let bad_rows = batches_to_rows(&bad_b)
            .into_iter()
            .map(|r| r.into_iter().map(|v| v.1).collect())
            .collect();
        Ok((ok_rows, bad_rows))
    };

    let err = run_csv(csv_extra, b',', ExtraColumns::Reject)
        .err()
        .ok_or("CSV reject must fail")?;
    assert!(
        !err.contains("secret_extra_hdr"),
        "leaked extra header: {err}"
    );

    let (ok_ign, bad_ign) = run_csv(csv_extra, b',', ExtraColumns::Ignore)?;
    assert_eq!(ok_ign.len(), 2);
    assert_eq!(
        ok_ign[0],
        vec![Payload::Int(1), Payload::Text("alice".into())]
    );
    assert_eq!(
        ok_ign[1],
        vec![Payload::Int(3), Payload::Text("carol".into())]
    );
    assert_eq!(bad_ign.len(), 1);
    assert_eq!(
        bad_ign[0],
        vec![
            Payload::Int(2),
            Payload::Text(String::new()),
            Payload::Text("shape".into()),
        ]
    );

    let (ok_tsv, bad_tsv) = run_csv(tsv_extra, b'\t', ExtraColumns::Ignore)?;
    assert_eq!(ok_tsv.len(), 2);
    assert!(bad_tsv.is_empty());

    let (ok_q, bad_q) = run_csv(csv_extra, b',', ExtraColumns::Quarantine)?;
    assert!(ok_q.is_empty());
    assert_eq!(bad_q.len(), 3);
    assert_eq!(
        bad_q[0],
        vec![
            Payload::Int(1),
            Payload::Text(String::new()),
            Payload::Text("shape".into()),
        ]
    );

    let jsonl_data = br#"{"id":1,"name":"alice"}
{"id":2,"name":"bob","secret_key":"leak"}
{"id":3,"secret_key":"still_missing_name"}
{"id":4,"name":null,"secret_key":"null_req"}
"#;
    let json_arr_data = br#"[{"id":1,"name":"alice"},{"id":2,"name":"bob","secret_key":"leak"}]"#;

    let run_json =
        |data: &[u8], array: bool, extra: ExtraColumns| -> Result<(Rows, Rows), String> {
            let src = make_file_source("in.json", extra, cols());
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
            if array {
                stream_json_array_source(Cursor::new(data), &src, DEFAULT_BATCH_SIZE, &mut sinks)?;
            } else {
                stream_jsonl_source(Cursor::new(data), &src, DEFAULT_BATCH_SIZE, &mut sinks)?;
            }
            let ok_rows = batches_to_rows(&ok_b)
                .into_iter()
                .map(|r| r.into_iter().map(|v| v.1).collect())
                .collect();
            let bad_rows = batches_to_rows(&bad_b)
                .into_iter()
                .map(|r| r.into_iter().map(|v| v.1).collect())
                .collect();
            Ok((ok_rows, bad_rows))
        };

    let j_err = run_json(jsonl_data, false, ExtraColumns::Reject)
        .err()
        .ok_or("JSONL reject must fail")?;
    assert!(!j_err.contains("secret_key"), "leaked JSON key: {j_err}");
    let ja_err = run_json(json_arr_data, true, ExtraColumns::Reject)
        .err()
        .ok_or("JSON array reject must fail")?;
    assert!(
        !ja_err.contains("secret_key"),
        "leaked JSON array key: {ja_err}"
    );

    let (j_ok_ign, j_bad_ign) = run_json(jsonl_data, false, ExtraColumns::Ignore)?;
    assert_eq!(j_ok_ign.len(), 2);
    assert_eq!(
        j_ok_ign[1],
        vec![Payload::Int(2), Payload::Text("bob".into())]
    );
    assert_eq!(j_bad_ign.len(), 2);
    assert_eq!(
        j_bad_ign[0],
        vec![
            Payload::Int(3),
            Payload::Text(String::new()),
            Payload::Text("shape".into()),
        ]
    );
    assert_eq!(
        j_bad_ign[1],
        vec![
            Payload::Int(4),
            Payload::Text("name".into()),
            Payload::Text("decode".into()),
        ]
    );

    let (j_ok_q, j_bad_q) = run_json(jsonl_data, false, ExtraColumns::Quarantine)?;
    assert_eq!(j_ok_q.len(), 1);
    assert_eq!(
        j_ok_q[0],
        vec![Payload::Int(1), Payload::Text("alice".into())]
    );
    assert_eq!(j_bad_q.len(), 3);
    assert_eq!(j_bad_q[0][0], Payload::Int(2));
    assert_eq!(j_bad_q[0][2], Payload::Text("shape".into()));
    assert_eq!(j_bad_q[2][0], Payload::Int(4));
    assert_eq!(j_bad_q[2][2], Payload::Text("shape".into()));

    let (ja_ok_ign, ja_bad_ign) = run_json(json_arr_data, true, ExtraColumns::Ignore)?;
    assert_eq!(ja_ok_ign.len(), 2);
    assert!(ja_bad_ign.is_empty());

    let (ja_ok_q, ja_bad_q) = run_json(json_arr_data, true, ExtraColumns::Quarantine)?;
    assert_eq!(ja_ok_q.len(), 1);
    assert_eq!(ja_bad_q.len(), 1);
    assert_eq!(ja_bad_q[0][2], Payload::Text("shape".into()));

    let dir = TempDir::new("parquet_extra")?;
    let pq_path = dir.0.join("wide.parquet");
    let wide_fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("extra_mid", Base::Text, false, Trust::Untrusted),
        plain_field("name", Base::Text, true, Trust::Trusted),
    ];
    let mut bb = BatchBuilder::new(wide_fields.iter().map(|f| f.ty).collect(), 4);
    bb.push_payloads(&[
        Payload::Int(1),
        Payload::Text("ignored_a".into()),
        Payload::Text("alice".into()),
    ]);
    bb.push_payloads(&[
        Payload::Int(2),
        Payload::Text("ignored_b".into()),
        Payload::None,
    ]);
    let batch = bb.flush().ok_or("missing batch")?;
    {
        let f = fs::File::create(&pq_path)?;
        let mut pw = ParquetWriter::new(f, wide_fields, ParquetCompression::Zstd)?;
        pw.write_batch(&batch)?;
        pw.finish()?;
    }

    let run_pq = |extra: ExtraColumns, proj: Option<&[usize]>| -> Result<(Rows, Rows), String> {
        let src = make_file_source("wide.parquet", extra, cols());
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
        let mut rf = fs::File::open(&pq_path).map_err(|e| e.to_string())?;
        stream_parquet_source(&mut rf, &src, proj, &mut sinks)?;
        let ok_rows = batches_to_rows(&ok_b)
            .into_iter()
            .map(|r| r.into_iter().map(|v| v.1).collect())
            .collect();
        let bad_rows = batches_to_rows(&bad_b)
            .into_iter()
            .map(|r| r.into_iter().map(|v| v.1).collect())
            .collect();
        Ok((ok_rows, bad_rows))
    };

    assert!(run_pq(ExtraColumns::Reject, None).is_err());

    let (pq_ok_ign, pq_bad_ign) = run_pq(ExtraColumns::Ignore, Some(&[0]))?;
    assert_eq!(pq_ok_ign.len(), 1);
    assert_eq!(pq_ok_ign[0], vec![Payload::Int(1)]);
    assert_eq!(pq_bad_ign.len(), 1);
    assert_eq!(
        pq_bad_ign[0],
        vec![
            Payload::Int(2),
            Payload::Text("name".into()),
            Payload::Text("decode".into()),
        ]
    );

    let (pq_ok_q, pq_bad_q) = run_pq(ExtraColumns::Quarantine, None)?;
    assert!(pq_ok_q.is_empty());
    assert_eq!(pq_bad_q.len(), 2);
    assert_eq!(
        pq_bad_q[1],
        vec![
            Payload::Int(2),
            Payload::Text(String::new()),
            Payload::Text("shape".into()),
        ]
    );
    Ok(())
}
