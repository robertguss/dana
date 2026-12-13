#![forbid(unsafe_code)]

#[path = "codec_interop/external_parquet.rs"]
mod external_parquet;

use dana_core::host::lock::{ColLock, DbEngine, EntryLock, NativeType};
use dana_core::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, Field, Gen, Grain, Label, Payload, Risk, ScalarTy,
    Source, SourceTy, TableTy, Trust,
};
use dana_core::oracle::scalar::SCALE;
use dana_exec::db::sqlite::{SqliteUpsertTx, stream_sqlite_source, verify_sqlite_table_lock};
use dana_exec::formats::compress::{CompressionKind, StreamDecoder, StreamEncoder};
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::csv_write::{write_csv_batch, write_csv_header};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::reader::{
    read_parquet_batches, read_parquet_metadata, stream_parquet_source,
};
use dana_exec::formats::parquet::rle::{bit_width_for_max, decode_rle_hybrid, encode_rle_hybrid};
use dana_exec::formats::parquet::stats::RowGroupPred;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::formats::{StreamSinks, parse_decimal_strict};
use dana_exec::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
use std::error::Error;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let canon = fs::canonicalize(&dir)?;
        Ok(Self(canon))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse_dec(s: &str) -> Result<i128, Box<dyn Error>> {
    parse_decimal_strict(s).map_err(|c| format!("{c:?}").into())
}

fn plain_field(name: &str, base: Base, nullable: bool, trust: Trust) -> Field {
    Field {
        name: name.to_owned(),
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

fn make_file_source(name: &str, path: &str, cols: Vec<IrColumn>, keys: Vec<Vec<String>>) -> Source {
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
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
            trust: Trust::Untrusted,
        },
        order: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        grain,
        outcome: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
    };
    Source {
        name: name.to_owned(),
        ty: SourceTy(
            Adapter::File(path.to_owned(), dana_core::ir::ExtraColumns::Reject),
            ty,
            None,
        ),
        columns: cols,
        keys,
    }
}

fn make_col(name: &str, raw: &str, base: Base, nullable: bool) -> IrColumn {
    IrColumn {
        name: name.to_owned(),
        raw: raw.to_owned(),
        ty: ScalarTy { base, nullable },
        label: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        risk: Risk::Current,
        person: false,
        predicate: None,
    }
}

#[test]
fn gzip_and_zstd_cli_roundtrip_and_csv_streaming() -> Result<(), Box<dyn Error>> {
    let tmp = TempDirGuard::create("dana-codec-gz-zst")?;
    let fields = vec![
        plain_field("id", Base::Int, false, Trust::Trusted),
        plain_field("note", Base::Text, true, Trust::Untrusted),
        plain_field("trusted_note", Base::Text, true, Trust::Trusted),
        plain_field("amount", Base::Decimal, true, Trust::Trusted),
    ];
    let mut bb = BatchBuilder::new(fields.iter().map(|f| f.ty).collect(), 16);
    bb.push_payloads(&[
        Payload::Int(1),
        Payload::Text("=cmd|safe".into()),
        Payload::Text("plain".into()),
        Payload::Decimal(parse_dec("12.345")?),
    ]);
    bb.push_payloads(&[
        Payload::Int(2),
        Payload::Text("".into()),
        Payload::Text("".into()),
        Payload::None,
    ]);
    bb.push_payloads(&[
        Payload::Int(3),
        Payload::None,
        Payload::None,
        Payload::Decimal(parse_dec("-0.005")?),
    ]);
    let batch = bb.flush().ok_or("missing csv batch")?;

    let mut plain_csv = Vec::new();
    write_csv_header(&mut plain_csv, &fields, b',')?;
    write_csv_batch(&mut plain_csv, &fields, &batch, b',', true)?;
    let plain_text = String::from_utf8(plain_csv.clone())?;
    assert!(plain_text.contains("\"'=cmd|safe\""));
    assert!(plain_text.contains("2,\"'\",\"\","));
    assert!(plain_text.contains("3,,,"));

    let mut lead_tab_bb = BatchBuilder::new(fields.iter().map(|f| f.ty).collect(), 4);
    lead_tab_bb.push_payloads(&[
        Payload::Int(9),
        Payload::Text("note".into()),
        Payload::Text(" \tlead".into()),
        Payload::None,
    ]);
    let lead_tab_batch = lead_tab_bb.flush().ok_or("missing lead tab batch")?;
    let mut lead_tab_tsv = Vec::new();
    write_csv_batch(&mut lead_tab_tsv, &fields, &lead_tab_batch, b'\t', true)?;
    let lead_tab_text = String::from_utf8(lead_tab_tsv)?;
    assert_eq!(lead_tab_text, "9\t\"'note\"\t\"' \tlead\"\t\n");

    let bare_cr_src = make_file_source(
        "cr",
        "cr.csv",
        vec![
            make_col("id", "id", Base::Int, false),
            make_col("note", "note", Base::Text, true),
        ],
        vec![vec!["id".into()]],
    );
    let mut noop_ok = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut noop_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut noop_sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut noop_ok,
        on_bad: &mut noop_bad,
    };
    let bare_cr_err = stream_csv_source(
        std::io::Cursor::new(b"id,note\n1,a\r2,b\n"),
        &bare_cr_src,
        b',',
        DEFAULT_BATCH_SIZE,
        &mut noop_sinks,
    )
    .err()
    .ok_or("bare CR outside quotes must fail")?;
    assert!(bare_cr_err.contains("bare CR"));

    let dup_hdr_err = stream_csv_source(
        std::io::Cursor::new(b"id,SECRET_COL,SECRET_COL\n1,a,b\n"),
        &bare_cr_src,
        b',',
        DEFAULT_BATCH_SIZE,
        &mut noop_sinks,
    )
    .err()
    .ok_or("duplicate header must fail")?;
    assert!(!dup_hdr_err.contains("SECRET_COL"));

    for (ext, kind, bin) in [
        ("csv.gz", CompressionKind::Gzip, "gzip"),
        ("csv.zst", CompressionKind::Zstd, "zstd"),
    ] {
        let dana_path = tmp.path().join(format!("out.{ext}"));
        {
            let file = fs::File::create(&dana_path)?;
            let mut enc = StreamEncoder::new(file, kind)?;
            enc.write_all(&plain_csv)?;
            let mut inner = enc.finish()?;
            inner.flush()?;
        }
        let sys_out = Command::new(bin).arg("-dc").arg(&dana_path).output()?;
        assert!(sys_out.status.success(), "{bin} -dc failed: {:?}", sys_out);
        assert_eq!(sys_out.stdout, plain_csv);

        let cli_path = tmp.path().join(format!("cli.{ext}"));
        let cli_enc = Command::new(bin).arg("-c").arg("-k").output();
        let _ = cli_enc;
        let raw_path = tmp.path().join("raw.csv");
        fs::write(&raw_path, &plain_csv)?;
        let sys_comp = Command::new(bin).arg("-c").arg(&raw_path).output()?;
        assert!(sys_comp.status.success(), "{bin} -c failed");
        fs::write(&cli_path, &sys_comp.stdout)?;

        let file = fs::File::open(&cli_path)?;
        let mut dec = StreamDecoder::with_kind(file, kind)?;
        let mut decoded = Vec::new();
        dec.read_to_end(&mut decoded)?;
        assert_eq!(decoded, plain_csv);

        let src = make_file_source(
            "t",
            "t.csv",
            vec![
                make_col("id", "id", Base::Int, false),
                make_col("note", "note", Base::Text, true),
                make_col("trusted_note", "trusted_note", Base::Text, true),
                make_col("amount", "amount", Base::Decimal, true),
            ],
            vec![vec!["id".into()]],
        );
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
        let dec2 = StreamDecoder::with_kind(fs::File::open(&cli_path)?, kind)?;
        stream_csv_source(dec2, &src, b',', DEFAULT_BATCH_SIZE, &mut sinks)?;
        assert!(bad_batches.is_empty());
        let rows = batches_to_rows(&ok_batches);
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0][1].1, Payload::Text("'=cmd|safe".into()));
        assert_eq!(rows[1][1].1, Payload::Text("'".into()));
        assert_eq!(rows[1][2].1, Payload::Text("".into()));
        assert_eq!(rows[1][3].1, Payload::None);
        assert_eq!(rows[2][1].1, Payload::None);
    }
    Ok(())
}

#[test]
fn sqlite_cli_lossless_lock_and_composite_upsert_interop() -> Result<(), Box<dyn Error>> {
    let tmp = TempDirGuard::create("dana-codec-sqlite")?;
    let db_path = tmp.path().join("test.sqlite");
    let setup_sql = r#"
CREATE TABLE items (
    dept TEXT NOT NULL,
    id INTEGER NOT NULL,
    amt TEXT NOT NULL,
    wt REAL,
    ok INTEGER NOT NULL,
    note TEXT,
    raw_bin BLOB,
    day DATE NOT NULL,
    ts TIMESTAMPTZ,
    dur INTEGER NOT NULL,
    PRIMARY KEY (dept, id)
);
INSERT INTO items VALUES
    ('eng', 2, '10.25', 1.5, 1, 'alpha', X'AABB', '2026-01-02', '2026-01-02T03:04:05Z', 5000000),
    ('eng', 1, '-2.500000000000000001', 0.0, 0, NULL, X'', '2026-01-01', NULL, -1000000);
"#;
    let init = Command::new("sqlite3")
        .arg(&db_path)
        .arg(setup_sql)
        .output()?;
    assert!(init.status.success(), "sqlite3 init failed: {:?}", init);

    let lock = EntryLock {
        row: vec!["dept".into(), "id".into()],
        row_trust: Trust::Trusted,
        order: vec!["dept".into(), "id".into()],
        order_trust: Trust::Trusted,
        keys: vec![vec!["dept".into(), "id".into()]],
        columns: vec![
            ColLock {
                name: "dept".into(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "id".into(),
                native_type: NativeType::Bigint,
                base: Base::Int,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "amt".into(),
                native_type: NativeType::Text,
                base: Base::Decimal,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "wt".into(),
                native_type: NativeType::Double,
                base: Base::Float,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "ok".into(),
                native_type: NativeType::Boolean,
                base: Base::Bool,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "note".into(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "raw_bin".into(),
                native_type: NativeType::Blob,
                base: Base::Bytes,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "day".into(),
                native_type: NativeType::Date,
                base: Base::Date,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "ts".into(),
                native_type: NativeType::Timestamptz,
                base: Base::Timestamp,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "dur".into(),
                native_type: NativeType::DurationUs,
                base: Base::Duration,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
        ],
    };

    let cols = vec![
        make_col("dept", "dept", Base::Text, false),
        make_col("id", "id", Base::Int, false),
        make_col("amt", "amt", Base::Decimal, false),
        make_col("wt", "wt", Base::Float, true),
        make_col("ok", "ok", Base::Bool, false),
        make_col("note", "note", Base::Text, true),
        make_col("raw_bin", "raw_bin", Base::Bytes, true),
        make_col("day", "day", Base::Date, false),
        make_col("ts", "ts", Base::Timestamp, true),
        make_col("dur", "dur", Base::Duration, false),
    ];
    let mut grain = Grain {
        keys: vec![vec!["dept".into(), "id".into()]],
        singleton: false,
    };
    grain.normalize();
    let fields: Vec<Field> = cols
        .iter()
        .map(|c| Field {
            name: c.name.clone(),
            ty: c.ty,
            label: c.label.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        })
        .collect();
    let ty = TableTy {
        fields: fields.clone(),
        membership: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        order: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        grain,
        outcome: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
    };
    let source = Source {
        name: "items".into(),
        ty: SourceTy(Adapter::Db("db".into(), "items".into()), ty, None),
        columns: cols,
        keys: vec![vec!["dept".into(), "id".into()]],
    };

    let mut read_batches = Vec::new();
    stream_sqlite_source(
        &db_path,
        DbEngine::Sqlite,
        "items",
        &lock,
        &source,
        &mut |b| {
            read_batches.push(b);
            Ok(())
        },
    )?;
    let rows = batches_to_rows(&read_batches);
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0][1].1, Payload::Int(1));
    assert_eq!(rows[1][1].1, Payload::Int(2));
    assert_eq!(
        rows[0][2].1,
        Payload::Decimal(-2 * SCALE - 500_000_000_000_000_001)
    );

    let bad_db = tmp.path().join("bad_numeric.sqlite");
    let bad_init = Command::new("sqlite3")
        .arg(&bad_db)
        .arg("CREATE TABLE x (id INTEGER PRIMARY KEY NOT NULL, amt NUMERIC NOT NULL);")
        .output()?;
    assert!(bad_init.status.success());
    let bad_lock = EntryLock {
        row: vec!["id".into()],
        row_trust: Trust::Trusted,
        order: vec!["id".into()],
        order_trust: Trust::Trusted,
        keys: vec![vec!["id".into()]],
        columns: vec![
            lock.columns[1].clone(),
            ColLock {
                name: "amt".into(),
                native_type: NativeType::Numeric,
                base: Base::Decimal,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
        ],
    };
    let dummy_conn = dana_exec::ffi::SqliteConn::open_nofollow(
        bad_db.to_str().ok_or("utf8")?,
        dana_exec::ffi::SqliteOpenMode::ReadOnly,
    )?;
    let drift_err = verify_sqlite_table_lock(&dummy_conn, "x", &bad_lock);
    drop(dummy_conn);
    assert!(drift_err.is_err());

    let mut upsert_bb = BatchBuilder::new(fields.iter().map(|f| f.ty).collect(), 8);
    upsert_bb.push_values(&rows[0]);
    let mut updated = rows[1].clone();
    updated[2].1 = Payload::Decimal(parse_dec("99.125")?);
    upsert_bb.push_values(&updated);
    let upsert_batch = upsert_bb.flush().ok_or("missing upsert batch")?;

    let mut tx = SqliteUpsertTx::begin(
        &db_path,
        DbEngine::Sqlite,
        "items",
        &lock,
        &fields,
        &["dept".into(), "id".into()],
    )?;
    tx.write_batch(&upsert_batch)?;
    tx.commit()?;

    let dup_tx_err = {
        let mut tx2 = SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "items",
            &lock,
            &fields,
            &["dept".into(), "id".into()],
        )?;
        let mut dup_bb = BatchBuilder::new(fields.iter().map(|f| f.ty).collect(), 4);
        dup_bb.push_values(&rows[0]);
        dup_bb.push_values(&rows[0]);
        let dup_b = dup_bb.flush().ok_or("dup batch")?;
        tx2.write_batch(&dup_b)
    };
    assert!(dup_tx_err.is_err());

    let chk = Command::new("sqlite3")
        .arg(&db_path)
        .arg("SELECT id, amt FROM items ORDER BY id;")
        .output()?;
    assert!(chk.status.success());
    let out_txt = String::from_utf8(chk.stdout)?;
    assert_eq!(
        out_txt.lines().collect::<Vec<_>>(),
        vec!["1|-2.500000000000000001", "2|99.125"]
    );
    Ok(())
}

#[test]
fn parquet_rle_hybrid_all_bitwidths_0_to_32() -> Result<(), Box<dyn Error>> {
    for bw in 0u8..=32u8 {
        let mask = if bw == 32 {
            u32::MAX
        } else if bw == 0 {
            0
        } else {
            (1u32 << bw) - 1
        };
        let mut vals = Vec::new();
        vals.extend(std::iter::repeat_n(0u32, 11));
        for i in 0..23u32 {
            let v = if bw == 0 {
                0
            } else {
                (i.wrapping_mul(0x9E37_79B9).wrapping_add(bw as u32)) & mask
            };
            vals.push(v);
        }
        vals.extend(std::iter::repeat_n(mask, 9));
        vals.push(0);
        let mut buf = Vec::new();
        encode_rle_hybrid(&vals, bw, &mut buf)?;
        let (decoded, consumed) = decode_rle_hybrid(&buf, bw, vals.len())?;
        assert_eq!(consumed, buf.len(), "bw={bw}");
        assert_eq!(decoded, vals, "bw={bw}");
    }
    assert_eq!(bit_width_for_max(0), 0);
    assert_eq!(bit_width_for_max(1), 1);
    assert_eq!(bit_width_for_max(u32::MAX), 32);
    assert!(encode_rle_hybrid(&[1], 0, &mut Vec::new()).is_err());
    assert!(encode_rle_hybrid(&[16], 4, &mut Vec::new()).is_err());
    Ok(())
}

fn build_all_nine_types_batch() -> (Vec<Field>, Vec<ColumnBatch>) {
    let fields = vec![
        plain_field("c_int", Base::Int, false, Trust::Trusted),
        plain_field("c_dec", Base::Decimal, true, Trust::Trusted),
        plain_field("c_flt", Base::Float, true, Trust::Trusted),
        plain_field("c_bool", Base::Bool, true, Trust::Trusted),
        plain_field("c_txt", Base::Text, true, Trust::Untrusted),
        plain_field("c_bin", Base::Bytes, true, Trust::Untrusted),
        plain_field("c_date", Base::Date, true, Trust::Trusted),
        plain_field("c_ts", Base::Timestamp, true, Trust::Trusted),
        plain_field("c_dur", Base::Duration, true, Trust::Trusted),
    ];
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.ty).collect();

    let mut b1 = BatchBuilder::new(tys.clone(), 4);
    b1.push_payloads(&[
        Payload::Int(10),
        Payload::Decimal(-12 * SCALE - 345_000_000_000_000_000),
        Payload::Float(0),
        Payload::Bool(true),
        Payload::Text("alpha".into()),
        Payload::Bytes(vec![0x00, 0xFF, 0x41]),
        Payload::Date(20_000),
        Payload::Timestamp(1_700_000_000_123_456),
        Payload::Duration(9_000_000),
    ]);
    b1.push_payloads(&[
        Payload::Int(20),
        Payload::None,
        Payload::None,
        Payload::None,
        Payload::None,
        Payload::None,
        Payload::None,
        Payload::None,
        Payload::None,
    ]);
    let mut b2 = BatchBuilder::new(tys, 4);
    b2.push_payloads(&[
        Payload::Int(100),
        Payload::Decimal(42 * SCALE + 500_000_000_000_000_000),
        Payload::Float((-3.25f64).to_bits()),
        Payload::Bool(false),
        Payload::Text("beta".into()),
        Payload::Bytes(vec![]),
        Payload::Date(-5),
        Payload::Timestamp(-1_000_000),
        Payload::Duration(-250_000),
    ]);
    let mut out = Vec::new();
    if let Some(x) = b1.flush() {
        out.push(x);
    }
    if let Some(x) = b2.flush() {
        out.push(x);
    }
    (fields, out)
}

#[test]
fn parquet_stats_pruning_projection_and_codec_interop() -> Result<(), Box<dyn Error>> {
    let tmp = TempDirGuard::create("dana-codec-parquet")?;
    let (fields, batches) = build_all_nine_types_batch();

    for codec in [
        ParquetCompression::Uncompressed,
        ParquetCompression::Gzip,
        ParquetCompression::Zstd,
    ] {
        let p = tmp.path().join(format!("dana_{codec:?}.parquet"));
        let file = fs::File::create(&p)?;
        let mut pw = ParquetWriter::new(file, fields.clone(), codec)?;
        pw.write_batch(&batches[0])?;
        pw.flush_row_group()?;
        pw.write_batch(&batches[1])?;
        pw.finish()?;

        let mut rf = fs::File::open(&p)?;
        let info = read_parquet_metadata(&mut rf)?;
        assert_eq!(info.meta.row_groups.len(), 2);
        assert!(info.duration_cols.contains("c_dur"));

        let all_read = read_parquet_batches(&mut rf, &fields, None)?;
        assert_eq!(batches_to_rows(&all_read), batches_to_rows(&batches));

        let pred = RowGroupPred::Ge("c_int".into(), Payload::Int(50));
        let pruned = read_parquet_batches(&mut rf, &fields, Some(&pred))?;
        let pruned_rows = batches_to_rows(&pruned);
        assert_eq!(pruned_rows.len(), 1);
        assert_eq!(pruned_rows[0][0].1, Payload::Int(100));

        let src_cols: Vec<IrColumn> = fields
            .iter()
            .map(|f| make_col(&f.name, &f.name, f.ty.base, f.ty.nullable))
            .collect();
        let src = make_file_source("p", "p.parquet", src_cols, vec![]);
        let mut proj_batches = Vec::new();
        let mut bad_batches = Vec::new();
        let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
            proj_batches.push(b);
            Ok(())
        };
        let mut on_bad = |b: ColumnBatch| -> Result<(), String> {
            bad_batches.push(b);
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: false,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        stream_parquet_source(&mut rf, &src, Some(&[0, 4]), &mut sinks)?;
        let proj_rows = batches_to_rows(&proj_batches);
        let projected_all: Vec<_> = batches_to_rows(&all_read)
            .into_iter()
            .map(|row| vec![row[0].clone(), row[4].clone()])
            .collect();
        assert_eq!(proj_rows, projected_all);
    }

    external_parquet::verify_parquet_all_null_ne_and_projected_quarantine(tmp.path())?;

    let has_duckdb = Command::new("duckdb")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let has_pyarrow = external_parquet::has_pyarrow();
    if std::env::var("DANA_REQUIRE_PARQUET_INTEROP").as_deref() == Ok("1")
        && !(has_duckdb && has_pyarrow)
    {
        return Err("DANA_REQUIRE_PARQUET_INTEROP=1 requires both DuckDB and PyArrow".into());
    }
    if has_duckdb {
        external_parquet::verify_duckdb_parquet_interop(tmp.path(), &fields)?;
    }
    if has_pyarrow {
        external_parquet::verify_pyarrow_parquet_interop(tmp.path(), &fields)?;
    }
    Ok(())
}
