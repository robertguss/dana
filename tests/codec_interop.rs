#![forbid(unsafe_code)]

use dana::db::sqlite::{SqliteUpsertTx, stream_sqlite_source, verify_sqlite_table_lock};
use dana::formats::StreamSinks;
use dana::formats::compress::{CompressionKind, StreamDecoder, StreamEncoder};
use dana::formats::csv::stream_csv_source;
use dana::formats::csv_write::{write_csv_batch, write_csv_header};
use dana::formats::parse_decimal_strict;
use dana::host::lock::{ColLock, DbEngine, EntryLock, NativeType};
use dana::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, Field, Gen, Grain, Label, Payload, Risk, ScalarTy,
    Source, SourceTy, TableTy, Trust,
};
use dana::oracle::scalar::SCALE;
use dana::vm::batch::{BatchBuilder, ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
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
    Field(
        name.to_owned(),
        ScalarTy(base, nullable),
        Label(vec![], trust),
        ColGrain(Risk::Current, vec![]),
        Gen::Raw,
    )
}

fn make_file_source(name: &str, path: &str, cols: Vec<IrColumn>, keys: Vec<Vec<String>>) -> Source {
    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    let fields: Vec<Field> = cols
        .iter()
        .map(|c| {
            Field(
                c.0.clone(),
                c.2,
                c.3.clone(),
                ColGrain(c.4, vec![]),
                Gen::Raw,
            )
        })
        .collect();
    let ty = TableTy(
        fields,
        Label(vec![], Trust::Untrusted),
        Label(vec![], Trust::Untrusted),
        grain,
        Label(vec![], Trust::Untrusted),
    );
    Source(
        name.to_owned(),
        SourceTy(Adapter::File(path.to_owned()), ty, None),
        cols,
        keys,
    )
}

fn make_col(name: &str, raw: &str, base: Base, nullable: bool) -> IrColumn {
    IrColumn(
        name.to_owned(),
        raw.to_owned(),
        ScalarTy(base, nullable),
        Label(vec![], Trust::Untrusted),
        Risk::Current,
        false,
        None,
    )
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
    let mut bb = BatchBuilder::new(fields.iter().map(|f| f.1).collect(), 16);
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

    let mut lead_tab_bb = BatchBuilder::new(fields.iter().map(|f| f.1).collect(), 4);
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
        order: vec!["dept".into(), "id".into()],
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
    let mut grain = Grain(vec![vec!["dept".into(), "id".into()]], false);
    grain.normalize();
    let fields: Vec<Field> = cols
        .iter()
        .map(|c| {
            Field(
                c.0.clone(),
                c.2,
                c.3.clone(),
                ColGrain(Risk::Current, vec![]),
                Gen::Raw,
            )
        })
        .collect();
    let ty = TableTy(
        fields.clone(),
        Label(vec![], Trust::Untrusted),
        Label(vec![], Trust::Untrusted),
        grain,
        Label(vec![], Trust::Untrusted),
    );
    let source = Source(
        "items".into(),
        SourceTy(Adapter::Db("db".into(), "items".into()), ty, None),
        cols,
        vec![vec!["dept".into(), "id".into()]],
    );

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
        order: vec!["id".into()],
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
    let dummy_conn = dana::ffi::SqliteConn::open_nofollow(
        bad_db.to_str().ok_or("utf8")?,
        dana::ffi::SqliteOpenMode::ReadOnly,
    )?;
    let drift_err = verify_sqlite_table_lock(&dummy_conn, "x", &bad_lock);
    drop(dummy_conn);
    assert!(drift_err.is_err());

    let mut upsert_bb = BatchBuilder::new(fields.iter().map(|f| f.1).collect(), 8);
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
        let mut dup_bb = BatchBuilder::new(fields.iter().map(|f| f.1).collect(), 4);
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
