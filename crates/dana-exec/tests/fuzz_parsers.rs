#![forbid(unsafe_code)]

#[path = "common/parquet.rs"]
mod parquet_test;

use dana_core::host::lock::{ColLock, DbEngine, EntryLock, NativeType};
use dana_core::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, Field, Gen, Grain, Label, Risk, ScalarTy, Source,
    SourceTy, TableTy, Trust,
};
use dana_exec::db::sqlite::{stream_sqlite_source, verify_sqlite_table_lock};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::compress::{CompressionKind, StreamDecoder};
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use dana_exec::formats::parquet::decode::ColDecodeSpec;
use dana_exec::formats::parquet::delta::{
    decode_delta_binary_packed_values, decode_delta_byte_array_values,
    decode_delta_length_byte_array_values,
};
use dana_exec::formats::parquet::reader::read_parquet_metadata;
use dana_exec::formats::parquet::rle::decode_rle_hybrid;
use dana_exec::formats::parquet::snappy::snappy_decompress;
use dana_exec::formats::parquet::thrift::CompactReader;
use dana_exec::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use parquet_test::read_parquet_fields;
use std::error::Error;
use std::io::{Cursor, Read};

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_bytes(&mut self, max_len: usize) -> Vec<u8> {
        let len = (self.next_u64() as usize) % (max_len + 1);
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            let b = match (self.next_u64() % 12) as u8 {
                0 => b'"',
                1 => b',',
                2 => b'\t',
                3 => b'\n',
                4 => b'\r',
                5 => b'{',
                6 => b'}',
                7 => b'[',
                8 => b']',
                9 => b'\\',
                _ => (self.next_u64() & 0xFF) as u8,
            };
            out.push(b);
        }
        out
    }
}

fn fuzz_source(path: &str) -> Source {
    let cols = vec![
        IrColumn {
            name: "id".into(),
            raw: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: Label {
                tags: vec![],
                trust: Trust::Untrusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        IrColumn {
            name: "name".into(),
            raw: "name".into(),
            ty: ScalarTy::optional(Base::Text),
            label: Label {
                tags: vec![],
                trust: Trust::Untrusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        IrColumn {
            name: "amt".into(),
            raw: "amt".into(),
            ty: ScalarTy::optional(Base::Decimal),
            label: Label {
                tags: vec![],
                trust: Trust::Untrusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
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
        fields,
        membership: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        order: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        outcome: Label {
            tags: vec![],
            trust: Trust::Untrusted,
        },
    };
    Source {
        name: "fuzz".into(),
        ty: SourceTy(
            Adapter::File(path.into(), dana_core::ir::ExtraColumns::Reject),
            ty,
            None,
        ),
        columns: cols,
        keys: vec![],
    }
}

#[test]
fn fuzz_csv_tsv_and_compressed_decoders() -> Result<(), Box<dyn Error>> {
    let src = fuzz_source("fuzz.csv");
    let mut rng = Rng(0xDADA_5EED_0001);
    for iter in 0..1500usize {
        let mut payload = if iter % 3 == 0 {
            b"id,name,amt\n".to_vec()
        } else {
            b"id\tname\tamt\n".to_vec()
        };
        payload.extend_from_slice(&rng.gen_bytes(512));
        let mut on_ok = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
        let mut on_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: true,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        let delim = if iter % 3 == 0 { b',' } else { b'\t' };
        let _ = stream_csv_source(
            Cursor::new(&payload),
            &src,
            delim,
            DEFAULT_BATCH_SIZE,
            &mut sinks,
        );
    }

    for kind in [CompressionKind::Gzip, CompressionKind::Zstd] {
        for _ in 0..600usize {
            let garbage = rng.gen_bytes(512);
            if let Ok(mut dec) = StreamDecoder::with_kind(Cursor::new(&garbage), kind) {
                let mut out = vec![0u8; 4096];
                let _ = dec.read(&mut out);
            }
        }
    }
    Ok(())
}

#[test]
fn fuzz_json_and_jsonl_decoders() -> Result<(), Box<dyn Error>> {
    let src = fuzz_source("fuzz.json");
    let mut rng = Rng(0xDADA_5EED_0002);
    for iter in 0..1500usize {
        let raw = if iter % 2 == 0 {
            let mut v = b"[{\"id\":1},".to_vec();
            v.extend_from_slice(&rng.gen_bytes(512));
            v
        } else {
            rng.gen_bytes(512)
        };
        let mut on_ok = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
        let mut on_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: true,
            on_ok: &mut on_ok,
            on_bad: &mut on_bad,
        };
        let _ = stream_jsonl_source(Cursor::new(&raw), &src, DEFAULT_BATCH_SIZE, &mut sinks);
        let _ = stream_json_array_source(Cursor::new(&raw), &src, DEFAULT_BATCH_SIZE, &mut sinks);
    }

    let mut noop_ok = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut noop_bad = |_: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut noop_ok,
        on_bad: &mut noop_bad,
    };
    let dup_key_err = stream_jsonl_source(
        Cursor::new(b"{\"id\":1,\"SECRET_KEY_VALUE\":2,\"SECRET_KEY_VALUE\":3}\n"),
        &src,
        DEFAULT_BATCH_SIZE,
        &mut sinks,
    )
    .err()
    .ok_or("duplicate JSON key must fail")?;
    assert!(!dup_key_err.contains("SECRET_KEY_VALUE"));

    let mut huge_line = vec![b' '; 32 * 1024 * 1024 + 16];
    huge_line.push(b'\n');
    let huge_err = stream_jsonl_source(
        Cursor::new(&huge_line),
        &src,
        DEFAULT_BATCH_SIZE,
        &mut sinks,
    )
    .err()
    .ok_or("oversized JSONL line must fail")?;
    assert!(huge_err.contains("exceeds maximum size"));

    let trailing_ws_err = stream_jsonl_source(
        Cursor::new(b"{\"id\":1,\"name\":\"ok\",\"amt\":\"1.0\"}\n   "),
        &src,
        DEFAULT_BATCH_SIZE,
        &mut sinks,
    )
    .err()
    .ok_or("trailing whitespace line must fail")?;
    assert!(trailing_ws_err.contains("violates one-object-per-line framing"));
    Ok(())
}

#[test]
fn fuzz_parquet_thrift_and_rle_decoders() -> Result<(), Box<dyn Error>> {
    let mut rng = Rng(0xDADA_5EED_0003);
    let fields = vec![
        Field {
            name: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
        Field {
            name: "name".into(),
            ty: ScalarTy {
                base: Base::Text,
                nullable: true,
            },
            label: Label {
                tags: vec![],
                trust: Trust::Untrusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
    ];

    for _ in 0..1500usize {
        let mut buf = rng.gen_bytes(512);
        if rng.next_u64().is_multiple_of(4) && buf.len() >= 12 {
            let fl = buf.len() - 12;
            buf[0..4].copy_from_slice(b"PAR1");
            let len = buf.len();
            buf[len - 8..len - 4].copy_from_slice(&(fl as u32).to_le_bytes());
            buf[len - 4..len].copy_from_slice(b"PAR1");
        }
        let mut cur = Cursor::new(&buf);
        let _ = read_parquet_metadata(&mut cur);
        let _ = read_parquet_fields(&mut cur, &fields);

        let mut cr1 = CompactReader::new(&buf);
        let _ = cr1.read_file_metadata();
        let mut cr2 = CompactReader::new(&buf);
        let _ = cr2.read_page_header();

        let bw = (rng.next_u64() % 35) as u8;
        let count = (rng.next_u64() % 128) as usize;
        let _ = decode_rle_hybrid(&buf, bw, count);
        let _ = snappy_decompress(&buf, count, 64 * 1024);
        let _ = decode_delta_binary_packed_values(ColDecodeSpec::Int32, &buf, count);
        let _ = decode_delta_binary_packed_values(ColDecodeSpec::Int64, &buf, count);
        let _ = decode_delta_length_byte_array_values(ColDecodeSpec::Bytes, &buf, count);
        let _ = decode_delta_byte_array_values(ColDecodeSpec::Text, &buf, count);
        let _ = decode_delta_byte_array_values(ColDecodeSpec::DecimalFixed(8, 2), &buf, count);
    }
    Ok(())
}

#[test]
fn fuzz_sqlite_decoder_and_corrupt_files() -> Result<(), Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("dana-fuzz-sqlite-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    let canon = std::fs::canonicalize(&dir)?;
    let db_path = canon.join("fuzz.sqlite");

    let lock = EntryLock {
        row: vec!["id".into()],
        row_trust: Trust::Trusted,
        order: vec!["id".into()],
        order_trust: Trust::Trusted,
        keys: vec![vec!["id".into()]],
        columns: vec![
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
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
        ],
    };
    let cols = vec![
        IrColumn {
            name: "id".into(),
            raw: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        IrColumn {
            name: "amt".into(),
            raw: "amt".into(),
            ty: ScalarTy::optional(Base::Decimal),
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        IrColumn {
            name: "day".into(),
            raw: "day".into(),
            ty: ScalarTy::optional(Base::Date),
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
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
            keys: vec![vec!["id".into()]],
            singleton: false,
        },
        outcome: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
    };
    let source = Source {
        name: "fuzz_sql".into(),
        ty: SourceTy(Adapter::Db("db".into(), "fuzz".into()), ty, None),
        columns: cols,
        keys: vec![vec!["id".into()]],
    };

    {
        let conn = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "CREATE TABLE fuzz (id INTEGER PRIMARY KEY NOT NULL, amt TEXT, day DATE);
             INSERT INTO fuzz VALUES (1, 'bad_dec', '2026-01-01');
             INSERT INTO fuzz VALUES (2, 1.5, 'bad-date');",
        )?;
        assert!(verify_sqlite_table_lock(&conn, "fuzz", &lock).is_ok());
    }
    let err = stream_sqlite_source(
        &db_path,
        DbEngine::Sqlite,
        "fuzz",
        &lock,
        &source,
        &mut |_| Ok(()),
    );
    assert!(err.is_err());

    let mut rng = Rng(0xDADA_5EED_0004);
    for _ in 0..200usize {
        let corrupt = canon.join("corrupt.sqlite");
        std::fs::write(&corrupt, rng.gen_bytes(512))?;
        let _ = stream_sqlite_source(
            &corrupt,
            DbEngine::Sqlite,
            "fuzz",
            &lock,
            &source,
            &mut |_| Ok(()),
        );
    }
    let _ = std::fs::remove_dir_all(&canon);
    Ok(())
}
