#![forbid(unsafe_code)]

#[path = "common/parquet.rs"]
mod parquet_test;
#[path = "common/temp.rs"]
mod temp;

use dana_core::frontend::json::parse as parse_json;
use dana_core::frontend::{check_source, format_source, parse_source};
use dana_core::host::lock::{ColLock, DbEngine, EntryLock, NativeType, parse_lock};
use dana_core::host::lock_fmt::format_lock;
use dana_core::host::policy::{Policy, parse_policy};
use dana_core::ir::pattern::{match_pattern, valid_pattern};
use dana_core::ir::{
    Adapter, Base, ColGrain, Column as IrColumn, Field, Gen, Grain, Label, Program, Request,
    Result as IrResult, Risk, ScalarTy, Source, SourceTy, TableTy, Trust, decode, encode,
};
use dana_exec::db::postgres::admission::pg_check_proves_float_finite;
use dana_exec::db::postgres::codec::{
    decode_binary_numeric, decode_binary_numeric_i64, decode_pg_cell,
};
use dana_exec::db::sqlite::{
    SqliteConn, SqliteOpenMode, stream_sqlite_source, verify_sqlite_table_lock,
};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::compress::{CompressionKind, StreamDecoder};
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use dana_exec::formats::parquet::reader::{
    parquet_bytes, read_parquet_metadata, stream_parquet_source_budgeted,
};
use dana_exec::mcp::McpConfig;
use dana_exec::mcp::rpc::serve_stdio;
use dana_exec::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE};
use dana_exec::vm::budget::VmMemoryBudget;
use parquet_test::read_parquet_fields;
use std::collections::BTreeSet;
use std::error::Error;
use std::io::{Cursor, Read};
use std::path::PathBuf;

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
        let _ = read_parquet_metadata(parquet_bytes(&buf));
        let _ = read_parquet_fields(parquet_bytes(&buf), &fields);
    }
    Ok(())
}

#[test]
fn fuzz_sqlite_decoder_and_corrupt_files() -> Result<(), Box<dyn Error>> {
    let canon = temp::TempDir::new("fuzz-sqlite")?;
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
    Ok(())
}

fn corpus_files(target: &str) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .ok_or("cannot resolve repo root")?;
    let dir = repo_root.join("fuzz/corpus").join(target);
    let mut out = Vec::new();
    for entry in std::fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.is_file() {
            out.push(path);
        }
    }
    out.sort();
    if out.is_empty() {
        return Err(format!("empty fuzz corpus directory: {}", dir.display()).into());
    }
    Ok(out)
}

#[test]
fn replay_checked_in_fuzz_corpora() -> Result<(), Box<dyn Error>> {
    for path in corpus_files("fuzz_dana_parser")? {
        let data = std::fs::read(&path)?;
        let _ = parse_source(&data);
        let _ = format_source(&data);
        let _ = check_source(&data, &Policy::default(), None);
        if let Ok(text) = std::str::from_utf8(&data)
            && text.len() <= 256
            && valid_pattern(text)
        {
            let _ = match_pattern(text, text);
        }
    }

    for path in corpus_files("fuzz_wire_decoder")? {
        let data = std::fs::read(&path)?;
        if let Ok(req) = decode::<Request>(&data) {
            assert_eq!(decode::<Request>(&encode(&req)), Ok(req));
        }
        if let Ok(prog) = decode::<Program>(&data) {
            assert_eq!(decode::<Program>(&encode(&prog)), Ok(prog));
        }
        if let Ok(res) = decode::<IrResult>(&data) {
            assert_eq!(decode::<IrResult>(&encode(&res)), Ok(res));
        }
    }

    let pq_src = fuzz_source("fuzz.parquet");
    let csv_src = fuzz_source("fuzz.csv");
    let jsonl_src = fuzz_source("fuzz.jsonl");
    let json_src = fuzz_source("fuzz.json");
    let budget = VmMemoryBudget::new(4 * 1024 * 1024);
    for path in corpus_files("fuzz_parquet_reader")? {
        let data = std::fs::read(&path)?;
        let _ = read_parquet_metadata(parquet_bytes(&data));
        let mut sinks = StreamSinks {
            collect_ok: true,
            collect_bad: true,
            on_ok: &mut |_| Ok(()),
            on_bad: &mut |_| Ok(()),
        };
        let _ = stream_parquet_source_budgeted(
            parquet_bytes(&data),
            &pq_src,
            None,
            Some(&budget),
            &mut sinks,
        );
        let _ = stream_csv_source(
            Cursor::new(data.as_slice()),
            &csv_src,
            b',',
            DEFAULT_BATCH_SIZE,
            &mut sinks,
        );
        let _ = stream_jsonl_source(
            Cursor::new(data.as_slice()),
            &jsonl_src,
            DEFAULT_BATCH_SIZE,
            &mut sinks,
        );
        let _ = stream_json_array_source(
            Cursor::new(data.as_slice()),
            &json_src,
            DEFAULT_BATCH_SIZE,
            &mut sinks,
        );
    }

    const OIDS: [u32; 16] = [
        16, 17, 20, 21, 23, 25, 700, 701, 1042, 1043, 1082, 1114, 1184, 1186, 1700, 2950,
    ];
    const BASES: [Base; 9] = [
        Base::Int,
        Base::Decimal,
        Base::Float,
        Base::Bool,
        Base::Text,
        Base::Bytes,
        Base::Date,
        Base::Timestamp,
        Base::Duration,
    ];
    for path in corpus_files("fuzz_postgres_codec")? {
        let data = std::fs::read(&path)?;
        if data.len() < 2 {
            continue;
        }
        let oid = OIDS[usize::from(data[0]) % OIDS.len()];
        let base = BASES[usize::from(data[1] >> 2) % BASES.len()];
        let nullable = (data[1] & 1) != 0;
        let format_code = i16::from((data[1] >> 1) & 1);
        let body = &data[2..];
        let _ = decode_pg_cell(
            oid,
            format_code,
            Some(body),
            "c",
            ScalarTy { base, nullable },
        );
        let _ = decode_binary_numeric(body);
        let _ = decode_binary_numeric_i64(body);
        if let Ok(expr) = std::str::from_utf8(body) {
            let mut checks = BTreeSet::new();
            checks.insert(expr.to_owned());
            let _ = pg_check_proves_float_finite("x", &checks);
        }
    }

    for path in corpus_files("fuzz_host_meta")? {
        let data = std::fs::read(&path)?;
        let _ = parse_policy(&data);
        if let Ok(lock) = parse_lock(&data) {
            let formatted = format_lock(&lock);
            assert!(parse_lock(formatted.as_bytes()).is_ok());
        }
        if let Ok(text) = std::str::from_utf8(&data) {
            let _ = parse_json(text);
        }
    }

    let tmp = temp::TempDir::new("fuzz_mcp_replay")?;
    let mcp_cfg = McpConfig::new(tmp.path.clone(), Policy::default(), None)?;
    for path in corpus_files("fuzz_mcp_jsonrpc")? {
        let data = std::fs::read(&path)?;
        let mut out = Vec::new();
        let _ = serve_stdio(&mcp_cfg, Cursor::new(data), &mut out);
    }
    Ok(())
}
