#![forbid(unsafe_code)]

mod common;

use common::{EphemeralPostgres, generate_self_signed_cert, set_mode_0600};
use dana::db::postgres::PostgresClient;
use dana::db::postgres::upsert::PostgresUpsertTx;
use dana::db::{SqlParam, parse_postgres_uri};
use dana::ffi::{TlsClientConfig, TlsServerAcceptor, TlsStream};
use dana::host::lock::parse_lock;
use dana::host::policy::parse_policy;
use dana::ir::{Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust};
use dana::runtime::{RunConfig, run_with_config};
use dana::vm::batch::BatchBuilder;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread;

#[test]
fn tls_loopback_handshake_and_hostname_verification() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dana-tls-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let cert = dir.join("cert.pem");
    let key = dir.join("key.pem");
    generate_self_signed_cert(&cert, &key)?;

    let acceptor =
        TlsServerAcceptor::from_pem_files(&cert.to_string_lossy(), &key.to_string_lossy())?;
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let addr = listener.local_addr()?;

    let server = thread::spawn(move || -> Result<(), String> {
        for _ in 0..3 {
            let (tcp, _) = listener.accept().map_err(|e| e.to_string())?;
            if let Ok(mut tls) = acceptor.accept(tcp) {
                let mut buf = [0u8; 4];
                if tls.read_exact(&mut buf).is_ok() {
                    let _ = tls.write_all(&buf);
                }
            }
        }
        Ok(())
    });

    {
        let tcp = TcpStream::connect(addr)?;
        let cfg = TlsClientConfig {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: Some(cert.to_string_lossy().into_owned()),
        };
        let mut stream = TlsStream::connect(tcp, "localhost", &cfg)?;
        stream.write_all(b"ping")?;
        let mut resp = [0u8; 4];
        stream.read_exact(&mut resp)?;
        assert_eq!(&resp, b"ping");
    }

    {
        let tcp = TcpStream::connect(addr)?;
        let cfg = TlsClientConfig {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: Some(cert.to_string_lossy().into_owned()),
        };
        let bad_host = TlsStream::connect(tcp, "wrong.example.org", &cfg);
        assert!(bad_host.is_err());
    }

    {
        let tcp = TcpStream::connect(addr)?;
        let cfg = TlsClientConfig {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: None,
        };
        let untrusted = TlsStream::connect(tcp, "localhost", &cfg);
        assert!(untrusted.is_err());
    }

    let _ = server.join();
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn postgres_tls_scram_all_nine_types_lock_drift_and_upsert()
-> Result<(), Box<dyn std::error::Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };

    let uri_full = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut client = PostgresClient::connect(&uri_full)?;
    assert!(client.is_tls());
    assert_eq!(client.server_param("client_encoding"), Some("UTF8"));

    let uri_ip = parse_postgres_uri(&pg.uri_with_host_and_sslmode("127.0.0.1", "verify-full"))?;
    let ip_client = PostgresClient::connect(&uri_ip)?;
    assert!(ip_client.is_tls());
    drop(ip_client);

    let uri_ca = parse_postgres_uri(&pg.uri_verify_ca())?;
    let ca_client = PostgresClient::connect(&uri_ca)?;
    assert!(ca_client.is_tls());
    drop(ca_client);

    let bad_ca_uri = parse_postgres_uri(&format!(
        "postgres://{}:{}@localhost:{}/{}?sslmode=verify-full",
        pg.user, pg.password, pg.port, pg.database
    ))?;
    assert!(PostgresClient::connect(&bad_ca_uri).is_err());

    let bad_pw_uri = parse_postgres_uri(&format!(
        "postgres://{}:wrong-password@localhost:{}/{}?sslmode=verify-full&sslrootcert={}",
        pg.user,
        pg.port,
        pg.database,
        pg.cert_path.display()
    ))?;
    let pw_err = PostgresClient::connect(&bad_pw_uri).err();
    assert!(pw_err.is_some());

    let secret_pw_path = pg.root.join("pg_secret.txt");
    fs::write(&secret_pw_path, format!("{}\n", pg.password))?;
    set_mode_0600(&secret_pw_path)?;
    let pf_uri = parse_postgres_uri(&format!(
        "postgres://{}@localhost:{}/{}?sslmode=verify-full&sslrootcert={}&password_file={}",
        pg.user,
        pg.port,
        pg.database,
        pg.cert_path.display(),
        secret_pw_path.display()
    ))?;
    let pf_client = PostgresClient::connect(&pf_uri)?;
    assert!(pf_client.is_tls());
    drop(pf_client);

    client.execute(
        "CREATE TABLE all_types (\
            id BIGINT PRIMARY KEY NOT NULL,\
            amt NUMERIC NOT NULL,\
            score DOUBLE PRECISION NOT NULL,\
            active BOOLEAN NOT NULL,\
            label TEXT NOT NULL,\
            raw BYTEA NOT NULL,\
            born DATE NOT NULL,\
            seen TIMESTAMPTZ NOT NULL,\
            dur BIGINT NOT NULL,\
            opt_txt TEXT\
        )",
        &[],
    )?;

    let dec_val: i128 = -123_456_789_012_345_678_901_234_567i128;
    let params = vec![
        SqlParam::Int(7),
        SqlParam::Decimal(dec_val),
        SqlParam::Float((-0.0f64).to_bits()),
        SqlParam::Bool(true),
        SqlParam::Text("dana-utf8-λ".to_owned()),
        SqlParam::Bytes(vec![0x00, 0xde, 0xad, 0xbe, 0xef]),
        SqlParam::Date(20_792),
        SqlParam::Timestamp(1_796_472_000_123_456),
        SqlParam::Duration(-1_250_000),
        SqlParam::Null,
    ];
    client.execute(
        "INSERT INTO all_types (id, amt, score, active, label, raw, born, seen, dur, opt_txt) \
         VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)",
        &params,
    )?;

    let tys = vec![
        ScalarTy(Base::Int, false),
        ScalarTy(Base::Decimal, false),
        ScalarTy(Base::Float, false),
        ScalarTy(Base::Bool, false),
        ScalarTy(Base::Text, false),
        ScalarTy(Base::Bytes, false),
        ScalarTy(Base::Date, false),
        ScalarTy(Base::Timestamp, false),
        ScalarTy(Base::Duration, false),
        ScalarTy(Base::Text, true),
    ];
    let mut batches = Vec::new();
    client.query_batches(
        "SELECT id, amt, score, active, label, raw, born, seen, dur, opt_txt FROM all_types",
        &[],
        &tys,
        &mut |b| {
            batches.push(b);
            Ok(())
        },
    )?;
    assert_eq!(batches.len(), 1);
    let b = &batches[0];
    assert_eq!(b.len, 1);
    assert_eq!(b.cols[0].get_payload(0), Payload::Int(7));
    assert_eq!(b.cols[1].get_payload(0), Payload::Decimal(dec_val));
    assert_eq!(b.cols[2].get_payload(0), Payload::Float(0));
    assert_eq!(b.cols[3].get_payload(0), Payload::Bool(true));
    assert_eq!(
        b.cols[4].get_payload(0),
        Payload::Text("dana-utf8-λ".to_owned())
    );
    assert_eq!(
        b.cols[5].get_payload(0),
        Payload::Bytes(vec![0x00, 0xde, 0xad, 0xbe, 0xef])
    );
    assert_eq!(b.cols[6].get_payload(0), Payload::Date(20_792));
    assert_eq!(
        b.cols[7].get_payload(0),
        Payload::Timestamp(1_796_472_000_123_456)
    );
    assert_eq!(b.cols[8].get_payload(0), Payload::Duration(-1_250_000));
    assert_eq!(b.cols[9].get_payload(0), Payload::None);

    let err_secret = client.execute(
        "INSERT INTO all_types (id, amt, score, active, label, raw, born, seen, dur, opt_txt) \
         VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)",
        &[
            SqlParam::Int(7),
            SqlParam::Decimal(0),
            SqlParam::Float(0),
            SqlParam::Bool(false),
            SqlParam::Text("SUPER_SECRET_LEAK_TOKEN_999".to_owned()),
            SqlParam::Bytes(vec![]),
            SqlParam::Date(0),
            SqlParam::Timestamp(0),
            SqlParam::Duration(0),
            SqlParam::Null,
        ],
    );
    let err_msg = err_secret.err().unwrap_or_default();
    assert!(err_msg.contains("23505"));
    assert!(!err_msg.contains("SUPER_SECRET_LEAK_TOKEN_999"));
    assert!(!err_msg.contains("Key (id)=(7)"));

    let good_lock = parse_lock(
        br#"database Store postgres
table "all_types" {
  row []
  order []
  id: bigint []
  amt: numeric []
  score: double []
  active: boolean []
  label: text [trusted]
  raw: bytea [trusted]
  born: date []
  seen: timestamptz []
  dur: duration_us []
  opt_txt: text? [trusted]
  key(.id)
}
"#,
    )?;
    let entry_lock = good_lock
        .lookup_db("Store", "all_types")
        .ok_or("missing lock")?;
    client.verify_table_lock("all_types", entry_lock)?;

    let bad_null_lock = parse_lock(
        br#"database Store postgres
table "all_types" {
  row []
  order []
  id: bigint []
  amt: numeric? []
  score: double []
  active: boolean []
  label: text [trusted]
  raw: bytea [trusted]
  born: date []
  seen: timestamptz []
  dur: duration_us []
  opt_txt: text? [trusted]
  key(.id)
}
"#,
    )?;
    assert!(
        client
            .verify_table_lock(
                "all_types",
                bad_null_lock
                    .lookup_db("Store", "all_types")
                    .ok_or("missing lock")?
            )
            .is_err()
    );

    client.execute(
        "CREATE TABLE partial_key_tbl (id BIGINT NOT NULL, active BOOLEAN NOT NULL)",
        &[],
    )?;
    client.execute(
        "CREATE UNIQUE INDEX idx_partial ON partial_key_tbl (id) WHERE active",
        &[],
    )?;
    let partial_lock = parse_lock(
        br#"database Store postgres
table "partial_key_tbl" {
  row []
  order []
  id: bigint []
  active: boolean []
  key(.id)
}
"#,
    )?;
    assert!(
        client
            .verify_table_lock(
                "partial_key_tbl",
                partial_lock
                    .lookup_db("Store", "partial_key_tbl")
                    .ok_or("missing lock")?
            )
            .is_err()
    );

    client.execute(
        "CREATE TABLE gen_tbl (id BIGINT PRIMARY KEY NOT NULL, doubled BIGINT GENERATED ALWAYS AS (id * 2) STORED NOT NULL);",
        &[],
    )?;
    let gen_lock = parse_lock(
        br#"database Store postgres
table "gen_tbl" {
  row []
  order []
  id: bigint []
  doubled: bigint []
  key(.id)
}
"#,
    )?;
    assert!(
        client
            .verify_table_lock(
                "gen_tbl",
                gen_lock
                    .lookup_db("Store", "gen_tbl")
                    .ok_or("missing lock")?
            )
            .is_err()
    );

    client.execute(
        "CREATE TABLE comp_items (\
            tenant_id BIGINT NOT NULL,\
            item_id BIGINT NOT NULL,\
            qty BIGINT NOT NULL,\
            PRIMARY KEY (tenant_id, item_id)\
        );",
        &[],
    )?;
    let comp_lock = parse_lock(
        br#"database Store postgres
table "comp_items" {
  row []
  order []
  tenant_id: bigint []
  item_id: bigint []
  qty: bigint []
  key(.item_id, .tenant_id)
}
"#,
    )?;
    let comp_entry = comp_lock
        .lookup_db("Store", "comp_items")
        .ok_or("missing lock")?;
    let field = |name: &str| {
        Field(
            name.to_owned(),
            ScalarTy(Base::Int, false),
            Label(vec![], Trust::Trusted),
            ColGrain(Risk::Current, vec![]),
            Gen::Raw,
        )
    };
    let fields = vec![field("tenant_id"), field("item_id"), field("qty")];
    let keys = vec!["tenant_id".to_owned(), "item_id".to_owned()];

    {
        let mut tx = PostgresUpsertTx::begin(&uri_full, "comp_items", comp_entry, &fields, &keys)?;
        let mut bb = BatchBuilder::new(vec![ScalarTy(Base::Int, false); 3], 16);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(10), Payload::Int(5)]);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(20), Payload::Int(8)]);
        if let Some(batch) = bb.flush() {
            tx.write_batch(&batch)?;
        }
        tx.commit()?;
    }

    {
        let mut tx = PostgresUpsertTx::begin(&uri_full, "comp_items", comp_entry, &fields, &keys)?;
        let mut bb = BatchBuilder::new(vec![ScalarTy(Base::Int, false); 3], 16);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(10), Payload::Int(99)]);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(10), Payload::Int(100)]);
        if let Some(batch) = bb.flush() {
            let dup = tx.write_batch(&batch);
            assert_eq!(
                dup.err().as_deref(),
                Some("duplicate key in db_upsert input")
            );
        }
    }

    {
        let mut tx = PostgresUpsertTx::begin(&uri_full, "comp_items", comp_entry, &fields, &keys)?;
        let mut bb = BatchBuilder::new(vec![ScalarTy(Base::Int, false); 3], 16);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(10), Payload::Int(50)]);
        bb.push_payloads(&[Payload::Int(2), Payload::Int(10), Payload::Int(7)]);
        if let Some(batch) = bb.flush() {
            tx.write_batch(&batch)?;
        }
        tx.commit()?;
    }

    let mut verify_rows = Vec::new();
    client.query_batches(
        "SELECT tenant_id, item_id, qty FROM comp_items ORDER BY tenant_id, item_id",
        &[],
        &[ScalarTy(Base::Int, false); 3],
        &mut |batch| {
            for r in 0..batch.len {
                verify_rows.push((
                    batch.cols[0].get_payload(r),
                    batch.cols[1].get_payload(r),
                    batch.cols[2].get_payload(r),
                ));
            }
            Ok(())
        },
    )?;
    assert_eq!(
        verify_rows,
        vec![
            (Payload::Int(1), Payload::Int(10), Payload::Int(50)),
            (Payload::Int(1), Payload::Int(20), Payload::Int(8)),
            (Payload::Int(2), Payload::Int(10), Payload::Int(7)),
        ]
    );

    let dana_src = r#"schema CompItem {
  tenant_id: Int
  item_id: Int
  qty: Int
  key(.item_id, .tenant_id)
}
source src = db(Store, "comp_items") as CompItem
pipeline bumped = src |> derive(qty: .qty + 1)
sink dst = db_upsert(Store, "comp_items", key: .tenant_id, .item_id, allows: []) from bumped
"#;
    let src_path = pg.root.join("pg_e2e.dana");
    fs::write(&src_path, dana_src)?;
    let policy = parse_policy(
        br#"allow read db Store "comp_items" []
allow write db Store "comp_items" []
"#,
    )?;
    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Store".to_owned(), pg.uri_verify_full());
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(comp_lock),
        root: None,
        db_bindings,
        secret_files: BTreeMap::new(),
        allow_export: false,
        parquet_compression: dana::formats::parquet::ParquetCompression::Zstd,
    };
    let _ = run_with_config(&cfg)?;

    let mut after_rows = Vec::new();
    client.query_batches(
        "SELECT tenant_id, item_id, qty FROM comp_items ORDER BY tenant_id, item_id",
        &[],
        &[ScalarTy(Base::Int, false); 3],
        &mut |batch| {
            for r in 0..batch.len {
                after_rows.push((
                    batch.cols[0].get_payload(r),
                    batch.cols[1].get_payload(r),
                    batch.cols[2].get_payload(r),
                ));
            }
            Ok(())
        },
    )?;
    assert_eq!(
        after_rows,
        vec![
            (Payload::Int(1), Payload::Int(10), Payload::Int(51)),
            (Payload::Int(1), Payload::Int(20), Payload::Int(9)),
            (Payload::Int(2), Payload::Int(10), Payload::Int(8)),
        ]
    );

    Ok(())
}
