#![forbid(unsafe_code)]

mod common;
#[path = "common/temp.rs"]
mod temp;
#[path = "common/test_tls.rs"]
mod test_tls;

use common::{EphemeralPostgres, generate_self_signed_cert, set_mode_0600};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Payload, Risk, ScalarTy};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::postgres::tls::build_rustls_client_config;
use dana_exec::db::postgres::upsert::PostgresUpsertTx;
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::runtime::{RunConfig, run_with_config};
use dana_exec::vm::batch::BatchBuilder;
use rustls::{ClientConnection, StreamOwned};
use rustls_pki_types::ServerName;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use temp::TempDir;

#[test]
fn tls_loopback_handshake_and_hostname_verification() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TempDir::new("tls-unit")?;
    let cert = dir.join("cert.pem");
    let key = dir.join("key.pem");
    generate_self_signed_cert(&cert, &key)?;

    let acceptor = test_tls::TestTlsServer::new(cert.clone(), key);
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let addr = listener.local_addr()?;

    let server = thread::spawn(move || -> Result<(), String> {
        for i in 0..5 {
            let (tcp, _) = listener.accept().map_err(|e| e.to_string())?;
            let _ = acceptor.serve(tcp, |tls| {
                if i == 4 {
                    thread::sleep(Duration::from_millis(300));
                    return;
                }
                let mut buf = [0u8; 4];
                if tls.read_exact(&mut buf).is_ok() {
                    let _ = tls.write_all(&buf);
                }
            });
        }
        Ok(())
    });

    let connect_rustls =
        |host: &str,
         ca: Option<&std::path::Path>,
         read_timeout: Option<Duration>|
         -> Result<StreamOwned<ClientConnection, TcpStream>, Box<dyn std::error::Error>> {
            let mut uri_str = format!(
                "postgres://u@127.0.0.1:{}/db?sslmode=verify-full",
                addr.port()
            );
            if let Some(ca_path) = ca {
                uri_str.push_str(&format!("&sslrootcert={}", ca_path.display()));
            }
            let cfg = Arc::new(build_rustls_client_config(&parse_postgres_uri(&uri_str)?)?);
            let conn = ClientConnection::new(cfg, ServerName::try_from(host.to_owned())?)?;
            let tcp = TcpStream::connect(addr)?;
            tcp.set_read_timeout(Some(Duration::from_secs(5)))?;
            let mut stream = StreamOwned::new(conn, tcp);
            while stream.conn.is_handshaking() {
                stream.conn.complete_io(&mut stream.sock)?;
            }
            stream.sock.set_read_timeout(read_timeout)?;
            Ok(stream)
        };

    for (host, msg) in [("localhost", b"ping"), ("127.0.0.1", b"ipv4")] {
        let mut stream = connect_rustls(host, Some(&cert), None)?;
        stream.write_all(msg)?;
        let mut resp = [0u8; 4];
        stream.read_exact(&mut resp)?;
        assert_eq!(&resp, msg);
    }
    assert!(connect_rustls("wrong.example.org", Some(&cert), None).is_err());
    assert!(connect_rustls("localhost", None, None).is_err());
    {
        let mut stream = connect_rustls("localhost", Some(&cert), Some(Duration::from_millis(50)))?;
        let mut buf = [0u8; 4];
        assert!(stream.read(&mut buf).is_err());
    }

    assert!(ServerName::try_from("".to_owned()).is_err());

    let _ = server.join();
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

    let uri_ca = parse_postgres_uri(&pg.uri_with_host_and_sslmode("127.0.0.1", "verify-ca"))?;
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
        ScalarTy::required(Base::Int),
        ScalarTy::required(Base::Decimal),
        ScalarTy::required(Base::Float),
        ScalarTy::required(Base::Bool),
        ScalarTy::required(Base::Text),
        ScalarTy::required(Base::Bytes),
        ScalarTy::required(Base::Date),
        ScalarTy::required(Base::Timestamp),
        ScalarTy::required(Base::Duration),
        ScalarTy::optional(Base::Text),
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
    let field = |name: &str| Field {
        name: name.to_owned(),
        ty: ScalarTy::required(Base::Int),
        label: dana_core::ir::check::bottom(),
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    };
    let fields = vec![field("tenant_id"), field("item_id"), field("qty")];
    let keys = vec!["tenant_id".to_owned(), "item_id".to_owned()];

    {
        let mut tx = PostgresUpsertTx::begin(&uri_full, "comp_items", comp_entry, &fields, &keys)?;
        let mut bb = BatchBuilder::new(vec![ScalarTy::required(Base::Int); 3], 16);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(10), Payload::Int(5)]);
        bb.push_payloads(&[Payload::Int(1), Payload::Int(20), Payload::Int(8)]);
        if let Some(batch) = bb.flush() {
            tx.write_batch(&batch)?;
        }
        tx.commit()?;
    }

    {
        let mut tx = PostgresUpsertTx::begin(&uri_full, "comp_items", comp_entry, &fields, &keys)?;
        let mut bb = BatchBuilder::new(vec![ScalarTy::required(Base::Int); 3], 16);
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
        let mut bb = BatchBuilder::new(vec![ScalarTy::required(Base::Int); 3], 16);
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
        &[ScalarTy::required(Base::Int); 3],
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
    let db_bindings = BTreeMap::from([("Store".to_owned(), pg.uri_verify_full())]);
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(comp_lock),
        root: None,
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let _ = run_with_config(&cfg)?;

    let mut after_rows = Vec::new();
    client.query_batches(
        "SELECT tenant_id, item_id, qty FROM comp_items ORDER BY tenant_id, item_id",
        &[],
        &[ScalarTy::required(Base::Int); 3],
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

    client.execute(
        "CREATE TABLE dur_tbl (id BIGINT PRIMARY KEY NOT NULL, span INTERVAL NOT NULL)",
        &[],
    )?;
    let dur_lock = parse_lock(
        br#"database Store postgres
table "dur_tbl" {
  row []
  order []
  id: bigint []
  span: duration_us []
  key(.id)
}
"#,
    )?;
    let dur_entry = dur_lock
        .lookup_db("Store", "dur_tbl")
        .ok_or("missing lock")?;
    let dur_fields = vec![
        field("id"),
        Field {
            name: "span".to_owned(),
            ty: ScalarTy {
                base: Base::Duration,
                nullable: false,
            },
            label: dana_core::ir::check::bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
    ];
    {
        let mut tx = PostgresUpsertTx::begin(
            &uri_full,
            "dur_tbl",
            dur_entry,
            &dur_fields,
            &["id".to_owned()],
        )?;
        let mut bb = BatchBuilder::new(
            vec![
                ScalarTy::required(Base::Int),
                ScalarTy::required(Base::Duration),
            ],
            8,
        );
        bb.push_payloads(&[Payload::Int(1), Payload::Duration(-90_500_250)]);
        if let Some(batch) = bb.flush() {
            tx.write_batch(&batch)?;
        }
        tx.commit()?;
    }
    let mut dur_out = Vec::new();
    client.query_batches(
        "SELECT id, span FROM dur_tbl",
        &[],
        &[
            ScalarTy::required(Base::Int),
            ScalarTy::required(Base::Duration),
        ],
        &mut |batch| {
            for r in 0..batch.len {
                dur_out.push((batch.cols[0].get_payload(r), batch.cols[1].get_payload(r)));
            }
            Ok(())
        },
    )?;
    assert_eq!(
        dur_out,
        vec![(Payload::Int(1), Payload::Duration(-90_500_250))]
    );

    assert!(
        client
            .query_batches(
                "SELECT '1 mon'::interval",
                &[],
                &[ScalarTy::required(Base::Duration)],
                &mut |_| Ok(())
            )
            .is_err()
    );
    assert!(
        client
            .query_batches(
                "SELECT '1e100000'::numeric",
                &[],
                &[ScalarTy::required(Base::Decimal)],
                &mut |_| Ok(())
            )
            .is_err()
    );
    assert!(
        client
            .query_batches(
                "SELECT 'NaN'::numeric",
                &[],
                &[ScalarTy::required(Base::Decimal)],
                &mut |_| Ok(())
            )
            .is_err()
    );
    assert!(
        client
            .query_batches(
                "CREATE TEMP TABLE no_data_chk (x INT)",
                &[],
                &[ScalarTy::required(Base::Int)],
                &mut |_| Ok(())
            )
            .is_err()
    );
    assert!(
        client
            .query_batches(
                "CREATE TEMP TABLE no_data_chk_empty (x INT)",
                &[],
                &[],
                &mut |_| Ok(())
            )
            .is_err()
    );

    let plpgsql_err = client
        .execute(
            "DO $$ BEGIN RAISE EXCEPTION 'SECRET_PLPGSQL_LEAK'; END $$",
            &[],
        )
        .err()
        .unwrap_or_default();
    assert!(plpgsql_err.contains("P0001"));
    assert!(!plpgsql_err.contains("SECRET_PLPGSQL_LEAK"));

    client.execute(
        "CREATE TABLE cover_tbl (id BIGINT NOT NULL, payload TEXT NOT NULL)",
        &[],
    )?;
    client.execute(
        "CREATE UNIQUE INDEX idx_cover ON cover_tbl (id) INCLUDE (payload)",
        &[],
    )?;
    let cover_lock = parse_lock(
        br#"database Store postgres
table "cover_tbl" {
  row []
  order []
  id: bigint []
  payload: text []
  key(.id)
}
"#,
    )?;
    client.verify_table_lock(
        "cover_tbl",
        cover_lock
            .lookup_db("Store", "cover_tbl")
            .ok_or("missing lock")?,
    )?;

    client.execute(
        "CREATE TABLE defer_tbl (id BIGINT NOT NULL, CONSTRAINT uq_defer UNIQUE (id) DEFERRABLE INITIALLY DEFERRED)",
        &[],
    )?;
    let defer_lock = parse_lock(
        br#"database Store postgres
table "defer_tbl" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#,
    )?;
    assert!(
        client
            .verify_table_lock(
                "defer_tbl",
                defer_lock
                    .lookup_db("Store", "defer_tbl")
                    .ok_or("missing lock")?
            )
            .is_err()
    );

    let introspected = client.introspect_tables(&["public".to_owned()])?;
    let cover_meta = introspected
        .iter()
        .find(|t| t.qualified_name == "cover_tbl")
        .ok_or("missing cover_tbl in introspection")?;
    assert_eq!(cover_meta.unique_keys, vec![vec!["id".to_owned()]]);
    let defer_meta = introspected
        .iter()
        .find(|t| t.qualified_name == "defer_tbl")
        .ok_or("missing defer_tbl in introspection")?;
    assert!(defer_meta.unique_keys.is_empty());

    client.execute("CREATE SCHEMA alt_ns", &[])?;
    client.execute(
        "CREATE TABLE alt_ns.scoped_t (id BIGINT PRIMARY KEY NOT NULL)",
        &[],
    )?;
    let sp_uri = parse_postgres_uri(&format!("{}&search_path=alt_ns", pg.uri_verify_full()))?;
    let mut sp_client = PostgresClient::connect(&sp_uri)?;
    let sp_lock = parse_lock(
        br#"database Store postgres
table "scoped_t" {
  row []
  order []
  id: bigint []
  key(.id)
}
"#,
    )?;
    sp_client.verify_table_lock(
        "scoped_t",
        sp_lock
            .lookup_db("Store", "scoped_t")
            .ok_or("missing lock")?,
    )?;

    let dup_sink_src = r#"schema CompItem {
  tenant_id: Int
  item_id: Int
  qty: Int
  key(.item_id, .tenant_id)
}
source src = db(Store, "comp_items") as CompItem
sink dst1 = db_upsert(Store, "comp_items", key: .tenant_id, .item_id, allows: []) from src
sink dst2 = db_upsert(StoreAlias, "public.comp_items", key: .tenant_id, .item_id, allows: []) from src
"#;
    let dup_path = pg.root.join("dup_pg_sinks.dana");
    fs::write(&dup_path, dup_sink_src)?;
    let dup_lock = parse_lock(
        br#"database Store postgres
table "comp_items" {
  row []
  order []
  tenant_id: bigint []
  item_id: bigint []
  qty: bigint []
  key(.item_id, .tenant_id)
}
database StoreAlias postgres
table "public.comp_items" {
  row []
  order []
  tenant_id: bigint []
  item_id: bigint []
  qty: bigint []
  key(.item_id, .tenant_id)
}
"#,
    )?;
    let dup_policy = parse_policy(
        br#"allow read db Store "comp_items" []
allow write db Store "comp_items" []
allow write db StoreAlias "public.comp_items" []
"#,
    )?;
    let mut dup_cfg = cfg;
    dup_cfg.file = dup_path;
    dup_cfg.policy = dup_policy;
    dup_cfg.lock = Some(dup_lock);
    dup_cfg
        .db_bindings
        .insert("StoreAlias".to_owned(), pg.uri_verify_full());
    let dup_err = run_with_config(&dup_cfg).err().unwrap_or_default();
    assert!(dup_err.contains("multiple db_upsert sinks"));

    Ok(())
}
