#![forbid(unsafe_code)]

mod common;
#[path = "common/temp.rs"]
mod temp;

use common::EphemeralPostgres;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::{Policy, parse_policy};
use dana_core::ir::sha256::{hmac_sha256, sha256};
use dana_core::ir::{Base, Payload};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::postgres::auth::{
    base64_decode, base64_encode, parse_scram_server_first, scram_pbkdf2_hmac_sha256,
    verify_scram_server_final,
};
use dana_exec::db::postgres::codec::{
    decode_binary_numeric, decode_pg_binary, decode_pg_text, oid,
};
use dana_exec::db::postgres::wire::{
    parse_data_row, parse_error_response_sanitized, parse_param_description, parse_row_description,
};
use dana_exec::db::{SslMode, parse_postgres_uri, redact_uri_credentials};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use temp::TempDir;

#[test]
fn uri_parsing_redaction_and_fail_closed_defaults() -> Result<(), Box<dyn std::error::Error>> {
    let u = parse_postgres_uri("postgres://alice@db.internal:5433/warehouse")?;
    assert_eq!(u.sslmode, SslMode::VerifyFull);
    assert_eq!(u.host, "db.internal");
    assert_eq!(u.port, 5433);
    assert_eq!(u.user, "alice");
    assert_eq!(u.database, "warehouse");

    let v6 = parse_postgres_uri("postgresql://[::1]:5434/app?sslmode=disable&connect_timeout=5")?;
    assert_eq!(v6.host, "::1");
    assert_eq!(v6.port, 5434);
    assert_eq!(v6.sslmode, SslMode::Disable);
    assert_eq!(v6.connect_timeout_secs, Some(5));

    assert!(parse_postgres_uri("postgres://u@host/db?ssl_mode=verify-full").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db?options=-c%20foo=bar").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db?password=secret").is_err());
    assert!(
        parse_postgres_uri("postgres://u@host/db?sslmode=verify-full&sslmode=disable").is_err()
    );
    assert!(parse_postgres_uri("postgres://u@host/db?sslrootcert=").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db?password_file=").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db?search_path=").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db?connect_timeout=0").is_err());
    assert!(parse_postgres_uri("postgres://u@host:0/db").is_err());
    assert!(parse_postgres_uri("postgres://u@host/db#frag").is_err());
    assert!(
        parse_postgres_uri("postgres://u@host/db?sslmode=require&sslrootcert=/ca.pem").is_err()
    );

    let port_err = parse_postgres_uri("postgres://user:SUPERSECRET_PASS/db")
        .err()
        .unwrap_or_default();
    assert!(!port_err.contains("SUPERSECRET_PASS"));

    assert_eq!(
        redact_uri_credentials("postgres://u:s3cr3t@host:5432/db?password=top&sslmode=verify-full"),
        "postgres://[REDACTED:secret]@host:5432/db?password=[REDACTED:secret]&sslmode=verify-full"
    );

    let mut dbs = BTreeMap::new();
    dbs.insert(
        "Store".to_owned(),
        "postgres://u:TOPSECRET_PW@host:5432/db".to_owned(),
    );
    let cfg = RunConfig {
        file: PathBuf::from("job.dana"),
        policy: Policy::default(),
        lock: None,
        root: None,
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let dbg = format!("{cfg:?}");
    assert!(!dbg.contains("TOPSECRET_PW"));
    assert!(dbg.contains("[REDACTED:secret]"));
    Ok(())
}

#[test]
fn scram_rfc7677_and_adversarial_wire_checks() -> Result<(), Box<dyn std::error::Error>> {
    let client_nonce = "rOprNGfwEbeRWgbNEkqO";
    let server_first =
        "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096";
    let (combined_nonce, salt, iterations) = parse_scram_server_first(server_first, client_nonce)?;
    assert_eq!(iterations, 4096);
    let salted = scram_pbkdf2_hmac_sha256(b"pencil", &salt, iterations);
    let client_key = hmac_sha256(&salted, b"Client Key");
    let stored_key = sha256(&client_key);
    let client_first_bare = "n=user,r=rOprNGfwEbeRWgbNEkqO";
    let client_final_no_proof = format!("c=biws,r={combined_nonce}");
    let auth_msg = format!("{client_first_bare},{server_first},{client_final_no_proof}");
    let client_sig = hmac_sha256(&stored_key, auth_msg.as_bytes());
    let mut client_proof = [0u8; 32];
    for i in 0..32 {
        client_proof[i] = client_key[i] ^ client_sig[i];
    }
    assert_eq!(
        base64_encode(&client_proof),
        "dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ="
    );
    let server_key = hmac_sha256(&salted, b"Server Key");
    let expected_server_sig = hmac_sha256(&server_key, auth_msg.as_bytes());
    let server_final = "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=";
    verify_scram_server_final(server_final, &expected_server_sig)?;
    assert!(
        verify_scram_server_final(
            "v=AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=",
            &expected_server_sig
        )
        .is_err()
    );
    assert!(
        verify_scram_server_final(
            &format!("{server_final},{server_final}"),
            &expected_server_sig
        )
        .is_err()
    );
    assert!(
        verify_scram_server_final(&format!("m=crit,{server_final}"), &expected_server_sig).is_err()
    );

    assert!(parse_scram_server_first("m=crit,r=abc123,s=AAAA,i=4096", "abc").is_err());
    assert!(parse_scram_server_first("r=abc1,r=abc2,s=AAAA,i=4096", "abc").is_err());
    assert!(parse_scram_server_first("r=abc1,s=,i=4096", "abc").is_err());
    assert!(parse_scram_server_first("r=abc1,s=AAAA,i=100", "abc").is_err());
    assert!(parse_scram_server_first("r=abc1,s=AAAA,i=600001", "abc").is_err());
    assert!(parse_scram_server_first("r=wrongprefix,s=AAAA,i=4096", "abc").is_err());
    assert!(parse_scram_server_first("r=abc\x01,s=AAAA,i=4096", "abc").is_err());

    assert!(base64_decode("AA==AAAA").is_err());
    assert!(base64_decode("AB==").is_err());
    assert_eq!(base64_decode("YWJj")?, b"abc");

    let mut err_frame = Vec::new();
    err_frame.extend_from_slice(b"VERROR\0C42601\0MSecret table row leaked\0DKey=(42)\0\0");
    let sanitized = parse_error_response_sanitized(&err_frame);
    assert_eq!(sanitized, "PostgreSQL ERROR [SQLSTATE 42601]");
    assert!(!sanitized.contains("Secret"));
    assert!(!sanitized.contains("Key=(42)"));

    assert!(parse_param_description(&[0, 0, 99]).is_err());
    assert!(parse_row_description(&[0, 0, 99]).is_err());
    assert!(parse_data_row(&[0, 0, 99]).is_err());
    Ok(())
}

#[test]
fn codec_adversarial_edge_cases() -> Result<(), Box<dyn std::error::Error>> {
    let huge_weight_numeric: [u8; 10] =
        [0x00, 0x01, 0x7F, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq!(decode_binary_numeric(&huge_weight_numeric), None);

    let nan_numeric: [u8; 8] = [0x00, 0x00, 0x00, 0x00, 0xC0, 0x00, 0x00, 0x00];
    assert_eq!(decode_binary_numeric(&nan_numeric), None);

    let tiny_neg_numeric: [u8; 10] = [0x00, 0x01, 0xFF, 0xFB, 0x40, 0x00, 0x00, 0x12, 0x00, 0x64];
    assert_eq!(decode_binary_numeric(&tiny_neg_numeric), Some(-1));

    let too_precise_numeric: [u8; 10] =
        [0x00, 0x01, 0xFF, 0xFB, 0x00, 0x00, 0x00, 0x13, 0x00, 0x0A];
    assert_eq!(decode_binary_numeric(&too_precise_numeric), None);

    assert_eq!(
        decode_pg_text(
            oid::NUMERIC,
            b"1.00000000000000000000",
            "amt",
            Base::Decimal
        )?,
        Payload::Decimal(1_000_000_000_000_000_000)
    );
    assert!(decode_pg_text(oid::NUMERIC, b"1.0000000000000000001", "amt", Base::Decimal).is_err());
    assert!(decode_pg_text(oid::NUMERIC, b"123.", "n", Base::Int).is_err());

    assert!(decode_pg_text(oid::INT8, b"9007199254740993", "f", Base::Float).is_err());
    assert_eq!(
        decode_pg_text(oid::INT8, b"9007199254740992", "f", Base::Float)?,
        Payload::Float(9_007_199_254_740_992.0f64.to_bits())
    );

    assert!(decode_pg_text(oid::INTERVAL, b"", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"01:02:03.123456abc", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"01:02:03.1234567", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"01:-02:03", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"01:02:-03", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"1 daylight", "d", Base::Duration).is_err());
    assert!(decode_pg_text(oid::INTERVAL, b"1 mon", "d", Base::Duration).is_err());
    assert_eq!(
        decode_pg_text(
            oid::INTERVAL,
            b"2 days 03:04:05.123456",
            "d",
            Base::Duration
        )?,
        Payload::Duration(2 * 86_400_000_000 + (3 * 3600 + 4 * 60 + 5) * 1_000_000 + 123_456)
    );

    assert!(decode_pg_text(1042, b"abc ", "c", Base::Text).is_err());
    assert!(decode_pg_binary(1042, b"abc ", "c", Base::Text).is_err());
    assert_eq!(
        decode_pg_text(oid::INT2, b"-32768", "s", Base::Int)?,
        Payload::Int(-32768)
    );
    assert_eq!(
        decode_pg_binary(oid::INT2, &(-32768i16).to_be_bytes(), "s", Base::Int)?,
        Payload::Int(-32768)
    );

    let timed = parse_postgres_uri(
        "postgres://alice@db.internal:5433/warehouse?connect_timeout=5&io_timeout=120",
    )?;
    assert_eq!(timed.connect_timeout_secs, Some(5));
    assert_eq!(timed.io_timeout_secs, Some(120));
    assert!(
        parse_postgres_uri("postgres://alice@db.internal:5433/warehouse?io_timeout=0").is_err()
    );
    assert!(
        parse_postgres_uri("postgres://alice@db.internal:5433/warehouse?io_timeout=abc").is_err()
    );
    Ok(())
}

#[test]
fn postgres_source_aliasing_search_path_and_default_schema()
-> Result<(), Box<dyn std::error::Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip().map_err(std::io::Error::other)? else {
        return Ok(());
    };
    let base_uri = pg.uri_verify_full();
    let mut client = PostgresClient::connect(&parse_postgres_uri(&base_uri)?)?;
    client.execute("CREATE SCHEMA s1", &[])?;
    client.execute("CREATE SCHEMA s2", &[])?;
    client.execute(
        "CREATE TABLE public.t (id BIGINT PRIMARY KEY NOT NULL)",
        &[],
    )?;
    client.execute("INSERT INTO public.t VALUES (1)", &[])?;
    client.execute("CREATE TABLE s1.t (id BIGINT PRIMARY KEY NOT NULL)", &[])?;
    client.execute("INSERT INTO s1.t VALUES (10)", &[])?;
    client.execute(
        "CREATE TABLE s2.only_s2 (id BIGINT PRIMARY KEY NOT NULL)",
        &[],
    )?;
    client.execute("INSERT INTO s2.only_s2 VALUES (20)", &[])?;

    let dir = TempDir::new("pg-alias")?;

    let job_def = dir.join("alias_default.dana");
    fs::write(
        &job_def,
        br#"
schema R { id: Int key(.id) }
source a = db(Store, "t") as R
source b = db(Store, "public.t") as R
pipeline ca = a |> summarize(n: count())
pipeline cb = b |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
    )?;
    let pol_def =
        parse_policy(b"allow read db Store \"t\" []\nallow read db Store \"public.t\" []\n")
            .map_err(|e| e.to_string())?;
    let lock_def = parse_lock(
        b"database Store postgres\ntable \"public.t\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\ntable \"t\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let mut dbs = BTreeMap::new();
    dbs.insert("Store".to_owned(), base_uri.clone());
    let cfg_def = RunConfig {
        file: job_def.clone(),
        policy: pol_def.clone(),
        lock: Some(lock_def.clone()),
        root: None,
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let Err(err_def) = run_with_config(&cfg_def) else {
        return Err("default search_path alias t vs public.t must fail".into());
    };
    assert!(
        err_def.contains("alias the same PostgreSQL table"),
        "err={err_def}"
    );

    let sp_s1_s2 = format!("{base_uri}&search_path=s1,s2");
    let mut dbs_ok = BTreeMap::new();
    dbs_ok.insert("Store".to_owned(), sp_s1_s2.clone());
    let cfg_distinct = RunConfig {
        file: job_def,
        policy: pol_def,
        lock: Some(lock_def),
        root: None,
        db_bindings: dbs_ok,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let out_distinct = run_with_config(&cfg_distinct)?;
    assert_eq!(out_distinct, "== out ==\ntot\n2\n");

    let job_sp = dir.join("alias_search_path.dana");
    fs::write(
        &job_sp,
        br#"
schema R { id: Int key(.id) }
source a = db(Store, "only_s2") as R
source b = db(Store, "s2.only_s2") as R
pipeline ca = a |> summarize(n: count())
pipeline cb = b |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
    )?;
    let pol_sp = parse_policy(
        b"allow read db Store \"only_s2\" []\nallow read db Store \"s2.only_s2\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let lock_sp = parse_lock(
        b"database Store postgres\ntable \"only_s2\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\ntable \"s2.only_s2\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let mut dbs_sp = BTreeMap::new();
    dbs_sp.insert("Store".to_owned(), sp_s1_s2);
    let cfg_sp = RunConfig {
        file: job_sp,
        policy: pol_sp,
        lock: Some(lock_sp),
        root: None,
        db_bindings: dbs_sp,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let Err(err_sp) = run_with_config(&cfg_sp) else {
        return Err("multi-schema search_path alias only_s2 vs s2.only_s2 must fail".into());
    };
    assert!(
        err_sp.contains("alias the same PostgreSQL table"),
        "err={err_sp}"
    );

    client.execute(
        "CREATE TABLE part_dst (id BIGINT PRIMARY KEY NOT NULL, note BIGINT NOT NULL) PARTITION BY RANGE (id)",
        &[],
    )?;
    client.execute("CREATE TABLE part_dst_p PARTITION OF part_dst DEFAULT", &[])?;
    client.execute(
        "CREATE UNIQUE INDEX part_dst_p_note_uk ON part_dst_p (note)",
        &[],
    )?;
    client.execute("INSERT INTO part_dst VALUES (1, 10)", &[])?;

    let job_part = dir.join("alias_partition.dana");
    fs::write(
        &job_part,
        br#"
schema R { id: Int key(.id) }
source a = db(Store, "part_dst") as R
source b = db(Store, "part_dst_p") as R
pipeline ca = a |> summarize(n: count())
pipeline cb = b |> summarize(n: count())
pipeline u = ca |> union(cb) |> summarize(tot: sum(.n))
sink out = stdout from u
"#,
    )?;
    let pol_part = parse_policy(
        b"allow read db Store \"part_dst\" []\nallow read db Store \"part_dst_p\" []\nallow write db Store \"part_dst\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let lock_part = parse_lock(
        b"database Store postgres\ntable \"part_dst\" {\n  row []\n  order []\n  id: bigint []\n  note: bigint []\n  key(.id)\n}\ntable \"part_dst_p\" {\n  row []\n  order []\n  id: bigint []\n  note: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let mut dbs_part = BTreeMap::new();
    dbs_part.insert("Store".to_owned(), base_uri);
    let cfg_part = RunConfig {
        file: job_part,
        policy: pol_part.clone(),
        lock: Some(lock_part.clone()),
        root: None,
        db_bindings: dbs_part.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let Err(err_part) = run_with_config(&cfg_part) else {
        return Err("partition parent + child alias must fail".into());
    };
    assert!(
        err_part.contains("alias the same PostgreSQL table"),
        "err={err_part}"
    );

    let job_up_part = dir.join("upsert_part_uk.dana");
    fs::write(
        &job_up_part,
        br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "part_dst") as R
sink out = db_upsert(Store, "part_dst", key: .id, allows: []) from s
"#,
    )?;
    let cfg_up_part = RunConfig {
        file: job_up_part,
        policy: pol_part,
        lock: Some(lock_part),
        root: None,
        db_bindings: dbs_part.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let Err(err_up_part) = run_with_config(&cfg_up_part) else {
        return Err("partition-local UNIQUE(note) absent from lock must fail upsert".into());
    };
    assert!(
        err_up_part.contains("unique constraint (note) absent from schema.lock"),
        "err={err_up_part}"
    );

    client.execute(
        "CREATE VIEW public.t_view AS SELECT id FROM public.t WHERE id > 0",
        &[],
    )?;
    let job_view_alias = dir.join("alias_view.dana");
    fs::write(
        &job_view_alias,
        br#"
schema Base { id: Int key(.id) }
schema ViewRow { id: Int? }
source base = db(Store, "t") as Base
source vw = db(Store, "t_view") as ViewRow
pipeline p_base = base |> sort(asc(.id))
pipeline p_vw = vw |> summarize(n: count())
sink out_base = stdout from p_base
sink out_vw = stdout from p_vw
"#,
    )?;
    let pol_view =
        parse_policy(b"allow read db Store \"t\" []\nallow read db Store \"t_view\" []\n")
            .map_err(|e| e.to_string())?;
    let lock_view = parse_lock(
        b"database Store postgres\ntable \"t\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\ntable \"t_view\" {\n  row []\n  order []\n  id: bigint ? []\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let cfg_view = RunConfig {
        file: job_view_alias,
        policy: pol_view,
        lock: Some(lock_view),
        root: None,
        db_bindings: dbs_part,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    for pushdown in [true, false] {
        let err = run_with_config_opts(&cfg_view, pushdown)
            .err()
            .ok_or("reading base table and view over it in one job must fail")?;
        assert!(
            err.contains("alias the same PostgreSQL table"),
            "pushdown={pushdown} err={err}"
        );
    }

    Ok(())
}
