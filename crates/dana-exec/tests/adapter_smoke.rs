#![forbid(unsafe_code)]

#[path = "common/temp.rs"]
mod temp;

use dana_core::host::lock::{NativeType, parse_lock};
use dana_core::host::lock_fmt::format_lock;
use dana_exec::db::sqlite::{SQLITE_AUTH, SqliteConn, SqliteOpenMode, SqliteValueType};
use dana_exec::db::{PgChannelBinding, SslMode, parse_postgres_uri};
use dana_exec::formats::compress::{
    GzipReader, GzipWriter, ZstdReader, ZstdWriter, gzip_compress_block, gzip_decompress_block,
    zstd_compress_block, zstd_decompress_block,
};
use dana_exec::secret::{SecretBuf, cleanse, os_random_bytes};
use std::io::{Cursor, Read, Write};
use temp::TempDir;

#[test]
fn sqlite_bundled_security_hooks_and_extensions() -> Result<(), Box<dyn std::error::Error>> {
    assert!(SqliteConn::libversion().starts_with("3."));
    let mut conn = SqliteConn::open_in_memory()?;
    conn.execute_batch(
        "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL, v TEXT NOT NULL, b BLOB NOT NULL);\
         CREATE VIRTUAL TABLE t_fts USING fts5(body);\
         CREATE VIRTUAL TABLE t_rtree USING rtree(id, min_x, max_x);",
    )?;
    {
        let mut ins = conn.prepare("INSERT INTO t (id, v, b) VALUES (?, ?, ?)")?;
        ins.bind_int64(1, 10)?;
        ins.bind_text(2, "hello")?;
        ins.bind_blob(3, &[1, 2, 3])?;
        ins.execute()?;
        ins.clear_bindings();
        ins.bind_int64(1, 20)?;
        ins.bind_text(2, "world")?;
        ins.bind_blob(3, &[])?;
        ins.execute()?;
    }

    conn.set_read_authorizer(true)?;
    {
        let mut sel = conn.prepare("SELECT id, v, b FROM t ORDER BY id")?;
        assert_eq!(sel.column_count(), 3);
        assert_eq!(sel.column_name(0).as_deref(), Some("id"));
        let mut rows = sel.query();
        let r1 = rows.next_row()?.ok_or("row 1")?;
        assert_eq!(r1.column_type(0), SqliteValueType::Integer);
        assert_eq!(r1.column_int64(0), 10);
        assert_eq!(r1.column_text(1)?, "hello");
        assert_eq!(r1.column_blob(2)?, vec![1, 2, 3]);
        let r2 = rows.next_row()?.ok_or("row 2")?;
        assert_eq!(r2.column_int64(0), 20);
        assert_eq!(r2.column_text(1)?, "world");
        assert_eq!(r2.column_blob(2)?, Vec::<u8>::new());
        assert!(rows.next_row()?.is_none());
    }
    assert!(matches!(conn.prepare("DELETE FROM t"), Err(ref e) if e.code == SQLITE_AUTH));
    assert!(conn.prepare("SELECT load_extension('x')").is_err());
    assert!(conn.prepare("ATTACH DATABASE ':memory:' AS x").is_err());
    conn.set_read_authorizer(false)?;
    let load_ext_exec = conn
        .prepare("SELECT load_extension('x')")
        .and_then(|mut s| s.query().next_row().map(|_| ()));
    assert!(
        load_ext_exec.is_err(),
        "load_extension must fail at runtime"
    );

    let dir = TempDir::new("sqlite-nofollow")?;
    let real_db = dir.join("real.sqlite");
    {
        let disk = SqliteConn::open_nofollow(
            real_db.to_str().ok_or("utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        disk.execute_batch("CREATE TABLE k (x INTEGER);")?;
    }
    #[cfg(unix)]
    {
        let link_db = dir.join("link.sqlite");
        std::os::unix::fs::symlink(&real_db, &link_db)?;
        assert!(
            SqliteConn::open_nofollow(link_db.to_str().ok_or("utf8")?, SqliteOpenMode::ReadOnly)
                .is_err()
        );
    }
    assert!(SqliteConn::open_nofollow("file:test.db", SqliteOpenMode::ReadOnly).is_err());
    assert!(SqliteConn::open_nofollow(":memory:", SqliteOpenMode::ReadOnly).is_err());
    Ok(())
}

#[test]
fn compression_gzip_and_zstd_streams_blocks_and_bomb_caps() -> Result<(), Box<dyn std::error::Error>>
{
    let payload = b"dana v2 safe crate compression roundtrip payload ".repeat(256);

    let mut gz_buf = Vec::new();
    {
        let mut w = GzipWriter::new(&mut gz_buf)?;
        w.write_all(&payload)?;
        w.finish()?;
    }
    let mut gz_out = Vec::new();
    GzipReader::new(Cursor::new(&gz_buf))?.read_to_end(&mut gz_out)?;
    assert_eq!(gz_out, payload);

    let mut multi_gz = gz_buf.clone();
    multi_gz.extend_from_slice(&gz_buf);
    let mut multi_out = Vec::new();
    GzipReader::new(Cursor::new(&multi_gz))?.read_to_end(&mut multi_out)?;
    assert_eq!(multi_out.len(), payload.len() * 2);

    assert!(
        GzipReader::new(Cursor::new(&[]))?
            .read_to_end(&mut Vec::new())
            .is_err()
    );
    let gz_block = gzip_compress_block(&payload, 6)?;
    assert_eq!(gzip_decompress_block(&gz_block, payload.len())?, payload);
    assert!(gzip_decompress_block(&gz_block, 16).is_err());

    let mut zst_buf = Vec::new();
    {
        let mut w = ZstdWriter::new(&mut zst_buf)?;
        w.write_all(&payload)?;
        w.finish()?;
    }
    let mut zst_out = Vec::new();
    ZstdReader::new(Cursor::new(&zst_buf))?.read_to_end(&mut zst_out)?;
    assert_eq!(zst_out, payload);

    assert!(
        ZstdReader::new(Cursor::new(&[]))?
            .read_to_end(&mut Vec::new())
            .is_err()
    );
    let zst_block = zstd_compress_block(&payload, 3)?;
    assert_eq!(
        zstd_decompress_block(&zst_block, payload.len(), payload.len())?,
        payload
    );
    assert!(zstd_decompress_block(&zst_block, payload.len(), 16).is_err());
    assert!(zstd_decompress_block(&zst_block, payload.len() + 1, payload.len() + 1).is_err());
    Ok(())
}

#[test]
fn secrets_zeroize_getrandom_pg_uri_and_bpchar_lock() -> Result<(), Box<dyn std::error::Error>> {
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    os_random_bytes(&mut a)?;
    os_random_bytes(&mut b)?;
    assert_ne!(a, b);
    cleanse(&mut a);
    assert_eq!(a, [0u8; 32]);

    let sec = SecretBuf::new(b"top-secret-value".to_vec());
    assert_eq!(format!("{sec:?}"), "SecretBuf([REDACTED])");
    assert_eq!(sec.len(), 16);

    let uri = parse_postgres_uri(
        "postgres://u@db.example:5432/app?sslmode=verify-full&channel_binding=require",
    )?;
    assert_eq!(uri.sslmode, SslMode::VerifyFull);
    assert_eq!(uri.channel_binding, PgChannelBinding::Require);
    assert!(
        parse_postgres_uri("postgres://u@db.example:5432/app?sslmode=verify-full&sslcert=/a")
            .is_err()
    );

    let lock = parse_lock(
        br#"database Store postgres
table "codes" {
  row []
  order []
  code: bpchar(4) [trusted]
  raw_code: bpchar [trusted]
}
"#,
    )?;
    let entry = lock.lookup_db("Store", "codes").ok_or("codes")?;
    assert_eq!(
        entry.col("code").ok_or("code")?.native_type,
        NativeType::BpcharSized(4)
    );
    assert_eq!(
        entry.col("raw_code").ok_or("raw")?.native_type,
        NativeType::Bpchar
    );
    assert!(
        entry
            .col("code")
            .ok_or("code")?
            .native_type
            .narrows_postgres_write()
    );
    assert!(
        entry
            .col("raw_code")
            .ok_or("raw")?
            .native_type
            .narrows_postgres_write()
    );
    let formatted = format_lock(&lock);
    assert_eq!(parse_lock(formatted.as_bytes())?, lock);
    Ok(())
}
