#![forbid(unsafe_code)]

use dana_exec::ffi::{
    GzipReader, GzipWriter, SQLITE_AUTH, SecretBuf, SqliteConn, SqliteOpenMode, StepResult,
    ZstdReader, ZstdWriter, cleanse, gzip_compress_block, gzip_decompress_block, os_random_bytes,
    zstd_compress_block, zstd_decompress_block,
};
use std::io::{Cursor, Read, Write};

#[test]
fn sqlite_ffi_version_authorizer_and_nofollow() -> Result<(), Box<dyn std::error::Error>> {
    assert!(SqliteConn::libversion().starts_with("3.54."));
    let conn = SqliteConn::open_in_memory()?;
    conn.execute_batch(
        "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL, v TEXT NOT NULL, b BLOB NOT NULL);",
    )?;
    assert!(conn.execute_batch("SELECT 1;\0SELECT 2;").is_err());
    {
        let mut ins = conn.prepare("INSERT INTO t (id, v, b) VALUES (?, ?, ?)")?;
        ins.bind_int64(1, 42)?;
        ins.bind_text(2, "hello")?;
        ins.bind_blob(3, &[0xde, 0xad, 0xbe, 0xef])?;
        assert_eq!(ins.step()?, StepResult::Done);
        ins.reset()?;
        ins.clear_bindings()?;
        ins.bind_int64(1, 43)?;
        ins.bind_text(2, "")?;
        ins.bind_blob(3, &[])?;
        assert_eq!(ins.step()?, StepResult::Done);
    }
    conn.set_read_authorizer(true)?;
    {
        let mut sel = conn.prepare("SELECT id, v, b FROM t ORDER BY id")?;
        assert!(sel.column_text(1).is_err());
        assert!(sel.column_blob(2).is_err());
        assert_eq!(sel.column_int64(0), 0);
        assert_eq!(sel.step()?, StepResult::Row);
        assert!(sel.column_text(99).is_err());
        assert!(sel.column_blob(99).is_err());
        assert_eq!(sel.column_int64(0), 42);
        assert_eq!(sel.column_text(1)?, "hello");
        assert_eq!(sel.column_blob(2)?, vec![0xde, 0xad, 0xbe, 0xef]);
        assert_eq!(sel.step()?, StepResult::Row);
        assert_eq!(sel.column_int64(0), 43);
        assert_eq!(sel.column_text(1)?, "");
        assert_eq!(sel.column_blob(2)?, Vec::<u8>::new());
        assert_eq!(sel.step()?, StepResult::Done);
        assert!(sel.column_text(1).is_err());
        assert!(sel.column_blob(2).is_err());
    }
    let blocked = conn.prepare("DELETE FROM t");
    assert_eq!(blocked.err().map(|e| e.code), Some(SQLITE_AUTH));
    conn.set_read_authorizer(false)?;

    let dir = std::env::temp_dir().join(format!("dana-ffi-sqlite-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    let dir = std::fs::canonicalize(&dir)?;
    let real_db = dir.join("real.db");
    let link_db = dir.join("link.db");
    {
        let disk = SqliteConn::open_nofollow(
            real_db.to_str().ok_or("utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        disk.execute_batch("CREATE TABLE k (id INTEGER PRIMARY KEY NOT NULL);")?;
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&real_db, &link_db)?;
        assert!(
            SqliteConn::open_nofollow(link_db.to_str().ok_or("utf8")?, SqliteOpenMode::ReadOnly)
                .is_err()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn gzip_and_zstd_roundtrip_and_bomb_rejection() -> Result<(), Box<dyn std::error::Error>> {
    let payload = b"dana-streaming-payload-0123456789".repeat(512);

    let mut gz_buf = Vec::new();
    {
        let mut w = GzipWriter::new(&mut gz_buf)?;
        w.write_all(&payload)?;
        w.finish()?;
    }
    let mut gz_out = Vec::new();
    GzipReader::new(Cursor::new(&gz_buf))?.read_to_end(&mut gz_out)?;
    assert_eq!(gz_out, payload);

    let gz_blk = gzip_compress_block(&payload, 6)?;
    assert_eq!(gzip_decompress_block(&gz_blk, payload.len())?, payload);
    assert!(gzip_decompress_block(&gz_blk, payload.len() - 1).is_err());
    assert!(gzip_decompress_block(&gz_blk[..gz_blk.len() - 3], payload.len()).is_err());
    let raw_zlib_empty = [0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert!(gzip_decompress_block(&raw_zlib_empty, 16).is_err());

    let mut zst_buf = Vec::new();
    {
        let mut w = ZstdWriter::new(&mut zst_buf)?;
        w.write_all(&payload)?;
        w.finish()?;
    }
    let mut zst_out = Vec::new();
    ZstdReader::new(Cursor::new(&zst_buf))?.read_to_end(&mut zst_out)?;
    assert_eq!(zst_out, payload);

    let zst_blk = zstd_compress_block(&payload, 3)?;
    assert_eq!(
        zstd_decompress_block(&zst_blk, payload.len(), payload.len())?,
        payload
    );
    assert!(zstd_decompress_block(&zst_blk, payload.len(), payload.len() - 1).is_err());
    assert!(
        zstd_decompress_block(&zst_blk[..zst_blk.len() - 3], payload.len(), payload.len()).is_err()
    );
    Ok(())
}

#[test]
fn crypto_random_and_cleanse() -> Result<(), Box<dyn std::error::Error>> {
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    os_random_bytes(&mut a)?;
    os_random_bytes(&mut b)?;
    assert_ne!(a, [0u8; 32]);
    assert_ne!(a, b);
    cleanse(&mut a);
    assert_eq!(a, [0u8; 32]);
    let sec = SecretBuf::new(b.to_vec());
    assert_eq!(sec.len(), 32);
    assert!(!sec.is_empty());
    assert_eq!(sec.as_bytes(), &b);
    assert_eq!(format!("{sec:?}"), "SecretBuf([REDACTED])");
    Ok(())
}
