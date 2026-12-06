#![deny(unsafe_code)]
pub mod crypto;
pub mod sqlite;
pub mod tls;
pub mod zlib;
pub mod zstd;

pub use crypto::{SecretBuf, cleanse, os_random_bytes};
pub use sqlite::{
    SQLITE_AUTH, SqliteConn, SqliteFfiError, SqliteOpenMode, SqliteStmt, SqliteValueType,
    StepResult,
};
pub use tls::{TlsClientConfig, TlsServerAcceptor, TlsStream};
pub use zlib::{GzipReader, GzipWriter, gzip_compress_block, gzip_decompress_block};
pub use zstd::{ZstdReader, ZstdWriter, zstd_compress_block, zstd_decompress_block};
