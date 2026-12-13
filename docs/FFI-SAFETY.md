# FFI Safety Proofs

Every Rust module outside the five allowlisted leaf FFI modules compiles under `#![forbid(unsafe_code)]` (with `#![deny(unsafe_code)]` and declaration-only contents on the two module tree roots `crates/dana-exec/src/lib.rs` and `crates/dana-exec/src/ffi/mod.rs` because Rust's `E0453` prohibits `#![forbid(unsafe_code)]` on ancestor modules of `#![expect(unsafe_code)]` leaves):

- All `crates/dana-core/src/**` and `crates/dana-core/tests/**` (`#![forbid(unsafe_code)]`, zero external crates, no `build.rs`)
- `crates/dana-exec/build.rs` (`#![forbid(unsafe_code)]`)
- `crates/dana-exec/src/lib.rs` (`#![deny(unsafe_code)]`, module declarations only)
- `crates/dana-exec/src/ffi/mod.rs` (`#![deny(unsafe_code)]`, module declarations and safe re-exports only)
- All `crates/dana-exec/src/**` outside `crates/dana-exec/src/ffi/{sqlite,zlib,zstd,crypto,tls}.rs` (`#![forbid(unsafe_code)]`)
- All `crates/dana-exec/tests/**` (`#![forbid(unsafe_code)]`)

Only the five allowlisted modules below use `#![expect(unsafe_code, ...)]` and `unsafe` calls against allowlisted native libraries (`third_party/sqlite` 3.54.1 SHA-256-verified static amalgamation, system `zlib`, system `libzstd`, and OpenSSL 3 `libssl` + `libcrypto`).

## `crates/dana-exec/src/ffi/crypto.rs`

1. `unsafe extern "C"` (`RAND_bytes`, `OPENSSL_cleanse`): Exact C ABI signatures matching `<openssl/rand.h>` and `<openssl/crypto.h>` in OpenSSL 3 `libcrypto`.
2. `os_random_bytes`: `len` is bounds-checked via `c_int::try_from(out.len())` and early-returns for zero-length slices; `out.as_mut_ptr()` points to `len` uniquely owned writable bytes for the call duration.
3. `cleanse`: Guarded by `!bytes.is_empty()`, passing `bytes.as_mut_ptr().cast()` and exact `bytes.len()` writable bytes to `OPENSSL_cleanse`.

## `crates/dana-exec/src/ffi/sqlite.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `third_party/sqlite/sqlite3.h` (SQLite 3.54.1, SHA-256 verified by `crates/dana-exec/build.rs` and `tests/audit_sources.py`).
2. `unsafe impl Send for SqliteConn`: Connections are always opened with `SQLITE_OPEN_FULLMUTEX` (serialized mode). `SqliteConn` is `!Clone` and `!Sync`, owns `db: *mut Sqlite3` uniquely, and `SqliteStmt<'conn>` retains the connection through either a borrow or exclusive ownership. A prepared upsert moves the connection wrapper into the statement. The underlying SQLite allocation stays at the same address.
3. `SqliteConn::libversion`: `sqlite3_libversion()` returns a static NUL-terminated ASCII string literal valid for the process lifetime.
4. `SqliteConn::open_with_flags`: `c_path` is a live `CString` with no interior NULs; `db` is a valid stack out-pointer; failed non-null error handles read `sqlite3_errmsg(db)` while `db` is valid and close via `sqlite3_close_v2(db)` before returning. `sqlite3_db_config` calls pass two `c_int` arguments (`op`, `val`) and `ptr::null_mut::<c_int>()` matching SQLite's variadic contract.
5. `SqliteConn::set_read_authorizer`, `busy_timeout`, `changes`, `last_error`: `self.db` is a live non-null connection handle owned by `self`; `sqlite3_errmsg` returns a valid NUL-terminated C string owned by the connection until the next SQLite API call, copied immediately into an owned `String` before returning.
6. `SqliteConn::prepare_raw` and `execute_batch`: `len` is validated via `c_int::try_from(...)`; `sql.as_ptr()` / `start_ptr` points to `len` valid readable UTF-8 bytes; `tail` is checked non-null, then `tail.offset_from(start_ptr)` relies on SQLite's API contract that `tail` lies in `[start_ptr, start_ptr + len]`, followed by `consumed <= 0 || consumed as usize > rest.len()` checks (Phase 0 will validate `tail` address bounds before calling `offset_from`). `prepare_raw` prepares only the first statement and ignores trailing SQL; `execute_batch` stops if an interior NUL yields `consumed <= 0`.
7. `SqliteConn::drop`: If `self.db` is non-null, `sqlite3_close_v2(self.db)` closes it once and nulls `self.db`.
8. `SqliteStmt` bind methods (`bind_null`, `bind_int64`, `bind_double`, `bind_text`, `bind_blob`): `self.stmt` is live and non-null for `'conn`; text/blob lengths are checked via `c_int::try_from`; empty text/blob pass non-null valid pointers (`c""` / `EMPTY_BLOB_SENTINEL`) with length `0`; `sqlite_transient()` (`ptr::without_provenance(usize::MAX)`) instructs SQLite to copy inputs before the bind call returns.
9. `SqliteStmt` step/reset/clear/column methods (`step`, `reset`, `clear_bindings`, `column_count`, `column_name`, `column_type`, `column_int64`, `column_double`, `column_text`, `column_blob`): `self.stmt` is live; `column_name` checks null before `CStr::from_ptr`; `column_text` and `column_blob` call `sqlite3_column_text` / `sqlite3_column_blob` BEFORE `sqlite3_column_bytes` per SQLite API rules, verify non-null and non-negative length, copy out via `slice::from_raw_parts` immediately while `self.stmt` is unmutated, and validate UTF-8 for text. Known gap (Phase 0): `column_text`/`column_blob` currently map a `NULL` return to empty without checking `sqlite3_errcode(db)` for OOM.
10. `SqliteStmt::drop`: Finalizes `self.stmt` via `sqlite3_finalize` once and nulls `self.stmt` before a borrowed connection can end or its owned connection field is dropped.

## `crates/dana-exec/src/ffi/zlib.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `<zlib.h>` (`z_stream_s` layout verified via `size_of::<ZStream>()` passed to `inflateInit2_` / `deflateInit2_`).
2. `zeroed_zstream`: `ZStream` is a `#[repr(C)]` C POD struct; zero-initialization sets `zalloc`/`zfree`/`opaque` and pointers to zero as required by `zlib` before `inflateInit2_` / `deflateInit2_`. `Box<ZStream>` keeps the struct address stable across moves.
3. `zlib_err`: When `strm.msg` is non-null, `zlib` guarantees it points to a static NUL-terminated string literal.
4. `GzipReader::new` / `read` / `inflateReset` / `drop`: `self.strm` is initialized once via `inflateInit2_` and released once in `Drop` via `inflateEnd`. During `inflate`, `next_in` (when `avail_in > 0`) points into `self.in_buf` and `next_out` points into `out`, which are disjoint slices; pointers are cleared to null immediately after `inflate` returns.
5. `GzipWriter::with_level` / `pump_deflate` / `drop`: `self.strm` is initialized once via `deflateInit2_` and released once in `Drop` via `deflateEnd`. During `deflate`, `next_in` points into `input` and `next_out` points into `self.out_buf`, which are disjoint; pointers are cleared immediately after `deflate` returns.

## `crates/dana-exec/src/ffi/zstd.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `<zstd.h>` (`ZSTD_inBuffer`, `ZSTD_outBuffer`, `ZSTD_DStream`, `ZSTD_CStream`).
2. `check_zstd`: `ZSTD_isError` and `ZSTD_getErrorName` accept any `usize` status returned by libzstd and return a static NUL-terminated ASCII string on error.
3. `ZstdReader::new` / `read` / `drop`: `dstream` is allocated by `ZSTD_createDStream()`, checked non-null, and freed once in `Drop` via `ZSTD_freeDStream`. `ZSTD_DStreamInSize()` is a pure constant query. `z_in` and `z_out` reference disjoint valid buffers (`self.in_buf` and `out`).
4. `ZstdWriter::with_level` / `pump_compress` / `drop`: `cstream` is allocated by `ZSTD_createCStream()`, checked non-null, freed on error or once in `Drop` via `ZSTD_freeCStream`. `ZSTD_CStreamOutSize()` is a pure constant query. `z_in` and `z_out` reference disjoint buffers (`input` and `self.out_buf`).
5. `zstd_compress_block` & `zstd_decompress_block`: `ZSTD_compressBound` is a pure calculation; `ZstdCctxGuard` guarantees `ZSTD_freeCStream` on all paths; `ZSTD_compress2` and `ZSTD_decompress` operate on disjoint slices whose capacities (`out.len() >= bound` / `expected_size`) are verified before the call. `ZSTD_getFrameContentSize` and `ZSTD_findFrameCompressedSize` only read within `[src_ptr, src_ptr + input.len()]`. Decompression enforces `max_output_bytes` and exact `expected_size`.

## `crates/dana-exec/src/ffi/tls.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `<openssl/ssl.h>`, `<openssl/err.h>`, `<openssl/x509v3.h>` in OpenSSL 3 `libssl` and `libcrypto`, plus `<errno.h>` thread-local `errno` accessors (`__errno_location` on Linux, `__error` on macOS). Opaque C types (`SslMethod`, `SslCtx`, `Ssl`, `X509VerifyParam`) are zero-sized `#[repr(C)]` markers never dereferenced in Rust.
2. `clear_os_errno`, `clear_openssl_errors` & `drain_openssl_errors`: `clear_os_errno()` writes `0` to the thread-local `errno` pointer before `SSL_connect`/`SSL_read`/`SSL_write` so stale `errno` cannot misclassify TLS EOFs. `ERR_peek_error()` and `ERR_get_error()` access OpenSSL's thread-local error queue with no pointers. `ERR_error_string_n` writes a NUL-terminated ASCII string within stack buffer `buf` (`256` bytes), so `CStr::from_ptr(buf.as_ptr())` reads within `buf` up to the NUL terminator.
3. `ssl_io_error_from_code` & `should_retry_ssl`: Pure safe Rust helpers inspecting the `c_int` returned by `SSL_get_error`, OpenSSL's queued error status, the TLS return code (`rc`), and the OS error captured immediately after the failed TLS operation. Retry is limited to `ErrorKind::Interrupted` when `rc != 0` and no OpenSSL error is queued; `SSL_ERROR_SYSCALL` with `rc == 0` maps directly to `ErrorKind::UnexpectedEof`.
4. `unsafe impl Send for TlsStream`. The stream exclusively owns its `SSL*`, client `SSL_CTX*`, and underlying `TcpStream`.
5. `configure_ctx_defaults`: `unsafe fn` requiring a live, uniquely owned `SSL_CTX*`. Enables `SSL_MODE_AUTO_RETRY` via `SSL_CTRL_MODE`, queries `SSL_CTRL_GET_MIN_PROTO_VERSION`, and enforces at least `TLS1_2_VERSION` (`0x0303`) via `SSL_CTRL_SET_MIN_PROTO_VERSION` with null `parg`.
6. `TlsStream::connect`: Rejects invalid configs (`!verify_peer && verify_hostname`, or empty `server_name` when `verify_peer && verify_hostname`) before FFI. `TLS_client_method()` returns a static descriptor; `SSL_CTX_new` is null-checked and freed on any subsequent failure via `SSL_CTX_free(ctx)`. Peer verification uses `SSL_VERIFY_PEER` with either NUL-checked `CString` `ca_cert_path` (`SSL_CTX_load_verify_locations`) or `SSL_CTX_set_default_verify_paths`; `SSL_VERIFY_NONE` is set only when `config.verify_peer` is explicitly false. `SSL_new(ctx)` is null-checked and freed on every error branch. SNI (`SSL_CTRL_SET_TLSEXT_HOSTNAME`) and hostname/IP checks (`SSL_set_hostflags(X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS)` + `SSL_set1_host`, or `SSL_get0_param` + `X509_VERIFY_PARAM_set1_ip_asc` for IP literals) pass valid NUL-terminated `CString` pointers that OpenSSL copies before returning. `SSL_set_fd` registers `tcp.as_raw_fd()`, `SSL_connect` retries only on `EINTR`, `SSL_get_verify_result` re-confirms `X509_V_OK` when `verify_peer` is true (known gap, Phase 0: not yet paired with `SSL_get1_peer_certificate`, currently relying on OpenSSL's default cipher list excluding anonymous suites), and `tcp` is moved into `TlsStream.tcp` on success so the socket descriptor remains open strictly longer than `self.ssl`.
7. `TlsStream::read` & `TlsStream::write`: Early-return `0` on empty slices. Length is clamped to `c_int::MAX`. `self.ssl` is live and bound to open `self.tcp`; `buf` points to at least `max_len` valid writable/readable bytes for the duration of `SSL_read`/`SSL_write`. Clean EOF (`Ok(0)`) is returned only on `SSL_ERROR_ZERO_RETURN`.
8. `TlsStream::drop`. Free `SSL*` and then `SSL_CTX*` while the socket remains open. Null both pointers after freeing them. Field drop closes the underlying socket. These cleanup calls perform no TLS shutdown exchange.
