# FFI Safety Proofs

Every Rust module outside the four allowlisted leaf FFI modules compiles under `#![forbid(unsafe_code)]` (with `#![deny(unsafe_code)]` and declaration-only contents on the two module tree roots `src/lib.rs` and `src/ffi/mod.rs` because Rust's `E0453` prohibits `#![forbid(unsafe_code)]` on ancestor modules of `#![expect(unsafe_code)]` leaves):

- `build.rs` (`#![forbid(unsafe_code)]`)
- `src/lib.rs` (`#![deny(unsafe_code)]`, module declarations only)
- `src/ffi/mod.rs` (`#![deny(unsafe_code)]`, module declarations and safe re-exports only)
- All `src/**` outside `src/ffi/{sqlite,zlib,zstd,crypto}.rs` (`#![forbid(unsafe_code)]`)
- All `tests/**` (`#![forbid(unsafe_code)]`)

Only the four allowlisted modules below use `#![expect(unsafe_code, ...)]` and `unsafe` calls against allowlisted native libraries (`third_party/sqlite` 3.54.1 SHA-256-verified static amalgamation, system `zlib`, system `libzstd`, and OpenSSL 3 `libcrypto`).

## `src/ffi/crypto.rs`

1. `unsafe extern "C"` (`RAND_bytes`, `OPENSSL_cleanse`): Exact C ABI signatures matching `<openssl/rand.h>` and `<openssl/crypto.h>` in OpenSSL 3 `libcrypto`.
2. `os_random_bytes`: `len` is bounds-checked via `c_int::try_from(out.len())` and early-returns for zero-length slices; `out.as_mut_ptr()` points to `len` uniquely owned writable bytes for the call duration.
3. `cleanse`: Guarded by `!bytes.is_empty()`, passing `bytes.as_mut_ptr().cast()` and exact `bytes.len()` writable bytes to `OPENSSL_cleanse`.

## `src/ffi/sqlite.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `third_party/sqlite/sqlite3.h` (SQLite 3.54.1, SHA-256 verified by `build.rs` and `tests/audit_sources.py`).
2. `unsafe impl Send for SqliteConn`: Connections are always opened with `SQLITE_OPEN_FULLMUTEX` (serialized mode). `SqliteConn` is `!Clone` and `!Sync`, owns `db: *mut Sqlite3` uniquely, and `SqliteStmt<'conn>` holds `&'conn SqliteConn`, preventing `SqliteConn` from moving or dropping while any statement borrows it.
3. `SqliteConn::libversion`: `sqlite3_libversion()` returns a static NUL-terminated ASCII string literal valid for the process lifetime.
4. `SqliteConn::open_with_flags`: `c_path` is a live `CString` with no interior NULs; `db` is a valid stack out-pointer; failed non-null error handles read `sqlite3_errmsg(db)` while `db` is valid and close via `sqlite3_close_v2(db)` before returning. `sqlite3_db_config` calls pass two `c_int` arguments (`op`, `val`) and `ptr::null_mut::<c_int>()` matching SQLite's variadic contract.
5. `SqliteConn::set_read_authorizer`, `busy_timeout`, `changes`, `last_error`: `self.db` is a live non-null connection handle owned by `self`; `sqlite3_errmsg` returns a valid NUL-terminated C string owned by the connection until the next SQLite API call, copied immediately into an owned `String` before returning.
6. `SqliteConn::prepare` & `execute_batch`: `len` is validated via `c_int::try_from(...)`; `sql.as_ptr()` / `start_ptr` points to `len` valid readable UTF-8 bytes; `tail` output pointer is checked non-null and within `[start_ptr, start_ptr + len]` before `tail.offset_from(start_ptr)`.
7. `SqliteConn::drop`: If `self.db` is non-null, `sqlite3_close_v2(self.db)` closes it once and nulls `self.db`.
8. `SqliteStmt` bind methods (`bind_null`, `bind_int64`, `bind_double`, `bind_text`, `bind_blob`): `self.stmt` is live and non-null for `'conn`; text/blob lengths are checked via `c_int::try_from`; empty text/blob pass non-null valid pointers (`c""` / `EMPTY_BLOB_SENTINEL`) with length `0`; `sqlite_transient()` (`ptr::without_provenance(usize::MAX)`) instructs SQLite to copy inputs before the bind call returns.
9. `SqliteStmt` step/reset/clear/column methods (`step`, `reset`, `clear_bindings`, `column_count`, `column_name`, `column_type`, `column_int64`, `column_double`, `column_text`, `column_blob`): `self.stmt` is live; `column_name` checks null before `CStr::from_ptr`; `column_text` and `column_blob` call `sqlite3_column_text` / `sqlite3_column_blob` BEFORE `sqlite3_column_bytes` per SQLite API rules, verify non-null and non-negative length, copy out via `slice::from_raw_parts` immediately while `self.stmt` is unmutated, and validate UTF-8 for text.
10. `SqliteStmt::drop`: Finalizes `self.stmt` via `sqlite3_finalize` once and nulls `self.stmt` before `'conn` can end.

## `src/ffi/zlib.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `<zlib.h>` (`z_stream_s` layout verified via `size_of::<ZStream>()` passed to `inflateInit2_` / `deflateInit2_`).
2. `zeroed_zstream`: `ZStream` is a `#[repr(C)]` C POD struct; zero-initialization sets `zalloc`/`zfree`/`opaque` and pointers to zero as required by `zlib` before `inflateInit2_` / `deflateInit2_`. `Box<ZStream>` keeps the struct address stable across moves.
3. `zlib_err`: When `strm.msg` is non-null, `zlib` guarantees it points to a static NUL-terminated string literal.
4. `GzipReader::new` / `read` / `inflateReset` / `drop`: `self.strm` is initialized once via `inflateInit2_` and released once in `Drop` via `inflateEnd`. During `inflate`, `next_in` (when `avail_in > 0`) points into `self.in_buf` and `next_out` points into `out`, which are disjoint slices; pointers are cleared to null immediately after `inflate` returns.
5. `GzipWriter::with_level` / `pump_deflate` / `drop`: `self.strm` is initialized once via `deflateInit2_` and released once in `Drop` via `deflateEnd`. During `deflate`, `next_in` points into `input` and `next_out` points into `self.out_buf`, which are disjoint; pointers are cleared immediately after `deflate` returns.

## `src/ffi/zstd.rs`

1. `unsafe extern "C"`: Exact C ABI signatures matching `<zstd.h>` (`ZSTD_inBuffer`, `ZSTD_outBuffer`, `ZSTD_DStream`, `ZSTD_CStream`).
2. `check_zstd`: `ZSTD_isError` and `ZSTD_getErrorName` accept any `usize` status returned by libzstd and return a static NUL-terminated ASCII string on error.
3. `ZstdReader::new` / `read` / `drop`: `dstream` is allocated by `ZSTD_createDStream()`, checked non-null, and freed once in `Drop` via `ZSTD_freeDStream`. `ZSTD_DStreamInSize()` is a pure constant query. `z_in` and `z_out` reference disjoint valid buffers (`self.in_buf` and `out`).
4. `ZstdWriter::with_level` / `pump_compress` / `drop`: `cstream` is allocated by `ZSTD_createCStream()`, checked non-null, freed on error or once in `Drop` via `ZSTD_freeCStream`. `ZSTD_CStreamOutSize()` is a pure constant query. `z_in` and `z_out` reference disjoint buffers (`input` and `self.out_buf`).
5. `zstd_compress_block` & `zstd_decompress_block`: `ZSTD_compressBound` is a pure calculation; `ZstdCctxGuard` guarantees `ZSTD_freeCStream` on all paths; `ZSTD_compress2` and `ZSTD_decompress` operate on disjoint slices whose capacities (`out.len() >= bound` / `expected_size`) are verified before the call. `ZSTD_getFrameContentSize` and `ZSTD_findFrameCompressedSize` only read within `[src_ptr, src_ptr + input.len()]`. Decompression enforces `max_output_bytes` and exact `expected_size`.
