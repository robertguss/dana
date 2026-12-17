# Workspace Safety & Supply Chain

Starting in Phase 2 (Slice 2C), **100% of Rust source files across the entire workspace compile under `#![forbid(unsafe_code)]`**:

- All `crates/dana-core/src/**` and `crates/dana-core/tests/**` (`#![forbid(unsafe_code)]`, strictly zero external crates, no `build.rs`)
- All `crates/dana-exec/src/**` and `crates/dana-exec/tests/**` (`#![forbid(unsafe_code)]`, no `build.rs`, zero `crates/dana-exec/src/ffi/` shims, zero vendored C amalgamations)

`tests/audit_sources.py` enforces `#![forbid(unsafe_code)]` on every `.rs` file in `crates/` and `tests/`, forbids `#[allow]` and unapproved `#[expect]` attributes (with a single scoped `#[expect(deprecated, ...)]` in `crates/dana-exec/src/db/postgres/tls.rs` for `rustls::crypto::ring::default_provider()`), enforces zero dependencies on `crates/dana-core`, and runs `cargo vet --locked`.

## `crates/dana-exec` Adapter Dependencies

All five adapter families in `crates/dana-exec` are backed by `cargo-vet`-tracked crates locked in `Cargo.lock`:

1. **Secrets & CSPRNG (`crates/dana-exec/src/secret.rs`):** `zeroize` (`SecretBuf::drop`, `cleanse`) and `getrandom` (`os_random_bytes`).
2. **Compression (`crates/dana-exec/src/formats/compress.rs`):** `flate2` with `default-features = false, features = ["rust_backend"]` (pure Rust `miniz_oxide`, no system `zlib`) and `zstd` (streaming frames with checksums and explicit output caps).
3. **SQLite (`crates/dana-exec/src/db/sqlite_conn.rs`):** `rusqlite` with `default-features = false, features = ["bundled", "hooks"]` (with `.cargo/config.toml` setting `LIBSQLITE3_FLAGS = "-DSQLITE_ENABLE_MATH_FUNCTIONS"`). Opens files strictly with `SQLITE_OPEN_NOFOLLOW | SQLITE_OPEN_FULL_MUTEX` (never `SQLITE_OPEN_URI`), configures `DEFENSIVE=true`, `TRUSTED_SCHEMA=false`, `DQS_DDL=false`, `DQS_DML=false`, `ENABLE_FKEY=true`, `ENABLE_ATTACH_CREATE=false`, `ENABLE_ATTACH_WRITE=false`, sets a 5-second busy timeout, and installs a read-only `Connection::authorizer` allowing only `Read`, `Select`, non-`load_extension` `Function`, and `Recursive`.
4. **PostgreSQL & TLS (`crates/dana-exec/src/db/postgres/{mod.rs,tls.rs}`):** `postgres`, `tokio-postgres-rustls`, `rustls` (`ring` + `tls12`), `rustls-native-certs`, and `rustls-pki-types`. Supports `sslmode=disable|prefer|require|verify-ca|verify-full`, custom `sslrootcert`, mTLS (`sslcert` + `0600`-verified `sslkey`), SCRAM-SHA-256 with `channel_binding=disable|prefer|require`, pre-execution `RowDescription` validation on `query_batches` (rejecting `NoData` and 0-row schema mismatches before execution), unnamed queries for parameterless execute/catalog paths, and sanitized SQLSTATE-only error reporting.
5. **Parquet (`crates/dana-exec/src/formats/parquet/{reader.rs,writer.rs}`):** `parquet` 60.2 with `default-features = false, features = ["flate2-rust_backend", "zstd", "snap"]` (zero `arrow-*` dependencies). Streams row groups/pages directly into Dana's `ColumnBatch` with strict magic/footer bounds (`MAX_FOOTER_BYTES = 64 MiB`), signed/unsigned integer widths (`INT8..INT64`, `UINT8..UINT64` with checked `i64::try_from` routing `> i64::MAX` to `Code::Decode`), `BYTE_STREAM_SPLIT`, `DELTA_*`, `RLE_DICTIONARY`, `PLAIN`, DataPage V1/V2, and UTC/naive timestamps (routing sub-microsecond nanosecond remainders to `Code::Decode`).

## `cargo-vet` Audit Policy

`supply-chain/` imports public audit registries (`bytecode-alliance`, `embark-studios`, `google`, `isrg`, `mozilla`, `zcash`) into `supply-chain/imports.lock` and pins the initial Phase 2 baseline in `supply-chain/config.toml`:

- **31 crates** are fully covered by imported upstream audits.
- **137 crates** are pinned as explicit baseline `[exemptions]` at exact versions (no fabricated local audits).
- Any new dependency or version bump fails `cargo vet --locked` in `tests/audit_sources.py` and CI until explicitly audited or reviewed.
