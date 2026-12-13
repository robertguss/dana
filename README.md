# Dana v2

Agents write declarative data pipelines. Humans review the input schemas, destinations, and permissions. Dana checks confidentiality, integrity, and semantic grain on a shared Core IR 2.1 and filters agent-facing MCP responses. Regulated use depends on host isolation and human release review.

Dana `0.9.0-alpha` implements a zero-conflict Bison/Rust grammar, a zero-crate `#![forbid(unsafe_code)]` Rust frontend and checker (`crates/dana-core`), typed Core IR 2.1, a streaming batch VM (`crates/dana-exec`, including a 288-byte Kulisch `Float` superaccumulator and `O(right)` in-memory left-probe joins), and Lean 4 proofs over the pure IR model under explicit premises. It supports CSV/TSV (`.gz`/`.zst`), JSON/JSONL, flat Parquet (Uncompressed/Gzip/Zstd read+write; Snappy and `DELTA_*` read-only), SQLite 3.54.1, and PostgreSQL (with parameterized SQL pushdown preceded by row admission on SQLite and non-domain-total PostgreSQL tables). See [docs/GUARANTEE-LEDGER.md](docs/GUARANTEE-LEDGER.md) for verified coverage and open Phase 0 gaps.

```dana
schema Expense { amount: Decimal }
source receipts = file("expenses.csv") as Expense
pipeline totals = receipts.ok |> summarize(total: sum(.amount))
sink report = stdout from totals
```

## Quickstart

```sh
cargo build --locked -p dana-exec --bin dana
./target/debug/dana check examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
./target/debug/dana test examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
./target/debug/dana explain examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
```

Subcommands: `check`, `run`, `dry-run`, `explain`, `test`, `format`, `schema-sync`, `infer-schema`, `guide`, and `dana mcp`.

## Verification

Run `make clean && make grammar CC=gcc`, `make clean && make grammar CC=clang`, `make formal`, `make oracle`, `make frontend`, and `make check-phase3`..`check-phase5`. Full database and Parquet interoperability checks require `DANA_REQUIRE_POSTGRES=1` (PostgreSQL `initdb`/`pg_ctl`) and `DANA_REQUIRE_PARQUET_INTEROP=1` (DuckDB and PyArrow); without those env vars, missing external tools cause Postgres and Parquet interop tests to skip silently.

## Documentation

The code is always the source of truth. Only core contracts and safety evidence live in `docs/`:

- [Charter](docs/CHARTER.md) — product scope, boundaries, and limits
- [Language reference](docs/REFERENCE.md) — surface syntax, semantics, host contracts, and embedded `dana guide`
- [Privacy, integrity and grain](docs/PRIVACY.md) — information-flow, release, observer, and grain rules
- [Core IR 2.1](docs/CORE-IR.md) — canonical wire format, Lean proof obligations, and resource bounds
- [Roadmap](docs/ROADMAP.md) — locked Phase 0–4 remediation roadmap
- [Guarantee ledger](docs/GUARANTEE-LEDGER.md) — verified evidence vs. known gaps
- [FFI safety](docs/FFI-SAFETY.md) — safety audit for `crates/dana-exec/src/ffi/`
- [Agent rules](AGENTS.md) — repository engineering rules
