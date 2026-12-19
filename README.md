# Dana v2

Agents author regulated ETL. Humans control permissions, input schemas, and release approvals. Dana treats source data as hostile and enforces confidentiality, integrity, and semantic grain on every output over one typed Core IR 2.1.

## Why Dana

When an AI agent writes Python or SQL directly against regulated data, three silent failures are routine: double-counting after a fan-out join, leaking regulated rows or metadata through previews/errors, and laundering untrusted text into formulas or queries. Dana separates authoring from authority:

- **Zero-live-data agent authoring (`dana mcp`):** Agents inspect approved schemas, run static checks, inspect literal-masked plans, and run synthetic offline tests over stdio MCP — never touching live files, databases, or secrets.
- **Human-auditable review (`dana explain --show-constants`):** Humans review concrete predicates, filters, joins, grain proofs, release approvals, and `dry-run --allow-preview` diffs before granting host-owned `dana.policy` / `schema.lock` authority.
- **Fail-closed host execution (`dana run`):** Regulated exports require explicit `--allow-export`, an owner-only `dana.ledger` WAL (`--resume`, `--idempotency-key`, cross-run `release_budget`), and bounded RAM (`--max-memory-mb`, default 512 MiB, zero unencrypted disk spill).

## Verified Capabilities (`0.12.2-beta`, pre-1.0)

- **Safe, zero-`unsafe` TCB & TigerStyle discipline:** Zero-conflict Bison/Rust grammar, strictly zero-crate `#![forbid(unsafe_code)]` core ([crates/dana-core](crates/dana-core)), 100% `#![forbid(unsafe_code)]` workspace, `cargo-vet`-gated adapters ([crates/dana-exec](crates/dana-exec)), and mechanically enforced TigerStyle rules (`<= 100`-line functions, `<= 800`-line files, split & paired assertions, compile-time `const` invariants, bounded loops, deterministic `dana-core` — see [docs/STYLE.md](docs/STYLE.md)).
- **Formal Core IR 2.1 proofs & deterministic simulation (`dana-vopr`):** 104 audited Lean 4 theorems (type soundness, confidentiality, coupled release noninterference, integrity, evaluated grain) under standard axioms only, plus a single-seed VOPR simulator (`make vopr`) verifying Lean/Oracle/VM/SQLite/PostgreSQL parity, metamorphic non-interference (secret, order, suppressed-group, and canonical-preview OOM), and 6-way crash/FS/OOM/torn-ledger fault injection with 1-minimal shrinking and `sometimes!` rare-event coverage gates (`4,000`-seed fresh-VM soak with live PostgreSQL 16.16: `0` failures).
- **Streaming execution & formats:** 288-byte Kulisch `Float` superaccumulator, `O(right)` left-probe joins, CSV/TSV (`.gz`/`.zst`, formula sanitization), JSON/JSONL, flat Parquet (uncompressed/gzip/zstd read+write; snappy, `BYTE_STREAM_SPLIT`, `DELTA_*` read-only), bundled SQLite, and PostgreSQL (`rustls` TLS/mTLS + SCRAM-SHA-256 + `channel_binding` + parameterized SQL pushdown).
- **Frontier MCP validation & pre-1.0 honesty:** 24/24 live pass rate across Claude, GPT/Codex, and Gemini on 8 multi-stage `dana mcp` tasks (`eval/mcp_eval.py`). Independent external human review sessions are currently `0` and remain gated before `1.0` — see [docs/GUARANTEE-LEDGER.md](docs/GUARANTEE-LEDGER.md) for every verified boundary and open gap.

## Benchmarks (Honest Tradeoffs)

Measured on a fresh 2-vCPU AMD EPYC Linux VM (7.8 GiB RAM, cold subprocess medians, `os.wait4` `ru_maxrss`, 100% strict full-table output parity across engines; `dana 0.12.1-beta` vs. `duckdb 2.0.1`, `polars 2.2.0`, `pandas 3.1.2`, CPython `3.12.3`):

- **Regulated 250k messy `.csv.gz` → 4-sink ETL** (quarantine + regex + complementary suppression + Zstd Parquet + formula-safe CSV + HMAC-SHA256 + atomic `0600` SQLite upsert): **Dana `0.86s / 94 MiB`** (#1 fastest & 2.3–3.4× less RAM vs. Python+SQLite `0.94s / 212 MiB`, Polars+Py `0.96s / 214 MiB`, DuckDB+Py `1.12s / 323 MiB`).
- **500k → 5M-row streaming memory scaling (1 thread):** Dana stays completely flat at **22 MiB (CSV)** and **23 MiB (Parquet)** across a 10× row increase (at 5M rows: DuckDB `105–181 MiB`, Polars `157–307 MiB`, Pandas `697–841 MiB`; on 5M CSV wall time Dana `1.81s` beats Pandas `1.98s`).
- **Agent-loop latency (50 reps, 4-sink regulated job):** `2.12 ms` p50 cold CLI `check`, `0.05 ms` live MCP `lock_catalog`, `5.51 ms` isolated-worker MCP `check`.
- **Where Dana lags DuckDB/Polars (single-threaded):** On raw unencumbered Parquet scans (`0.38s` vs. `0.13s–0.20s` at 1M; `2.37s` vs. `0.38s–0.54s` at 5M), 100k-group join+aggregate (`0.85s` vs. `0.25s–0.32s`), and 250k partitioned windows (`0.80s` vs. `0.23s–0.30s`), Dana runs 2.5×–4.4× slower (while holding the lowest peak RSS on every workload).

```dana
schema Expense { amount: Decimal }
source receipts = file("expenses.csv") as Expense
pipeline totals = receipts.ok |> summarize(total: sum(.amount))
sink report = stdout from totals
```

## Install

### Homebrew (macOS Apple Silicon & Linux `x86_64` prebuilt binaries)

```sh
brew install robertguss/tap/dana
dana --version
```

Intel macOS, ARM Linux, and `--HEAD` builds automatically compile from source with Rust (no system OpenSSL, SQLite, or libzstd required).

### From Source

```sh
cargo install --path crates/dana-exec --locked
dana --version
```

## Quickstart

```sh
dana check examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
dana test examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
dana explain --show-constants examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
```

Run the zero-live-data stdio MCP server for an agent workspace (with host-owned policy/lock stored outside `--workspace`):

```sh
dana mcp --workspace /path/to/agent-workspace --policy /etc/dana/dana.policy --lock /etc/dana/schema.lock
```

Subcommands: `check`, `run`, `dry-run`, `explain`, `ledger`, `test`, `format`, `schema-sync`, `infer-schema`, `guide`, and `mcp`.

## Verification

Run `make clean && make grammar CC=gcc`, `make clean && make grammar CC=clang`, `make formal`, `make oracle`, `make frontend`, `make vopr`, `python3 -B tests/audit_sources.py`, and `make check-phase3`..`check-phase5`. Full database and Parquet interoperability checks require `DANA_REQUIRE_POSTGRES=1` (PostgreSQL `initdb`/`pg_ctl`) and `DANA_REQUIRE_PARQUET_INTEROP=1` (DuckDB and PyArrow).

## Documentation

The code is always the source of truth. Only core contracts and safety evidence live in `docs/`:

- [Charter](docs/CHARTER.md) — product scope, boundaries, and non-goals
- [Language reference](docs/REFERENCE.md) — surface syntax, semantics, host contracts, and embedded `dana guide`
- [Privacy, integrity and grain](docs/PRIVACY.md) — information-flow, release, observer, and grain rules
- [Core IR 2.1](docs/CORE-IR.md) — canonical wire format, Lean proof obligations, and resource bounds
- [Deployment](docs/DEPLOYMENT.md) — reference Linux `systemd` OS isolation (`dana-agent` vs `dana-host`) and `dana.ledger` recovery
- [Roadmap](docs/ROADMAP.md) — Phase 0–4 milestones and pre-1.0 gate
- [Guarantee ledger](docs/GUARANTEE-LEDGER.md) — verified evidence vs. known open gaps
- [Workspace safety & supply chain](docs/FFI-SAFETY.md) — `#![forbid(unsafe_code)]` boundary, adapter hardening, and `cargo-vet` policy
- [TigerStyle & VOPR](docs/STYLE.md) — mechanical style rules (`<= 100`-line functions, paired/`const` assertions, bounded loops) and deterministic simulation testing
- [Agent rules](AGENTS.md) — repository engineering rules
