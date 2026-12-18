# Dana v2

Agents author regulated ETL. Humans control permissions, input schemas, and release approvals. Dana treats source data as hostile and enforces confidentiality, integrity, and semantic grain on every output over one typed Core IR 2.1.

## Why Dana

When an AI agent writes Python or SQL directly against regulated data, three silent failures are routine: double-counting after a fan-out join, leaking regulated rows or metadata through previews/errors, and laundering untrusted text into formulas or queries. Dana separates authoring from authority:

- **Zero-live-data agent authoring (`dana mcp`):** Agents inspect approved schemas, run static checks, inspect literal-masked plans, and run synthetic offline tests over stdio MCP — never touching live files, databases, or secrets.
- **Human-auditable review (`dana explain --show-constants`):** Humans review concrete predicates, filters, joins, grain proofs, release approvals, and `dry-run --allow-preview` diffs before granting host-owned `dana.policy` / `schema.lock` authority.
- **Fail-closed host execution (`dana run`):** Regulated exports require explicit `--allow-export`, an owner-only `dana.ledger` WAL (`--resume`, `--idempotency-key`, cross-run `release_budget`), and bounded RAM (`--max-memory-mb`, default 512 MiB, zero unencrypted disk spill).

## Verified Capabilities (`0.12.1-beta`, pre-1.0)

- **Safe, zero-`unsafe` TCB:** Zero-conflict Bison/Rust grammar, strictly zero-crate `#![forbid(unsafe_code)]` core ([crates/dana-core](crates/dana-core)), 100% `#![forbid(unsafe_code)]` workspace, and `cargo-vet`-gated adapters ([crates/dana-exec](crates/dana-exec)).
- **Formal Core IR 2.1 proofs:** 104 audited Lean 4 theorems (type soundness, confidentiality, coupled release noninterference, integrity, evaluated grain) under standard axioms only, checked differentially against the Rust oracle and streaming VM.
- **Streaming execution & formats:** 288-byte Kulisch `Float` superaccumulator, `O(right)` left-probe joins, CSV/TSV (`.gz`/`.zst`, formula sanitization), JSON/JSONL, flat Parquet (uncompressed/gzip/zstd read+write; snappy, `BYTE_STREAM_SPLIT`, `DELTA_*` read-only), bundled SQLite, and PostgreSQL (`rustls` TLS/mTLS + SCRAM-SHA-256 + `channel_binding` + parameterized SQL pushdown).
- **Frontier MCP validation & pre-1.0 honesty:** 24/24 live pass rate across Claude, GPT/Codex, and Gemini on 8 multi-stage `dana mcp` tasks (`eval/mcp_eval.py`). Independent external human review sessions are currently `0` and remain gated before `1.0` — see [docs/GUARANTEE-LEDGER.md](docs/GUARANTEE-LEDGER.md) for every verified boundary and open gap.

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

Run `make clean && make grammar CC=gcc`, `make clean && make grammar CC=clang`, `make formal`, `make oracle`, `make frontend`, `python3 -B tests/audit_sources.py`, and `make check-phase3`..`check-phase5`. Full database and Parquet interoperability checks require `DANA_REQUIRE_POSTGRES=1` (PostgreSQL `initdb`/`pg_ctl`) and `DANA_REQUIRE_PARQUET_INTEROP=1` (DuckDB and PyArrow).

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
- [Agent rules](AGENTS.md) — repository engineering rules
