# Dana v2

Agents write declarative data pipelines. Humans review the input schemas, destinations and permissions. Dana keeps sensitive records out of agent context, including diagnostics, previews and MCP responses.

Dana `0.8.0` (pre-1.0 v2 redesign) ships all six roadmap phases: a zero-conflict grammar, a single typed Core IR with four mechanized Lean 4 theorems (soundness, confidentiality non-interference, integrity non-interference, and semantic grain soundness), a zero-crate Rust frontend and pipelined columnar batch VM, streaming CSV/TSV/JSON/JSONL and flat Parquet (`uncompressed`/`gzip`/`zstd`), SQLite 3.54.1 and PostgreSQL v3.0 with parameterized SQL pushdown (including multi-row windows), bounded paginated HTTPS over TLS 1.2+, and the privacy-filtered `dana mcp` stdio firewall.

```dana
schema Expense { amount: Decimal }
source receipts = file("expenses.csv") as Expense
pipeline totals = receipts.ok |> summarize(total: sum(.amount))
sink report = stdout from totals
```

CLI surface: `check`, `run`, `dry-run`, `explain`, `test`, `format`, `schema-sync`, `infer-schema`, `fake`, `guide`, and `dana mcp`.

Verify locally with `make grammar`, `make formal`, `make oracle`, `make frontend`, `make check-phase3`, `make check-phase4`, and `make check-phase5`. See the [grammar checks](grammar/README.md), [three complete pipelines](examples/), [FFI safety proofs](docs/FFI-SAFETY.md), and [guide-only AI evaluation](docs/EVAL-PHASE5.md).

Read the [charter](docs/CHARTER.md), [reference](docs/REFERENCE.md), [privacy rules](docs/PRIVACY.md), [typed IR](docs/CORE-IR.md) and [phase gates](docs/ROADMAP.md), in that order. Historical plans are background. Resolve disagreements in the specification before coding.

Keep changes small and necessary. Zero code comments, at most 800 lines per file, zero external Rust crates and `#![forbid(unsafe_code)]` outside audited `src/ffi/`. Report actual checks and omissions. See [agent rules](AGENTS.md).
