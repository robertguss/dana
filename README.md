# Dana v2

Agents write declarative data pipelines. Humans review the input schemas, destinations and permissions. Dana checks confidentiality and integrity labels and filters agent-facing previews and MCP responses. Regulated use depends on host isolation and release review.

Dana `0.8.0` implements a zero-conflict grammar, a zero-crate Rust frontend, typed Core IR, and a pipelined batch VM. It handles CSV/TSV, JSON/JSONL, flat Parquet, SQLite 3.54.1, and PostgreSQL, with parameterized SQL pushdown for supported plans. Lean 4 checks four theorems about the pure model under explicit premises. The [guarantee ledger](docs/GUARANTEE-LEDGER.md) describes what the proofs, implementation, and test suite cover. Paginated HTTPS remains in the current CLI and is outside the first-release scope in the charter.

```dana
schema Expense { amount: Decimal }
source receipts = file("expenses.csv") as Expense
pipeline totals = receipts.ok |> summarize(total: sum(.amount))
sink report = stdout from totals
```

Run `dana --help` for usage or `dana --version` for the installed version. Subcommands include `check`, `run`, `dry-run`, `explain`, `test`, `format`, `schema-sync`, `infer-schema`, `fake`, `guide`, and `dana mcp`.

Verify locally with `make grammar`, `make formal`, `make oracle`, `make frontend`, `make check-phase3`, `make check-phase4`, and `make check-phase5`. See the [grammar checks](grammar/README.md), [three complete pipelines](examples/), [FFI safety review](docs/FFI-SAFETY.md), and [guide-only AI evaluation](docs/EVAL-PHASE5.md).

Read the [charter](docs/CHARTER.md), [reference](docs/REFERENCE.md), [privacy rules](docs/PRIVACY.md), [typed IR](docs/CORE-IR.md) and [phase gates](docs/ROADMAP.md), in that order. Historical plans are background. Resolve disagreements in the specification before coding.

Keep changes small and necessary. Zero code comments, at most 800 lines per file, zero external Rust crates during Phase 0 and `#![forbid(unsafe_code)]` outside audited `src/ffi/`. Report actual checks and omissions. See [agent rules](AGENTS.md).
