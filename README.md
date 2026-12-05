# Dana v2

Agents write declarative data pipelines. Humans review the input schemas, destinations and permissions. Dana aims to keep sensitive records out of agent context, including diagnostics and previews.

**Phase 0 contains a syntax recognizer and a proposed specification.** There is no runtime or privacy enforcement yet. Use synthetic data.

```dana
schema Expense { amount: Decimal }
source receipts = file("expenses.csv") as Expense
pipeline totals = receipts.ok |> summarize(total: sum(.amount))
sink report = stdout from totals
```

Run `make grammar` with Bison 3.8+, Python 3.8+ and a C17 compiler. See the [grammar checks](grammar/README.md) and [three complete pipelines](examples/).

Read the [charter](docs/CHARTER.md), [reference](docs/REFERENCE.md), [privacy rules](docs/PRIVACY.md), [typed IR](docs/CORE-IR.md) and [phase gates](docs/ROADMAP.md), in that order. Historical plans are background. Resolve disagreements in the specification before coding.

Keep changes small and necessary. Zero code comments, at most 800 lines per file, zero external Rust crates and `#![forbid(unsafe_code)]` outside audited `src/ffi/`. Report actual checks and omissions. See [agent rules](AGENTS.md).
