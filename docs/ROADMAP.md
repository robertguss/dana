# Six phase gates

Every row requires its evidence, adversarial review and explicit human approval before the next phase. All six phases are complete and merged on `main` (`0.8.0`, pre-1.0).

| Phase | Deliverable | Required evidence | Status |
|---|---|---|---|
| 0 · Archive and specification | Preserve the original tip on origin as `archive/v0.7` and annotated `v0.7-archive`. Replace implementation with charter, reference, privacy, IR, grammar and three examples. | Clean GCC and Clang `make grammar`, IELR zero conflicts, every example and Dana fence accepted, obsolete imperative forms rejected. Review and sign off before Rust or Lean work. | Complete (PR #39) |
| 1 · Semantics | Fresh zero-crate Rust `src/ir/`, naive row oracle and compact Lean 4 core in `formal/` (aim 3–6k lines). | All four IR theorems without proof holes, assumed results or excluded core cases. Show successful witnesses per operation. Compare canonical bytes from `danacore` and Rust on curated and randomized plans including failures. | Complete (PR #40) |
| 2 · Frontend | Fresh lexer, parser, formatter, resolver, separate type, privacy, integrity, grain and policy checks, table fixtures and offline doubles. Deliver check, format, test, fake and embedded guide. | All examples parse, check, format idempotently and pass offline tests. Pass adversarial privacy, grain and integrity rejections and grammar parity. | Complete (PR #41) |
| 3 · Streaming | Audit and selectively lift only leaf shims, SQLite, delimited, JSON and time code. Build run, pipelined column batches and fresh flat Parquet with real hybrid bit packing, statistics, projection, uncompressed/gzip/zstd. | Lean, oracle and VM agree. Fuzz parsers, test codec interoperability and measure peak RSS on multi-million-row CSV and Parquet at increasing sizes to demonstrate streaming. | Complete (PRs #43–#47; [FFI safety](FFI-SAFETY.md)) |
| 4 · Databases | Audit PostgreSQL, lock verification, schema-sync, infer-schema, parameterized pushdown including multi-row windows, dry-run and explain. | Differential equality across oracle, VM, SQLite and PostgreSQL. Prove paths exercised with plans. Pass preview leak probes. | Complete (PRs #48–#51) |
| 5 · Pilots | MCP firewall, regulated pilots and guide-only AI evaluation. The original pilots included an HTTPS adapter that Phase 0 of the 0.8.1 roadmap removes. | Real WTS-class jobs complete end to end with zero observed privacy leaks and zero external crates. Pre-register a high first-attempt threshold, publish numerator and denominator and meet it. | Complete (PRs #52–#55; [Eval 12/12](EVAL-PHASE5.md)) |

Record exact commands, environments, failures and skipped coverage. A fallback path cannot qualify an unexercised implementation.
