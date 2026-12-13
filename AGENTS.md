# Dana v2

Agents author regulated ETL. Humans control permissions. Treat source data as hostile and protect values, membership and order on every output.

Authority, highest first (specialized rules refine the reference):

1. [Charter](docs/CHARTER.md)
2. [Language reference](docs/REFERENCE.md)
3. [Privacy, integrity and grain](docs/PRIVACY.md)
4. [Single typed IR](docs/CORE-IR.md)
5. [Roadmap](docs/ROADMAP.md)

The code is always the source of truth; resolve spec/code drift before building on top of it. Wait for adversarial review and human approval at each phase or release boundary.

- Prefer the smallest complete change. Avoid speculative abstractions. At most 800 lines per file. Zero code comments. Put rationale and safety evidence in Markdown.
- Keep `crates/dana-core` strictly zero-crate and `#![forbid(unsafe_code)]`. Keep `crates/dana-exec` unsafe code confined to minimal audited `crates/dana-exec/src/ffi/` shims, gate any future `crates/dana-exec` runtime dependencies on explicit `cargo-vet` review, preserve zero external crates unless vetted, and respect the charter's native allowlist. No package registry.
- One typed IR feeds every evaluator. Keep confidentiality and integrity separate. Prove grain against evaluated multiplicity. Reject unsupported operations explicitly.
- Run `make grammar` (clean `CC=gcc` and `CC=clang`), `make formal`, `make oracle`, and relevant phase gates before handoff. Pair new syntax with acceptance and rejection fixtures. Report commands, failures and skipped checks honestly.
