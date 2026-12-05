# Dana v2

Agents author regulated ETL. Humans control permissions. Treat source data as hostile and protect values, membership and order on every output.

Authority, highest first (specialized rules refine the reference):

1. [Charter](docs/CHARTER.md)
2. [Language reference](docs/REFERENCE.md)
3. [Privacy, integrity and grain](docs/PRIVACY.md)
4. [Single typed IR](docs/CORE-IR.md)
5. [Roadmap](docs/ROADMAP.md)

Plans are historical. Resolve conflicts before implementation. Phase 0 covers syntax and specifications only. Wait for adversarial review and human approval at each phase boundary.

- Prefer the smallest complete change. Avoid speculative abstractions. At most 800 lines per file. Zero code comments. Put rationale and safety evidence in Markdown.
- Zero external Rust crates, including development and build dependencies. No package registry. Require `#![forbid(unsafe_code)]` outside minimal audited `src/ffi/` shims. Respect the charter's native allowlist.
- One typed IR feeds every evaluator. Keep confidentiality and integrity separate. Prove grain against evaluated multiplicity. Reject unsupported operations explicitly.
- Run `make grammar` after edits and repeat clean builds with `CC=gcc` and `CC=clang` before handoff. Pair new syntax with acceptance and rejection fixtures. Report commands, failures and skipped checks honestly. Parsing establishes syntax alone.
