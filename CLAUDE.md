@AGENTS.md

Dana v2 follows the charter, reference, privacy rules, typed IR and roadmap in that order. Run the relevant `make` verification targets (`grammar`, `formal`, `oracle`, `frontend`, `check-phase3`, `check-phase4`, `check-phase5`) and report actual results. Keep changes minimal, with zero code comments, at most 800 lines per file, zero external Rust crates and `#![forbid(unsafe_code)]` outside audited `src/ffi/`.
