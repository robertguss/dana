# Dana TigerStyle & Deterministic Simulation (VOPR)

Dana adapts [TigerBeetle's TigerStyle](https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/TIGER_STYLE.md) and VOPR deterministic simulation testing to a regulated ETL compiler, streaming VM, SQL pushdown planner, and durable multi-sink runtime. Design goals are ordered strictly: **Safety -> Correctness -> Simplicity -> Performance**.

---

## 1. Mechanical Safety & Hygiene Rules

Enforced automatically by [`tests/audit_sources.py`](../tests/audit_sources.py) and `[workspace.lints]` in [`Cargo.toml`](../Cargo.toml):

1. **Zero `unsafe` across the workspace**: Every `.rs` file begins with `#![forbid(unsafe_code)]`; `unsafe_code = "deny"` and `unsafe_op_in_unsafe_fn = "deny"` at workspace level.
2. **Zero external crates in `dana-core` + `cargo-vet` in `dana-exec`**: `crates/dana-core` stays strictly zero-dependency; runtime crates in `crates/dana-exec` pass `cargo vet --locked`.
3. **Operating errors vs. programmer bugs**:
   - Invalid user `.dana` source, hostile CSV/JSONL/Parquet input, policy/lock violations, I/O faults, and memory-cap exhaustion are **operating errors**: return structured `Diagnostic` or `Result::Err` cleanly without panicking.
   - `unwrap_used`, `expect_used`, `panic`, `todo`, `unimplemented`, `dbg_macro`, and `allow_attributes` are denied workspace-wide.
4. **Split assertions & paired invariants**: In `crates/*/src/`, every `assert!` / `debug_assert!` checks one condition at a time (`assert!(a); assert!(b);` — no compound `assert!(a && b)`). Compile-time `const { assert!(...); }` blocks lock core constants (`SCALE`, `DEFAULT_BATCH_SIZE`, `MAX_LEDGER_BYTES`, `MAX_PREVIEW_ROWS`, `MIN_LITERAL_SECRET_LEN`, `FaultKind::COUNT`), and paired runtime assertions check producer/consumer boundaries (`ColumnBatch`, `VmMemoryBudget`, `LedgerState`, `execute_live_program`).
5. **Hard function-length cap (`<= 100` raw lines)**: Every Rust `fn` in `crates/*/src/` is mechanically enforced to `<= 100` lines by `tests/audit_sources.py` with zero allowlist. Split large passes by keeping control flow (`match`/`if`) centralized in the parent and pushing pure computation into cohesive leaf helpers ("push `if`s up and `for`s down").
6. **Explicit bounds on loops and recursive passes**: All graph/DAG walks and CSPRNG rejection loops carry explicit upper bounds (`0..=plans.len()`, `MAX_CONSUMER_DEPTH`, `1024` rejection attempts), and AST/IR recursive passes carry explicit depth/expansion budgets.
7. **Deterministic core (`dana-core`)**: `std::collections::HashMap` and `HashSet` are forbidden in `crates/dana-core/src/`; use `BTreeMap` and `BTreeSet` for deterministic iteration and canonical IR serialization.
8. **Bounded files and zero code comments**: Every `.rs`, `.lean`, `.py`, `.c`, `.h`, and `.y` file is `<= 800` lines and contains zero inline code comments; rationale and safety evidence live in Markdown (`docs/`).

---

## 2. Dana VOPR (`dana-vopr`)

Dana's deterministic simulator (`crates/dana-exec/src/vopr/`, CLI `dana-vopr`, CI gate `make vopr`) reproduces every run from a single `--seed <u64>` with zero external dependencies:

- **Differential Engine (`--suite diff`)**:
  - Formatter idempotency (`format(format(x)) == format(x)`) and IR digest invariance.
  - Rust `dana-core` vs. Lean 4 kernel (`danacore eval`) parity on lowered IR.
  - Multi-engine execution parity across `dana-core::oracle`, `dana-exec::vm` (`batch_size = 1` and `7`), file CSV runtime, SQLite runtime, Postgres SQL pushdown plan generation, and optional live PostgreSQL pushdown ON vs. OFF (`--pg-uri`).
  - Covers `join_many_to_one`, `left_join_many_to_one`, `anti_join`, `semi_join`, `distinct`, `where`, `derive`, nullable `Int?`, exact `Decimal`, `group_by` + `summarize`, `suppress_small_groups` (`drop` / `mask`), `suppress_small_cells`, `window` (`row_number`, `rank`, `running_sum`, `lag`, `lead`, `rolling_mean`), `redact`, `pseudonymize`, `sort`, `limit`, quarantine, and intentional grain/privacy rejections.
  - **1-minimal shrinker**: automatically delta-shrinks failing seeds to a minimal `.dana` reproducer.
- **Metamorphic Non-Interference Engine (`--suite ni`)**:
  - **Secret-value perturbation**: mutates `secret` columns to distinct-length sentinels and asserts identical public sinks, strict/human dry-run previews, and zero sentinel bytes in outputs, previews, quarantine, errors, or ledger.
  - **Row-order permutation & OOM side-channel check**: shuffles input rows and asserts identical canonical outputs, identical previews, and identical pass/fail verdicts under tight `max_memory_bytes` caps.
  - **Suppressed-group perturbation**: mutates rows inside primary-suppressed groups and asserts identical public outputs and previews.
- **Crash, FS-Fault, Torn-Ledger & OOM Engine (`--suite fault`)**:
  - Deterministic fault injection via [`crates/dana-exec/src/runtime/fault.rs`](../crates/dana-exec/src/runtime/fault.rs) (single relaxed atomic check when inactive, zero production overhead) across `StageCreate`, `CommitRename`, `LedgerAppendWrite`, `LedgerAppendSync`, `LedgerPartialWrite` (truncated line without `\n`), and `MemoryReserve`.
  - Verifies zero leftover `.dana.tmp.*` files, strict `0600` private modes, atomic prior-or-committed sink state, zero secret leakage, fail-closed torn-ledger detection, `--resume` convergence to exact unfaulted outputs across Parquet + CSV + SQLite + quarantine, and `--idempotency-key` replay safety.
- **Rare-Event Coverage Gates (`sometimes!`)**:
  - Every multi-seed run fails unless every critical rare branch (complementary suppression cascades, quarantine emission, OOM side-channel checks, all 6 fault kinds, torn-ledger rejection, `--resume`, idempotent replay, Postgres SQL plan generation) records `> 0` hits.

### Running Locally

```bash
make vopr
cargo run --release --locked -p dana-exec --bin dana-vopr -- --seed 1 --seeds 500 --suite all --require-lean
```
