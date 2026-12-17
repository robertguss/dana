# Dana Roadmap

Current baseline: **`0.10.0-alpha`** *(Phase 2 implemented and verified; awaiting adversarial review and human approval before tagging `v0.10.0-alpha`)*. The code is always the source of truth; [GUARANTEE-LEDGER.md](GUARANTEE-LEDGER.md) tracks what the proofs, runtime, and tests actually cover today versus known gaps, and [CHARTER.md](CHARTER.md) defines product boundaries.

> **Execution rule:** Every phase below receives its own deep-dive `/plan`, adversarial review, and explicit human approval before implementation. No phase closes while required verification checks silently skip. All targets remain pre-1.0 (`0.x.y`) until external teams independently operate, upgrade, and recover real workflows without maintainer intervention.

---

## Locked Remediation Phases

### Phase 0 (`0.9.1-alpha`) — Soundness, Security & Verification Truth *(complete; cross-vendor review READY and human-approved)*
Highest trust-impact fixes first.

- [x] **Fix broken VM differential verification:** Updated `cases::base_request()` in `crates/dana-exec/tests/vm_differential/cases.rs` (built-in tags and `minimum: 5`), fixed ill-typed randomized IR generation, verified Lean exit status (`0`/`1`), and required explicit `Ok` vs exact `(FailureStage, Code)` assertions in `vm_differential.rs` so all 80 randomized trials (`>= 60` `Ok` + VM `Arithmetic`) and all 10 Core IR error codes (2 `Check`, 4 `Admission`, 4 `Vm`) execute Lean, Oracle, and VM cleanly.
- [x] **Fix operator-CLI and MCP security gaps:**
  - Routed CLI `run`/`dry-run` error paths (`args.rs`, `runtime/mod.rs`, `dry_run.rs`) through `build_operator_secret_rules(cfg)` before workspace load/check, scrubbed URI credentials on unknown flags/args, omitted raw policy/lock paths on read/parse errors, and switched all `src/` env scans to panic-free `vars_os`.
  - Kept bare `dry-run` 100% fail-closed on protected jobs and kept `--allow-preview` as the single human opt-in showing policy-authorized non-`"secret"` values/diffs while wrapping both incoming and existing DB `before` `Trust::Untrusted` text/bytes in `[UNTRUSTED_TEXT:sha256:...:len=N]` handles and hiding raw runtime decode errors whenever any touched source or sink `schema.lock` entry contains `"secret"`.
  - Refused `dana mcp` startup when `DANA_SECRET_*`, `DANA_DB_*`, or `DANA_ROOT` are set in the environment, removed ambient env reads from offline `McpConfig`/`FirewallContext`, and enforced fail-closed Linux `ulimit -v` and non-Linux `/bin/ps` (cleared env, fail-closed on spawn/parse/liveness failure) RSS supervision on MCP compiler workers.
- [x] **Fix `dana-core` static soundness holes:**
  - Propagated table and ancestor `read` origins (`table_origins` + `read_ancestors`) into `Agg::Count`, constant-arg `Summarize`/`Window`, constant `Derive`, `Redact`, and `Longer`, and rejected duplicate logical source targets in Rust and Lean 4 lockstep (`make formal` 291/291 jobs, 0 `sorry`/custom axioms) plus runtime physical source deduplication (file/SQLite identities in `preflight.rs`, SQLite view-to-table `EXPLAIN` rootpage coverage in `sqlite_lock.rs`/`db_session.rs`, and live PostgreSQL catalog `(system_identifier, db_oid, covered_oids)` resolution across partitions/views in `db_session.rs` with conservative fallback).
  - Closed multi-job `membership`/`order` integrity and confidentiality laundering (`host/lock.rs`, `frontend/lower_sources.rs`, `frontend/policy.rs`, `db/sqlite_lock.rs`, `db/postgres/catalog.rs`) by persisting optional `untrusted` `row`/`order` floors in `schema.lock` (monotonically preserved on matched entries in `schema-sync`), removing column-tag floor inflation in `check_locked_file_sink`, folding all `lock.columns` on file reads under `extra_columns: ignore`, propagating existing `db_upsert` destination `row`/`row_trust` and secondary unique-key column confidentiality/integrity into job-wide effect dependencies (`upsert_conflict_outcome`), and rejecting unmodelled, partition-local, ready-but-invalid, or extra live SQLite/PostgreSQL unique constraints on `db_upsert` targets.
- [x] **Fix FFI edge hazards and verification visibility:**
  - Validated `tail` address bounds before `offset_from`, rejected interior NUL, added `in_row` + `col < column_count()` guards, explicit negative-length errors, and `sqlite3_errcode` OOM checks in `crates/dana-exec/src/ffi/sqlite.rs`; paired `SSL_get_verify_result` with `SSL_get1_peer_certificate` in `crates/dana-exec/src/ffi/tls.rs`.
  - Classified post-check runtime failures via canonical error codes with host-path scrubbing in `eval/phase5_outputs.py` (`T14` reproduced as `duplicate_key`).
  - Added `Makefile` `check-env` skip warnings (Linux + macOS Homebrew Postgres binaries and `pyarrow.parquet`, wired into `oracle`, `check-phase3`, `check-phase4`, `check-phase5`) and `check-all-strict` target.

### Phase 1 (`0.9.2-alpha`) — Aggressive Pruning & Code Consolidation *(complete; cross-vendor review READY and human-approved)*
Cut dead weight accumulated during Phase 1.5 and chronological slice delivery.

- [x] **Prune `eval/` (-6.4k LOC / 46 files):** Deleted committed `eval/results/` logs (24 files), all 10 single-use `eval/agent_*.py` runners, `eval/agent_session.py`, `eval/chat_adapter.py`, `eval/heldout_free.py`, `eval/contract_filter.py`, the 3 hardcoded report parsers (`contract_report.py`, `destination_report.py`, `heldout_report.py`), and the 5 static-log `test_agent_*.py` CI gates (migrating their 4 unique live-module unit checks into `eval/phase5_guide_eval.py --unit-test`). Retained only the reusable synthetic output grader, fixtures, and Phase 4 review study scaffold (`12` files total).
- [x] **Prune `dana-core` and `dana-exec` bloat:**
  - Deleted `crates/dana-core/src/discover/quarantine.rs` (shrinking `dana mcp` from 7 to 6 tools), dead `ir/approval.rs`, the duplicated immutable AST walker in `frontend/params.rs`, `frontend/grain.rs::line_hint`, dead Parquet batch/pruning/duration plumbing (`read_parquet_batches`, `RowGroupPred`/`stats.rs`, `dana.duration_columns`, `ParquetCompression::from_codec`), and ~201 LOC of zero-caller runtime/codec helpers (retained SQLite `-DSQLITE_ENABLE_FTS5`, `-DSQLITE_ENABLE_RTREE`, and `-DSQLITE_ENABLE_MATH_FUNCTIONS` after compatibility testing confirmed existing SQLite views and trigger-maintained FTS5/RTree tables depend on them).
  - Consolidated live operator `stdout` (`crates/dana-exec/src/runtime/sinks.rs`), strict `dry-run` canonical-sort buffering and untrusted destination-membership diff gating (`crates/dana-exec/src/runtime/dry_run.rs`), and `dry_run_render.rs` onto `dana_core::oracle::observer` (`table_visibility`, `StructurePolicy`, `observe_cell_bytes`, `observe_cell`), and enforced untrusted-structure withholding/canonical sorting in lockstep across Rust `agent = true` and `formal/DanaCore/Visibility.lean`.
  - Reorganized all chronological `slice1*`/`remediation_*`/`phase1_*` test files across `dana-core` and `dana-exec` into domain suites (shrinking `dana-exec` from 29 to 17 domain test targets, eliminating verified duplicates in `phase1_workflows/interop_pg.rs`), and unified all test temporary directories (outside `EphemeralPostgres`'s cluster-scoped `Drop`) onto shared RAII `common/temp.rs`.

### Phase 2 (`0.10.0-alpha`) — Operational Core & Adapter Architecture *(implemented & verified; awaiting adversarial review and human approval)*
Make regulated jobs genuinely operable and eliminate fragile NIH runtime maintenance.

- [x] **Replace FFI and hand-rolled adapters with `cargo-vet`-tracked crates in `crates/dana-exec` (Slice 2C):** Kept `crates/dana-core` strictly zero-crate and `#![forbid(unsafe_code)]` forever. Deleted 100% of `crates/dana-exec/src/ffi/`, `crates/dana-exec/build.rs`, `third_party/sqlite/` (285k LOC C), hand-rolled Parquet low-level codecs, and hand-rolled PostgreSQL wire/auth, compiling 100% of workspace `.rs` files under `#![forbid(unsafe_code)]`. Replaced adapters with `flate2`, `zstd`, `getrandom`, `zeroize`, `rusqlite` (bundled+hooks+math functions), `postgres` + `tokio-postgres-rustls` + `rustls` (unlocking `bpchar`/`CHAR(n)`, mTLS `sslcert`/`sslkey`, `channel_binding`, and PgBouncer-safe unnamed queries), and `parquet` 60.2 without Arrow (unlocking `INT8..UINT64`, `BYTE_STREAM_SPLIT`, `DELTA_*`, `RLE_DICTIONARY`, DataPage V1/V2, and naive timestamps), gated by `cargo vet --locked` and `tests/audit_sources.py`.
- [x] **SQL pushdown surgery (Slice 2B):** Deleted SQLite SQL pushdown (`SqlDialect::Sqlite`, `query_sqlite_sql_group_in_tx`, `admit_sqlite_source_in_tx`) and split-radix workarounds (`INT_SPLIT_RADIX`, `SumIntSplit`, `RollingMeanIntSplit`); SQLite streams directly through the columnar VM. Added two-tier PostgreSQL SQL pushdown admission (`PgTableIdentity.{interval_cols, validated_checks}`, `PgSqlAdmissionPlan`, `admit_postgres_source_fast_in_tx`) for O(1) catalog `CHECK` proofs and single-query zero-transfer SQL-side domain admission on `numeric`/`float`/`date`/`timestamp`.
- [x] **Operational durability and governance (Slices 2A & 2D):**
  - Closed the `1+1=2` / `1+4=5` / `1+1+1+1+1=5` complementary suppression reconstruction holes across Lean (`Relations.lean`), Rust Oracle (`suppress.rs`), and VM (`vm/agg.rs`) (`h >= 2 && S >= k + h - 1`).
  - Replaced file-wide release grants with exact per-sink / per-plan `allow release "<digest>" sink <name> plan <idx> "<reason>"` targeting (plus shared-plan anti-piggyback guard) and added `releases` to `dana explain`.
  - Added mandatory owner-only `dana.ledger` (`0600`/`0700`, `O_NOFOLLOW`, `nlink == 1`, exclusive `File::lock()`) on all regulated `dana run --allow-export` and `release_budget`-governed runs, with pre-effect `prepared` → `sink_committed` → `committed`/`failed` JSONL records, cross-run `release_budget` enforcement debited at `prepared` time, `--resume <run_id>` multi-sink recovery, `--idempotency-key`, `dana ledger status [--json]`, `--expected-policy-sha256`, `--expected-lock-sha256`, `--input-manifest` + post-read file TOCTOU detection, and MCP ledger isolation.
  - Added Linux reference host deployment with OS isolation (`deploy/systemd/dana-mcp.socket`, `deploy/systemd/dana-mcp@.service`, `deploy/systemd/dana-run@.service`, `deploy/host-run.sh`, [DEPLOYMENT.md](DEPLOYMENT.md)).

### Phase 3 (`0.11.0-alpha`) — Real-World ETL Viability & Verification Depth
Remove everyday ETL blockers and replace smoke checks with real verification.

- **Close core ETL language/runtime walls:**
  - Safe parameterized/template file paths confined under `--root`.
  - Numeric casts (`to_int`, `to_float`), regex or custom `validate_pattern`, nullable-compatible joins, and `db_upsert` support after `group_by(.person_id) |> summarize(...)`.
  - Fix `fn` shadowing collision with built-in scalar names (`bucket`, `coarsen`, etc.) and `column_lineage` `SemiJoin`/`AntiJoin` attribution.
  - Global VM memory caps/spill (joins, sorts, windows, `median`/`percentile`, key sets) and deduplicate `HashAggregateState::group_people` allocations.
- **Formal and test depth:**
  - Wire `formal/DanaCore/witnesses.sexpr` and `observer` into Lean differential checks.
  - Prove unified `suppress_small_groups(drop) |> shuffle() |> public_file` confidentiality in Lean.
  - Replace deterministic `fuzz_parsers.rs` smoke loops with coverage-guided fuzzing (`cargo-fuzz`) covering the Dana parser, wire decoder, Parquet, Postgres, `schema.lock`/`dana.policy`, and MCP JSON-RPC.
  - Expand macOS CI (`.github/workflows/ci.yml`) to run full Rust, formal, and Postgres checks.

### Phase 4 (`0.12.0-beta`) — Human Review & Frontier Agent Validation
Collect honest external evidence before considering `1.0`.

- **Real timed human review:** Run the review study with independent human reviewers (surfacing concrete predicate constants in human review mode so thresholds are auditable without reading raw code).
- **Native frontier-model evaluation:** Evaluate frontier coding models (Claude, GPT/Codex, Gemini) using real `dana mcp` + CLI workflows on realistic multi-stage pipelines, retaining full synthetic sources and stderr on every failure.
- **`1.0` decision gate (post-`0.12`):** Only when independent teams run, upgrade, and recover regulated pipelines without maintainer intervention.

---

## Key Architectural Decisions

1. **Code is always the source of truth.** Docs stay bare-minimum and code-verified; historical experiments and superseded plans live in git history, not `docs/`.
2. **Split supply-chain boundary.** `crates/dana-core` remains strictly zero-crate and `#![forbid(unsafe_code)]` forever. `crates/dana-exec` may adopt `cargo-vet`-audited crates instead of maintaining fragile hand-rolled codecs, DB wire drivers, and raw C FFI shims.
3. **One typed IR, one observer.** Every evaluator consumes checked Core IR 2.1; every agent-facing output flows through one observer implementation.
4. **Honest verification over green theater.** Silent test skips, broken differential harnesses, and smoke-test "fuzzing" are defects.

## Non-Goals & Deferred Ideas

- **Permanent non-goals (per [CHARTER.md](CHARTER.md)):** General-purpose scripting, ambient I/O, arbitrary SQL, dynamic endpoints, plugins, package registry, or anonymity guarantees against auxiliary data or malicious hosts.
- **Deferred until post-`0.12` demonstrated need:** Nested JSON/Parquet algebra (arrays/maps/structs), non-equi/range and M:N joins, timezone-aware calendars, cloud object stores, distributed execution, and interactive UIs.
