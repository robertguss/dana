# Dana Roadmap

Current baseline: **`0.12.0-beta`** *(Phase 4 complete pending adversarial review and human approval; `1.0` decision gate next)*. The code is always the source of truth; [GUARANTEE-LEDGER.md](GUARANTEE-LEDGER.md) tracks what the proofs, runtime, and tests actually cover today versus known gaps, and [CHARTER.md](CHARTER.md) defines product boundaries.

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

### Phase 2 (`0.10.0-alpha`) — Operational Core & Adapter Architecture *(complete; cross-vendor review READY, CI green, human-approved and tagged `v0.10.0-alpha`)*
Make regulated jobs genuinely operable and eliminate fragile NIH runtime maintenance.

- [x] **Replace FFI and hand-rolled adapters with `cargo-vet`-tracked crates in `crates/dana-exec` (Slice 2C):** Kept `crates/dana-core` strictly zero-crate and `#![forbid(unsafe_code)]` forever. Deleted 100% of `crates/dana-exec/src/ffi/`, `crates/dana-exec/build.rs`, `third_party/sqlite/` (285k LOC C), hand-rolled Parquet low-level codecs, and hand-rolled PostgreSQL wire/auth, compiling 100% of workspace `.rs` files under `#![forbid(unsafe_code)]`. Replaced adapters with `flate2`, `zstd`, `getrandom`, `zeroize`, `rusqlite` (bundled+hooks+math functions), `postgres` + `tokio-postgres-rustls` + `rustls` (unlocking `bpchar`/`CHAR(n)`, mTLS `sslcert`/`sslkey`, `channel_binding`, and PgBouncer-safe unnamed queries), and `parquet` 60.2 without Arrow (unlocking `INT8..UINT64`, `BYTE_STREAM_SPLIT`, `DELTA_*`, `RLE_DICTIONARY`, DataPage V1/V2, and naive timestamps), gated by `cargo vet --locked` and `tests/audit_sources.py`.
- [x] **SQL pushdown surgery (Slice 2B):** Deleted SQLite SQL pushdown (`SqlDialect::Sqlite`, `query_sqlite_sql_group_in_tx`, `admit_sqlite_source_in_tx`) and split-radix workarounds (`INT_SPLIT_RADIX`, `SumIntSplit`, `RollingMeanIntSplit`); SQLite streams directly through the columnar VM. Added two-tier PostgreSQL SQL pushdown admission (`PgTableIdentity.{interval_cols, validated_checks}`, `PgSqlAdmissionPlan`, `admit_postgres_source_fast_in_tx`) for O(1) catalog `CHECK` proofs and single-query zero-transfer SQL-side domain admission on `numeric`/`float`/`date`/`timestamp`.
- [x] **Operational durability and governance (Slices 2A & 2D):**
  - Closed the `1+1=2` / `1+4=5` / `1+1+1+1+1=5` complementary suppression reconstruction holes across Lean (`Relations.lean`), Rust Oracle (`suppress.rs`), and VM (`vm/agg.rs`) (`h >= 2 && S >= k + h - 1`).
  - Replaced file-wide release grants with exact per-sink / per-plan `allow release "<digest>" sink <name> plan <idx> "<reason>"` targeting (plus shared-plan anti-piggyback guard) and added `releases` to `dana explain`.
  - Added mandatory owner-only `dana.ledger` (`0600`/`0700`, `O_NOFOLLOW`, `nlink == 1`, exclusive `File::lock()`) on all regulated `dana run --allow-export` and `release_budget`-governed runs, with pre-effect `prepared` → `sink_committed` → `committed`/`failed` JSONL records, cross-run `release_budget` enforcement debited at `prepared` time, `--resume <run_id>` multi-sink recovery, `--idempotency-key`, `dana ledger status [--json]`, `--expected-policy-sha256`, `--expected-lock-sha256`, `--input-manifest` + post-read file TOCTOU detection, and MCP ledger isolation.
  - Added Linux reference host deployment with OS isolation (`deploy/systemd/dana-mcp.socket`, `deploy/systemd/dana-mcp@.service`, `deploy/systemd/dana-run@.service`, `deploy/host-run.sh`, [DEPLOYMENT.md](DEPLOYMENT.md)).

### Phase 3 (`0.11.0-alpha`) — Real-World ETL Viability & Verification Depth *(complete; cross-vendor review READY, CI green, human-approved and tagged `v0.11.0-alpha`)*
Remove everyday ETL blockers and replace smoke checks with real verification.

- [x] **Close core ETL language/runtime walls (Slices 3A–3C):**
  - Safe single-segment `${param}` file path templates confined under `--root` plus single-segment `*` wildcards in `dana.policy` & `schema.lock` (exact wins, ambiguous wildcards fail closed, concrete Core IR `Grant` emission).
  - Numeric casts (`to_int`, `to_float`), bounded linear-time Thompson NFA `validate_pattern(.col, "...")` (Rust + Lean 4 lockstep), nullable-compatible joins (`T` ↔ `T?`), and `db_upsert` support after `group_by(.person_id) |> summarize(...)`.
  - Blocked `fn` shadowing of built-in scalar names (`bucket`, `coarsen`, `to_decimal`, `to_int`, `to_float`, `validate_token`, `validate_pattern`, `try_parse_*`) and fixed `column_lineage` `SemiJoin`/`AntiJoin` attribution.
  - Added fail-closed global VM/admission/sink memory caps (`--max-memory-mb` / `DANA_MAX_MEMORY_MB`, default 512 MiB; rejected on `dana mcp`) and per-summary `u32` `HashAggregateState::group_people` interning (no unencrypted disk spill).
- [x] **Formal and test depth (Slices 3D–3E):**
  - Wired all 32 `formal/DanaCore/witnesses.sexpr` pairs (`danacore witnesses` in `make formal` + `witnesses.rs`) and `observe` / `observe-released` (`--det-handle`, `--clearance`, sorted/deduped redaction tags) into Lean differential parity checks (`differential_lean/observer_parity.rs`).
  - Proved `bag_independent_of_non_ancestor_perms`, generalized `shuffle_schedule_coupling_released`, and `coupled_released_observer_noninterference` in Lean 4 (standard axioms only), covering `suppress_small_groups(drop) |> shuffle() |> public_file`.
  - Added standalone `fuzz/` (`cargo-fuzz` + `libfuzzer-sys`) covering 6 targets (`fuzz_dana_parser`, `fuzz_wire_decoder`, `fuzz_parquet_reader`, `fuzz_postgres_codec`, `fuzz_host_meta`, `fuzz_mcp_jsonrpc`) with checked-in corpora replayed on stable Rust in `fuzz_parsers.rs`.
  - Expanded `.github/workflows/ci.yml` `macos` (`macos-15`) job to run `make formal`, `cargo-vet`, `bison`, live PostgreSQL (`DANA_REQUIRE_POSTGRES=1`), clippy, and full workspace tests.

### Phase 4 (`0.12.0-beta`) — Human Review & Frontier Agent Validation *(implemented; pending adversarial review & human approval)*
Collect honest external evidence before considering `1.0`.

- [x] **Human-only concrete `explain` & plan-first review study (Slices 4A–4B):** Added CLI-only `dana explain --show-constants` (explicitly rejected on `dana mcp` and all non-`explain` subcommands; renders sanitized, credential-scrubbed concrete predicate, filter, `validate_pattern`, interpolation, `bucket`/`round_to`, `percentile`/`rolling_mean`, and `limit` constants without exposing test fixtures or live values), closed the `ValidatePattern` literal leak in masked `explain` / `dana mcp` and omitted source excerpts on failed `explain` diagnostics, upgraded `eval/review_study.py` + `eval/review_runner.py` to 8 plan-first cases tracking `viewed_source` plus per-submission ID deduplication and multi-reviewer `summarize` (ready for independent human reviewers; `0` external human sessions recorded so far, gated before `1.0`).
- [x] **Native frontier-model `dana mcp` + CLI evaluation (Slices 4C–4D):** Added lean multi-vendor harness (`eval/mcp_eval.py`) and 8 realistic multi-stage Phase 4 tasks (`eval/phase4_tasks.py`, `P01–P08`, wired into Linux + macOS CI) mounting real `dana mcp` stdio servers with separated `0700` host/workspace directories (caller UID; OS UID isolation lives in `deploy/systemd/`) and retaining full synthetic sources, transcripts, and stderr outside git. Live 24-trial evaluation uncovered and fixed two real MCP client interop bugs (strict JSON-object `_meta` params in `mcp/rpc.rs` and read-only tool `annotations` in `mcp/tools.rs`) and achieved **24/24 PASS** across Claude (`claude-sonnet-5-5-medium`, 8/8), GPT/Codex (`codex exec`, 8/8), and Gemini (`gemini-4-neon-medium`, 8/8) with 4–7 real succeeding `dana mcp` calls per task (re-verified 24/24 under the hardened Round 2 grader).
- [ ] **`1.0` decision gate (post-`0.12`):** Collect independent external human review packets (`eval/review_study.py prepare` / `summarize`) and confirm independent teams run, upgrade, and recover regulated pipelines without maintainer intervention.

---

## Key Architectural Decisions

1. **Code is always the source of truth.** Docs stay bare-minimum and code-verified; historical experiments and superseded plans live in git history, not `docs/`.
2. **Split supply-chain boundary.** `crates/dana-core` remains strictly zero-crate and `#![forbid(unsafe_code)]` forever. `crates/dana-exec` may adopt `cargo-vet`-audited crates instead of maintaining fragile hand-rolled codecs, DB wire drivers, and raw C FFI shims.
3. **One typed IR, one observer.** Every evaluator consumes checked Core IR 2.1; every agent-facing output flows through one observer implementation.
4. **Honest verification over green theater.** Silent test skips, broken differential harnesses, and smoke-test "fuzzing" are defects.

## Non-Goals & Deferred Ideas

- **Permanent non-goals (per [CHARTER.md](CHARTER.md)):** General-purpose scripting, ambient I/O, arbitrary SQL, dynamic endpoints, plugins, package registry, or anonymity guarantees against auxiliary data or malicious hosts.
- **Deferred until post-`0.12` demonstrated need:** Nested JSON/Parquet algebra (arrays/maps/structs), non-equi/range and M:N joins, timezone-aware calendars, cloud object stores, distributed execution, and interactive UIs.
