---
title: Making Dana the GOAT Data Language (Steps 1–5) — Audit & Master Plan
type: feat
date: 2026-12-01
execution: code
---

# Master Implementation Plan: Making Dana the GOAT Data Language (Steps 1–5)

## Goal & Architectural Overview

Transform Dana from its current `v0.7.3` (post-Wave 4 + [PR #22](https://github.com/robertguss/dana/pull/22), commit `6ace969`) split-brain state into a sound, 100% Lean-verified, morsel-streaming, ecosystem-compatible `v1.0` data language whose static type system catches **confidentiality leaks**, **join fan-out double counting**, **unit/currency errors**, and **prompt-injection integrity flows** at compile time.

### Context & Audit Baseline

At `HEAD` (`6ace969`, including [PR #22](https://github.com/robertguss/dana/pull/22) which added Lean-checked Core IR v0.1 soundness and `coarsen` non-interference for `Plan::SuppressSmallCells` and `DeriveItem::CoarsenCol`), Dana combines an exceptional foundation—0-conflict Bison IELR(1) grammar, 23k+ LOC of genuine `sorry`-free Lean 4 proofs over Core IR v0.1, strict `#[forbid(unsafe_code)]` / zero-`unwrap` zero-crate Rust hygiene, columnar `VmTable` fast paths, and working SQLite/PostgreSQL wire clients—with five structural gaps uncovered by forensic code review and live empirical testing:

1. **Live P0 Soundness & Privacy Zero-Days:**
   - **Broken non-table type soundness & container tag laundering:** [`coerce_expr`](../../src/check/types.rs#L16240-L16267) checks only outer `actual.tags ⊆ expected.tags` on non-table types and **omits `actual.ty == expected.ty` and recursive inner container tag checks**, allowing `fn bad() : Int` returning `"not_an_int"` to compile and crash at runtime (`AddInt` primitive type error), and allowing a 3-line `fn launder(xs: List(Text)) : List(Text)` wrapper to strip `[pii]`/`[secret]` tags from `List`, `Map`, `Tuple`, `Report`, `Chart`, `Profile`, and `Table.order_tags` ([types.rs](../../src/check/types.rs#L759-L810)).
   - **Implicit-flow `order_tags` leak:** `union` ([types.rs](../../src/check/types.rs#L5893)) and `join_*` ([types.rs](../../src/check/types.rs#L8754-L8786)) hardcode `order_tags: TagSet::empty()` instead of matching [`Check.lean`](../../formal/DanaCore/Check.lean#L1809), enabling `sort_by(.gpa) |> select(.id) |> union(empty_pub) |> limit(1)` to leak `[ferpa]` rankings to public `Console`.
   - **SQL & SQLite escape hatches:** [`raw_sql`](../../src/check/types.rs#L12013-L12050) matches `schema.lock` sensitivity tags by output alias name (`SELECT ssn AS public_val` bypasses `[pii]`/`[ferpa]`), and [`files.open_sqlite`](../../src/check/types.rs#L10967-L11011) opens arbitrary host filesystem paths without workspace confinement or `dana.policy`/`schema.lock` enforcement.
   - **Unpinned attestation trust model & false metadata:** [`--attest`](../../src/attest/mod.rs#L511-L520) generates ephemeral self-signed Ed25519 keys when `--attest-key` is omitted, `dana verify` (without `--pubkey`) and `require_verified: true` ([exec.rs](../../src/runtime/exec.rs#L3647)) pass `expected_pubkey_hex: None`, and `dana run --attest` hardcodes `suppressed_rows: 0` and `inputs: Vec::new()` ([cli/mod.rs](../../src/cli/mod.rs#L1553-L1554)).
2. **Formal Verification Chasm (`0 / 13` Examples Verified) & Open `E0301` Crashes:**
   - **Zero shipped examples verify in Lean:** `try_to_core_program` ([ir.rs](../../src/runtime/ir.rs#L2183-L2251)) returns `Err(...)` and [`lower_program`](../../src/lower/mod.rs#L49-L69) skips `core::check_program` for every post-v0.1 construct (`promise`, `assert`, `for`/`while`, non-`Text` interpolation, tagged `try`/`case`, `shuffle`, `WriteTable.upsert`, ~85 `ExecPrimOp`s, ~45 `ExecHostOp`s). All 13 verified examples and all 4 benchmarks fall back to `surface-checked`.
   - **Valid Core IR v0.1 analytics queries hit internal `E0301` crashes:** `window`, `redact`, `pivot_wider`, `union`, or `fill_gaps` after `summarize`, any verb after `group_by` without `summarize`, `redact` on non-`Text`, and binding structs with `[pii]` fields fail with `E0301` because [`src/check/types.rs`](../../src/check/types.rs#L16962-L16971) and `src/core/check.rs` disagree on `TableTy` metadata. Meanwhile [`src/core/syntax.rs`](../../src/core/syntax.rs#L454-L461) added `LocalHttpAllow`/`LocalSocketAllow` and 12 `Policy` fields absent from Lean, and [`src/core/text.rs`](../../src/core/text.rs#L737-L746) cannot even decode its own `(local-http-allow ...)` wire output.
3. **Unwired Wave 3 Prototypes, Toy `CoreV02.lean` & Tooling Facades:**
   - Five Wave 3 modules—[`src/vm/spill.rs`](../../src/vm/spill.rs), [`src/stats/dp.rs`](../../src/stats/dp.rs), [`src/net/s3.rs`](../../src/net/s3.rs), [`src/stats/phase2.rs`](../../src/stats/phase2.rs), and [`src/vm/rel_ext.rs`](../../src/vm/rel_ext.rs)—have **zero callers in `src/`** (unit-tested only by `tests/wave3_*.rs`), leaving `--memory-limit`, `min_l_diversity`, `budget_ceiling`, `allow s3`, and `..R` (`RowRest`) as inert stubs; [`CoreV02.lean`](../../formal/DanaCore/CoreV02.lean) contains 174 lines of 1-line tautologies disconnected from `Check.lean`/`Eval.lean`/`Soundness.lean`/`NonInterference.lean`.
   - Wave 1–2 tooling shortcuts: [`dana lsp`](../../src/lsp/mod.rs#L430-L508) fakes `"⚡ SQL-eligible"` hints via substring matching and returns empty quickfix `CodeAction`s; [`dana lineage`](../../src/lineage/mod.rs#L69-L206) never reads function bodies; [`dana twin`](../../src/formats/twin.rs#L604-L678) uses an invertible `seed = 42` PRNG stored in `twin-manifest.json` for `--epsilon` noise, leaves `min`/`max` un-noised, and ignores extracted FK fan-out metrics; and [`dana kernel`](../../src/kernel/dag.rs#L1393) hardcodes `dry_run: dry_run || true`.
   - Supply-chain & doc drift: `third_party/sqlite/` claimed in `architecture.md` does not exist ([`build.rs`](../../build.rs) dynamically links system `-lsqlite3`), `ffi/tls.rs` omits `SSL_CTX_set_min_proto_version`, and `benchmarks/run_benchmarks.py` compares cold-subprocess `import polars` / handicapped Pandas loops / cursor-bound SQLite on 200k–500k rows without DuckDB.
4. **Engine, Parquet & SQL Pushdown Cliffs:**
   - **VM RAM amplification:** `VmTable` materializes full `Vec<Batch>` tables, `ExecPlan::SourceExpr` ([`src/vm/exec.rs`](../../src/vm/exec.rs#L484-L493)) deep-clones the entire `VmTable` (`vm_arc.as_ref().clone()`), `LoadCol` ([`src/vm/expr.rs`](../../src/vm/expr.rs#L1009)) clones full columns, CSV/Parquet scans lack projection pushdown, and `Option(T)` comparisons + `Regex::compile` fall back per row (yielding `8.65 s / 3,053 MB` RSS on Wave 4's 1 GB CSV `group_by(.region) |> summarize(n: count())`).
   - **Parquet interop:** [`parquet.rs`](../../src/formats/parquet.rs) `fs::read`s whole files into RAM without `Seek`, ignores min/max statistics, and fails on standard Polars/DuckDB/PyArrow v2 encodings (`ENC_RLE` booleans, `DELTA_BINARY_PACKED`, `DELTA_*_BYTE_ARRAY`, `BYTE_STREAM_SPLIT`, `LZ4_RAW`, `INT96`, nested `LIST`/`STRUCT`/`MAP`).
   - **`group_by |> summarize` SQL pushdown cliff:** [`formal/DanaCore/Eval.lean`](../../formal/DanaCore/Eval.lean#L2284-L2286) and [`Check.lean`](../../formal/DanaCore/Check.lean#L1860) **already** define `Summarize` in canonical ascending group-key order (`dedupAdjacentBy valListEq (insertionSortBy valListLt rawKeys)`). Only Rust `ExecPlan::Summarize` kept legacy first-seen ordering, forcing `db.table(Order) |> group_by(.country) |> summarize(...) |> sort_desc(.n) |> limit(10)` to fail pushdown ([`pushdown.rs`](../../src/plan/pushdown.rs#L7963-L7975)) and emit `SELECT * FROM "Order"`.
5. **Everyday Language Ergonomics & Unclaimed GOAT Wedge:**
   - Lambdas hardcode parameters to `Int`, `Clock` and `Math`/`Text`/`Date`/`Timestamp` namespaces are empty shells, `Map` has zero methods, CSV schemas cannot map headers with spaces (`Order ID`, `#19`), module type names share one flat namespace, and Dana has not yet extended its tag/schema engine to catch join fan-out double counting, unit mix-ups, untrusted prompt injections, or unverified AI numbers.

```mermaid
flowchart LR
  S1["Step 1: Soundness, Cleanup, Vendored SQLite & Honest Baseline"] --> S2["Step 2: Unified Checker & Lean 4 Core IR v1.0 (13/13 Verified)"]
  S2 --> S3["Step 3: Morsel Streaming, Spill, Parquet v2/S3/Arrow & SQL Pushdown"]
  S3 --> S4["Step 4: Typed Lambdas, Real ..R Row Poly, Stdlib & Aliased Headers"]
  S4 --> S5["Step 5: Grain Types, Units, [untrusted] Firewall, Metrics & SQL On-Ramp"]
```

---

## Locked Architectural Decisions & Review Notes

> [!IMPORTANT]
> **A1 — Purge Wave 3 Stubs Now, Rebuild Properly in Steps 3–4:**
> Step 1 deletes `formal/DanaCore/CoreV02.lean` and all 5 unwired Wave 3 modules (`src/vm/spill.rs`, `src/stats/dp.rs`, `src/net/s3.rs`, `src/stats/phase2.rs`, `src/vm/rel_ext.rs`), unused policy/CLI flags (`--memory-limit`, `min_l_diversity`, `budget_ceiling`, `allow s3`), and the column-dropping `..R` `RowRest` no-op; Differential Privacy (`dp_*`) is dropped from `v1.0`. Step 3 rebuilds **real** `Batch`-native columnar spill (`--memory-limit`) and capability-gated `S3Allow` Range Parquet; Step 4 rebuilds **real** monomorphized `..R` row polymorphism, $O(N+M)$ `asof_join`, `union_by_name`, and `Stats` Phase 2 wired end-to-end.

> [!WARNING]
> **A2 — Canonical Ascending Group-Key Ordering for `group_by |> summarize`:**
> `ExecPlan::Summarize` (Oracle, VM, and SQL pushdown) aligns with `formal/DanaCore/Eval.lean`'s canonical ascending group-key order (`ORDER BY k1, k2` when terminal; elided when followed by explicit `sort_by`, which appends `k1, k2` as deterministic tie-breakers). This unlocks 100% SQL `GROUP BY` pushdown, removes the `order_tags` covert channel, and restores deterministic `Lean == Oracle == VM == SQL` parity. Existing tests asserting unsorted first-seen group order will be updated to canonical group-key order.

> [!IMPORTANT]
> **A3 — Vendor Static SQLite C Amalgamation:**
> Step 1 vendors public-domain SQLite 3.47.2+ in `third_party/sqlite/{sqlite3.c,sqlite3.h,SHA256SUMS}` and compiles `libdana_sqlite3.a` directly via `$CC` + `ar` in [`build.rs`](../../build.rs) with **zero external Rust crates**, honoring `AGENTS.md` Rules #1 and #2.

> [!IMPORTANT]
> **A4 — Sequential Full-Scope Execution With Hard Gates:**
> Upon implementation kickoff, execute Steps 1 -> 5 sequentially on dedicated work, enforcing `make check-all` plus step-specific verification gates after every step before advancing.

> [!CAUTION]
> **Stricter Soundness & Attestation Behavior (Step 1):**
> Enforcing non-table type equality + recursive inner container tags in `coerce_expr`, `RawReadDB` `schema.lock` tag ceilings, workspace confinement on `files.open_sqlite`, and pinned public keys (`--pubkey` or `dana.policy` `trust pubkey "..."`) on `dana verify` / `require_verified: true` will intentionally reject unsound, tag-laundering, or self-signed scripts.

---

## Proposed Changes

### Step 1 — Immediate Truth, Soundness, Security & Supply-Chain Lock

Closes all live type-soundness and privacy bypasses, eliminates `E0301` surface-vs-Core metadata bugs, removes unwired Wave 3 theater, fixes Wave 1–2 tooling facades, vendors SQLite statically, and establishes an honest benchmark & documentation baseline.

#### 1.1 Type-Soundness, Tag-Laundering & `E0301` Fixes
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs#L16156-L16267) (`coerce_expr`):
  ```text
  // Replace non-Table coercion check with structural type + recursive inner-tag check:
  if !self.check_lty_coercible(actual, expected, span, context) {
      return expr;
  }
  ```
  `check_lty_coercible` verifies:
  1. Outer `actual.tags ⊆ expected.tags`;
  2. Structural type equality (`actual.ty == expected.ty`, or `T -> Option(T)` promotion with recursive inner check) — rejecting mismatched returns/assignments such as `fn bad() : Int` returning `"not_an_int"` at check time with `E0201`;
  3. Recursive covariant tag subsetting across inner `LTy`s of `List(el)`, `Map(k, v)`, `Tuple(elems)`, `Option(inner)`, `Result(ok, err)`, `Report(tags)`, `Chart(tags)`, `Profile(tags)`, `DynamicTable(tags)`, and `Table.order_tags` (`src_tt.order_tags ⊆ dst_tt.order_tags ∪ dst_tt.total_tags()`), closing `List(Text)` / `Map` / `Tuple` `[pii]`/`[secret]` laundering.
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs#L3576-L3618), [`src/check/types.rs`](../../src/check/types.rs#L8997-L9012), [`src/check/types.rs`](../../src/check/types.rs#L12720-L12740): Enforce homogeneous element/key/value types on `[e1, e2]`, `{k: v}`, `xs.append(v)`, and `m[k]` (unifying element sensitivity tags via `TagSet::union`).
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs#L5893), [`src/check/types.rs`](../../src/check/types.rs#L8189-L8305), [`src/check/types.rs`](../../src/check/types.rs#L8754-L8786):
  - Propagate `l.order_tags ∪ r.order_tags` on `union` and `join_*` (and union right-key tags + clear `bucketed` on `SameKeys` joins), closing the `sort_by(.gpa) |> select(.id) |> union(empty_pub) |> limit(1)` `[ferpa]` leak.
  - Match `Check.lean` tag & nullability rules on `pivot_wider`, `fill_gaps`, `distinct`, `window`, `suppress_small_groups`, and `redact` (preserving `pc` and rejecting `redact` on non-`Text`/`Text?` with located `E0201`).
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs#L13131), [`src/check/types.rs`](../../src/check/types.rs#L16962-L16971):
  - Make `unsummarize` clear `summarized = false`, `grouped_by = None`, `distinct_by = None`, and reset all `agg_kind = AggKind::Raw` on `window`, `redact`, `pivot_wider`, `union`, `fill_gaps`, and any verb following `group_by` without `summarize` — fixing all open `E0301` crashes.
  - Attach `extra_arg_tags` onto `LTy` returned by struct/enum constructors to match Core `FinishCtor`.
  - Return a sentinel `Ty::Table` on `db.table(...)` errors to prevent cascading errors, and clear recursive inner container tags on `Declassify.approve` ([types.rs](../../src/check/types.rs#L10889)).
  - Remove the no-op `ast::TypeArg::RowRest` arm ([types.rs](../../src/check/types.rs#L1079-L1081)) temporarily until real `..R` row polymorphism lands in Step 4.

#### 1.2 Host, DB, Attestation & TLS Hardening
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs#L10967-L11011), [`src/check/types.rs`](../../src/check/types.rs#L12013-L12050), [`src/runtime/exec.rs`](../../src/runtime/exec.rs#L3145-L3169), [`src/runtime/exec.rs`](../../src/runtime/exec.rs#L3580-L3625):
  - Require `RawReadDB(Db, allows: [...])` to cover the union of all sensitivity tags on `Db` in `schema.lock` (closing `SELECT ssn AS public_val` alias laundering), enforce `BEGIN READ ONLY` (Postgres) / `PRAGMA query_only = ON` (SQLite), and block `raw_sql` side effects under `dry-run`.
  - Confine `files.open_sqlite` via `is_safe_relative_path`, open `SQLITE_OPEN_READONLY`, and enforce `dana.policy`.
- **[MODIFY]** [`src/attest/mod.rs`](../../src/attest/mod.rs), [`src/check/policy.rs`](../../src/check/policy.rs), [`src/cli/mod.rs`](../../src/cli/mod.rs#L1525-L1565):
  - Add `trust pubkey "<64-hex>"` directive to `dana.policy`; require `--attest-key` on `dana run --attest` (rejecting ephemeral throwaway keys unless `--ephemeral-dev-key` is explicitly passed); require `--pubkey` or `policy.trusted_pubkeys` on `dana verify` and `read_{csv,parquet}(..., require_verified: true)` (never passing `expected_pubkey: None`).
  - Track actual read `(path, sha256)` input digests and runtime `suppressed_rows` counts inside `ExecWorld` / `VmExecStats` and write them into `AttestationPayload` (replacing hardcoded `inputs: Vec::new(), suppressed_rows: 0`), writing attested artifacts and sidecars atomically with `0600` permissions when private.
- **[MODIFY]** [`src/db/postgres.rs`](../../src/db/postgres.rs#L787-L795), [`src/db/postgres.rs`](../../src/db/postgres.rs#L945-L1039), [`src/db/sqlite.rs`](../../src/db/sqlite.rs#L532-L619), [`src/ffi/tls.rs`](../../src/ffi/tls.rs#L219-L260):
  - Unwrap `Val::OptSome(Val::Bytes)` in `encode_pg_copy_text_row` so `Option(Bytes)` encodes as `\\x<hex>` in `COPY FROM STDIN`; move pre-upsert `SELECT` inside the `BEGIN ... COMMIT` transaction; cap SCRAM PBKDF2 iterations (`<= 600_000`); set `SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION)` and cache default `SSL_CTX`.

#### 1.3 Delete Unwired Wave 3 Prototypes & Fix Wave 1–2 Tooling Facades
- **[DELETE]** [`formal/DanaCore/CoreV02.lean`](../../formal/DanaCore/CoreV02.lean) (and remove imports from [`formal/DanaCore.lean`](../../formal/DanaCore.lean) and [`formal/DanaCore/Tests.lean`](../../formal/DanaCore/Tests.lean)).
- **[DELETE]** [`src/vm/spill.rs`](../../src/vm/spill.rs), [`src/stats/dp.rs`](../../src/stats/dp.rs), [`src/net/s3.rs`](../../src/net/s3.rs), [`src/stats/phase2.rs`](../../src/stats/phase2.rs), [`src/vm/rel_ext.rs`](../../src/vm/rel_ext.rs), [`tests/wave3_dp.rs`](../../tests/wave3_dp.rs), and [`tests/wave3_spill.rs`](../../tests/wave3_spill.rs); strip dead S3/`phase2`/`rel_ext`/`..R` calls from [`tests/wave3_s3_quarantine.rs`](../../tests/wave3_s3_quarantine.rs) and [`tests/wave3_lang_stats.rs`](../../tests/wave3_lang_stats.rs) while preserving working quarantine/replay and regex tests; remove unused `--memory-limit`, `min_l_diversity`, `budget_ceiling`, and `allow s3` policy/CLI knobs until Steps 3–4.
- **[MODIFY]** [`src/lsp/mod.rs`](../../src/lsp/mod.rs#L208-L511): Retain `CheckedProgram` + `explain` pushdown splits on `OpenDoc`; compute inlay hints from real SQL/VM pushdown splits (`⚡ SQL (postgres)` vs `⚙ VM (<reason>)` + exact `[tags]` state); scope `.col` completions to the active pipeline's `TableTy`; convert LSP UTF-16 `character` offsets safely without mid-codepoint panics; cap `Content-Length` at 16 MiB; and attach real `WorkspaceEdit`s to quick-fix `CodeAction`s.
- **[MODIFY]** [`src/lineage/mod.rs`](../../src/lineage/mod.rs#L69-L245): Walk typed `CheckedProgram` / `ExecProgram` bodies (`SourceDB`, `Read*`, `Plan` column derivations/joins/declassifiers, `Write*` sinks) for real column-level sensitivity lineage, embed standalone inline SVG DAGs in `--format html`, emit spec-valid OpenLineage 1.0 JSON, and confine `fetch_modb_locked_db` to loopback with timeouts.
- **[MODIFY]** [`src/formats/twin.rs`](../../src/formats/twin.rs#L227-L1780): Replace invertible `seed = 42` SplitMix64 noise under `--epsilon` with OpenSSL `RAND_bytes` CSPRNG discrete/snapping Laplace noise (never recording a noise PRNG seed in `twin-manifest.json`), split $\varepsilon$ across marginals/quantiles, noise/clip `min`/`max`, wire FK `fanout_mean`/`fanout_stddev` into child-row synthesis, and enforce `dana.policy` + `0600` output permissions.
- **[MODIFY]** [`src/mcp/mod.rs`](../../src/mcp/mod.rs#L260-L280), [`src/formats/glob.rs`](../../src/formats/glob.rs#L687-L728), [`src/kernel/dag.rs`](../../src/kernel/dag.rs#L1393): Support `dana://db/{db}::{table}` resource reads in MCP, propagate `schema.lock` column tags when `glob.rs` loads DB tables, fix `dry_run: dry_run || true` in `dana kernel`, drop `Access-Control-Allow-Origin: *`, and execute SQL cells inside read-only transactions.

#### 1.4 Vendored SQLite Amalgamation & Honest Benchmarks / Docs
- **[NEW]** `third_party/sqlite/{sqlite3.c,sqlite3.h,SHA256SUMS}` & **[MODIFY]** [`build.rs`](../../build.rs): Vendor SQLite 3.47.2+ public-domain amalgamation, verify its SHA-256 in `build.rs` using pure-Rust SHA-256, compile `$OUT_DIR/libdana_sqlite3.a` via `$CC` (`-O2 -DSQLITE_THREADSAFE=1 -DSQLITE_ENABLE_MATH_FUNCTIONS -DSQLITE_OMIT_LOAD_EXTENSION`), and link `static=dana_sqlite3` with zero external Rust crates.
- **[MODIFY]** [`benchmarks/run_benchmarks.py`](../../benchmarks/run_benchmarks.py), [`benchmarks/RESULTS.md`](../../benchmarks/RESULTS.md), [`README.md`](../../README.md), [`AGENTS.md`](../../AGENTS.md), [`docs/CHARTER.md`](../../docs/CHARTER.md), [`docs/ROADMAP.md`](../../docs/ROADMAP.md), [`docs/design/architecture.md`](../../docs/design/architecture.md), [`docs/reference/README.md`](../../docs/reference/README.md): Add **DuckDB CLI**, report **cold CLI** vs. **warm engine** timings separately, use idiomatic `pl.scan_csv`/`pl.scan_parquet` + `np.select` + fair SQLite connectors, add **W5 (1 GB / 10M-row CSV & Parquet)**, and bring all docs + `dana guide` into single-source lockstep.

---

### Step 2 — Unified Checker & Lean 4 Core IR v1.0 (`13 / 13` Verified)

Eliminates the `surface-checked` verification gap so **every** valid Dana program lowers into a machine-checked Core IR v1.0 representation verified by both Lean 4 and `core::check_program`.

#### 2.1 Evolve `formal/DanaCore/` to Core IR v1.0 (`(dana-core 1.0 ...)`)
- **[MODIFY]** [`formal/DanaCore/Syntax.lean`](../../formal/DanaCore/Syntax.lean), [`formal/DanaCore/Check.lean`](../../formal/DanaCore/Check.lean#L1367), [`formal/DanaCore/Eval.lean`](../../formal/DanaCore/Eval.lean), [`formal/DanaCore/Soundness.lean`](../../formal/DanaCore/Soundness.lean), [`formal/DanaCore/NonInterference.lean`](../../formal/DanaCore/NonInterference.lean), [`formal/DanaCore/Text.lean`](../../formal/DanaCore/Text.lean):
  - Update `Case` typing rule (`Check.lean:1367`) to elevate branch `pc` by outer `scrut.tags` while preserving payload column/field tags on bound pattern variables (`Ok(tbl)`), auditing every `Option`/`Result` producer so outcome sensitivity resides on `scrut.tags`. Re-prove Theorems 1A–1D & 2A–2E with zero `sorry`s.
  - Add `pivotLonger`, `dedupeBy`, `shuffle` (clearing `orderTags`), and `countIf` to `Plan`, and upgrade the `suppressSmallCells` (`Plan::SuppressSmallCells`, already landed for Core IR v0.1 soundness in PR #22) non-interference predicate (`planSafeForNI` / `planSuppressSafe`) with an explicit by-column clearance precondition + `policy.minCellSize`.
  - Add `LocalHttpAllow`, `LocalSocketAllow`, `WriteTableUpsert`, and the complete `Policy` struct across Lean and [`src/core/text.rs`](../../src/core/text.rs#L737-L939) (fixing the broken Rust `decode_ty` wire decoder).
  - Introduce **signature-typed `ScalarPureOp` & `CapHostOp` descriptors** in `Syntax.lean`: any pure deterministic scalar/stdlib primitive (`Float`/`Decimal` rounding, `Text`/`Date`/`Timestamp`/`List`/`Map`/`Regex`/`Json` ops, `RecordField`, `ValToText`) carries its verified `(argTys, outTy)` signature and monotone tag join `⋃ arg.tags ∪ pc`, so Lean proves Soundness and Non-Interference once over the descriptor algebra rather than duplicating 85 boilerplate proof branches.

#### 2.2 Desugar Surface Control Flow & Make `core::check_program` Mandatory
- **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs), [`src/runtime/ir.rs`](../../src/runtime/ir.rs#L2183-L3167), [`src/lower/mod.rs`](../../src/lower/mod.rs#L49-L78), [`src/core/mod.rs`](../../src/core/mod.rs):
  - Desugar `for` and `while` loops (with `break`/`continue`/`return` + mutable local state tuples) into Core `Join`/`Jump` tail-recursive join points.
  - Desugar `promise`, `assert`, `examples`, and `test` blocks into Core `spec` functions (`inSpec = true`) using Core `Fail` and `Fake*` host operations, and desugar literal/tuple/list/nested `case` patterns into trees of 1-level Core `Case` + `If`.
  - Remove `tagged_payload_branch_fns` and make `core::check_program` **mandatory** in `lower_program` — `verified_core` is always `Some(CoreProgram)` (`core-v1.0-lean-verified`).
- **[NEW]** `tests/differential_surface_e2e.rs`: Grammar-guided `.dana` source fuzzer verifying `parse -> check -> lower (core-v1.0-lean-verified) -> danacore == Rust Oracle == Vectorized VM == SQLite Pushdown == Live Postgres Pushdown`, plus gating **13 / 13 `examples/**/*.dana`** and **all benchmark scripts** as `core-v1.0-lean-verified`.

---

### Step 3 — Morsel-Driven Streaming Engine, Spill, Parquet v2/S3/Arrow & SQL Pushdown

Transforms Dana's batch materializer into a bounded-memory morsel-driven engine, closes real-world Parquet/S3/Arrow interop gaps, and fixes the `group_by` SQL pushdown cliff.

#### 3.1 Zero-Copy `Arc` Columns, Morsel Streaming & `Batch`-Native Spill
- **[MODIFY]** [`src/vm/batch.rs`](../../src/vm/batch.rs#L85-L155), [`src/vm/expr.rs`](../../src/vm/expr.rs#L1009), [`src/vm/exec.rs`](../../src/vm/exec.rs#L484-L493), [`src/vm/parallel.rs`](../../src/vm/parallel.rs):
  - Wrap `ColumnData` (`Int(Arc<[i64]>)`, `Decimal(Arc<[i128]>)`, `Float(Arc<[u64]>)`, `Text { offsets: Arc<[usize]>, data: Arc<[u8]> }`, etc.) and `NullBitmap` backing slices in `Arc<[T]>` so `Column::clone`, `op_select`, `op_drop`, `SourceExpr`, and `LoadCol` are $O(1)$ reference-count increments instead of full-table deep copies.
  - Vectorize `Option(T)` comparisons (`==`/`!=`/`<`/`<=`/`>`/`>=`), `UnwrapOr`/`Coalesce`, and `Date`/`Timestamp` ops; hoist `Regex::compile` once at bytecode compile time (`RowInstr::RegexMatchCompiled(Arc<Regex>)`) and fix [`src/formats/regex.rs`](../../src/formats/regex.rs#L89) (`{m,n}` total instruction cap `MAX_NFA_INSTS = 16_384`, `^` anchor in `replace_all`, and `[\d]`/`[\w]`/`[\s]` inside `[...]`).
  - Replace per-operator `std::thread::scope` spawns with a persistent `MorselPool` and stream `BatchSource` morsels through `ScanCsv` (parallel chunk boundary scanner + projection pushdown decoding only needed columns) / `ScanParquet` / `ScanDb` -> `Filter` -> `Project` -> `Derive` -> thread-local radix pre-aggregation `HashAggregate` / streaming writers.
  - Eliminate `TableVal` row-boxing in `op_sort` (direct columnar gather + bounded `BinaryHeap` Top-N for `Sort |> Limit`), `op_window` ($O(N)$ sliding windows), `op_suppress_small_groups`, `op_suppress_small_cells`, `op_shuffle`, and `op_pseudonymize`; swap smaller input to hash build side in [`src/vm/ops/join.rs`](../../src/vm/ops/join.rs#L654).
- **[NEW]** `src/vm/spill.rs`: Wire `--memory-limit` through `MemoryPool` into `op_sort`, `op_hash_aggregate`, and `op_hash_join`, spilling zstd-compressed columnar `Batch` frames into `0700`/`0600` directories (with ephemeral OpenSSL AES-256-CTR encryption whenever any column or `row_tags` is sensitive) for >RAM external k-way merge sort and recursive Grace hash partitioning.

#### 3.2 Streaming Parquet v2, `S3Allow` Range Pushdown & Arrow IPC
- **[MODIFY]** [`src/formats/parquet.rs`](../../src/formats/parquet.rs): Refactor onto `Read + Seek` (seeking only 8-byte trailer + Thrift footer without `fs::read`ing whole files, reading & writing `Statistics` min/max/null_count, pruning row groups on predicates, seeking/decoding only projected column chunks one row-group at a time, and streaming row-group writes directly to `BufWriter<File>`). Add `ENC_RLE` (`3`) on `BOOLEAN` pages, `DELTA_BINARY_PACKED` (`5`), `DELTA_LENGTH_BYTE_ARRAY` (`6`), `DELTA_BYTE_ARRAY` (`7`), `BYTE_STREAM_SPLIT` (`9`), pure-Rust `LZ4_RAW` (`7`) + `SNAPPY`/`RLE_DICTIONARY` write, `INT96` timestamps, and checked `UINT64`.
- **[NEW]** `src/net/s3.rs` & `src/formats/arrow_ipc.rs`: Wire `S3Allow("bucket/prefix/", allows: [...])` end-to-end across grammar, checker, `dana.policy`, Core IR v1.0, `dry-run`, `S3.fake`, and VM (including `x-amz-security-token` in SigV4 `SignedHeaders`, virtual-hosted & path-style URLs, `ListObjectsV2` continuation tokens, and HTTP `Range:` Parquet footer + column-chunk reads), plus zero-crate **Arrow IPC** (`files.read_arrow` / `out.write_arrow` / `dana q --format arrow`) mapping directly onto `VmTable` buffers.

#### 3.3 Canonical `Summarize` Ordering & Deep SQL Pushdown
- **[MODIFY]** [`src/plan/pushdown.rs`](../../src/plan/pushdown.rs#L7963-L7995), [`src/plan/opt.rs`](../../src/plan/opt.rs#L3714), [`src/vm/ops/agg.rs`](../../src/vm/ops/agg.rs#L1090-L1481), [`src/db/postgres.rs`](../../src/db/postgres.rs#L617):
  - Align `ExecPlan::Summarize` with `Eval.lean`'s canonical ascending group-key order (`ORDER BY k1, k2`), eliding inner `ORDER BY` under `Sort` and appending `k1, k2` as tie-breakers (`ORDER BY sort_cols, k1, k2`) so `db.table(Order) |> group_by(.country) |> summarize(...) |> sort_desc(.n) |> limit(10)` pushes down as a single `SELECT ... GROUP BY ... ORDER BY ... LIMIT 10` query.
  - Prune unused columns at `SourceDB` and `Join` inputs; omit unconditional `CAST("col" AS TEXT)` and `COLLATE "C"` index-killers on native UTF-8 Postgres columns; decode binary wire format in `postgres.rs` directly into `ColumnarBatchBuilder` without intermediate `Vec<Val>` boxing; and push safe `Int`/`Decimal` arithmetic + partitioned `row_number`/`rank`/`running_sum`/`rolling_mean` windows down to SQLite 3.47 and Postgres.

---

### Step 4 — Complete Everyday Language & Stdlib Ergonomics

Removes daily friction in functions, collections, messy CSV/JSON ingestion, dates, modules, and editor support.

- **[MODIFY]** [`grammar/dana.y`](../../grammar/dana.y), [`src/syntax/parser.rs`](../../src/syntax/parser.rs), [`src/check/types.rs`](../../src/check/types.rs#L3686-L3743), [`src/check/resolve.rs`](../../src/check/resolve.rs):
  - **Typed lambdas & `Fn` types:** Add `Fn(T1, ...) -> R` type expressions (maintaining `%expect 0` in `dana.y`), optional `|x: T|` annotations, bidirectional parameter type/tag inference from expected `Fn` types, and closure capture tag propagation.
  - **Real row polymorphism (`Table(col: Ty, ..R)`):** Track open `RowVar(Ident)` in surface `FnSig` and monomorphize row-polymorphic helper calls at check/lower time so extra columns in `..R` retain their exact names, types, nullability, and sensitivity tags end-to-end while lowering cleanly to monomorphic Core IR v1.0.
  - **Complete Stdlib & `Clock`:**
    - `Clock`: `clock.now() : Timestamp`, `clock.today(tz:) : Date`, and `Clock.fixed("2026-12-01T00:00:00Z")` in `spec`/`test` blocks.
    - `List`: `.map`, `.filter`, `.fold`, `.any?`, `.all?`, `.sort`, `.reverse`, `.slice`, `.concat`, `.last`, `xs[i] -> T?`.
    - `Map`: `.size`, `.empty?`, `.has?`, `.keys`, `.values`, `.insert(k, v)`, `.remove(k)`, `.merge(other)`.
    - `Math`, `Text`, `Date`, `Timestamp`: populate namespace & method functions (`Math.{sqrt,pow,exp,ln,log10,sin,cos,min,max}`, `Text.{split,lines,replace,index_of,pad_left,pad_right,parse_timestamp}`, `Date.parse(s, fmt)` / `Timestamp.parse(s, fmt)` custom `strptime`/`strftime`, `Date - Date -> Duration`, `Date + Duration`, dynamic `n.days`/`n.hours`).
  - **Aliased messy headers (`#19`), nested columns & relational/stats verbs:**
    - Add `field_name: Ty from "Raw Header"` in `schema ... end` across CSV/TSV/JSONL/XLSX/Parquet readers/writers and `--graduate` (resolving issue `#19`).
    - Add `Json` scalar type + `List(T)` / `Struct` nested columns in `VmTable` with `|> unnest(.items)` and typed `.json_int` / `.json_text` / `.json_decimal` extractors.
    - Wire vectorized `VmTable` implementations of `asof_join` ($O(N+M)$ sorted merge scan), `left_join_many`, `full_join`, `cross_join`, `union_by_name`, `string_agg`, `arg_min`, `arg_max`, and `Stats.{anova,wilcoxon,mann_whitney,multiple_regression}` across `types.rs`, Core IR v1.0, Oracle, and VM.
  - **Module isolation & Editor support:** Enforce explicit `use` imports in `check_namespace_call`, qualify `schemas`/`structs`/`enums` by owning module to eliminate cross-file name clobbering, support `use M.{a, b}` and `use M as Alias`, and add `editors/vscode/` + TextMate `dana.tmLanguage.json` grammar.

---

### Step 5 — The GOAT Wedge: Grain Types, Units, `[untrusted]` Firewall & Metric Receipts (Wave 5)

Extends Dana's static tag & schema engine so fan-out double counting, unit/currency mix-ups, indirect prompt injections, and unverified AI metrics become compile-time errors.

- **[NEW]** `formal/DanaCore/Grain.lean` & **[MODIFY]** [`src/check/types.rs`](../../src/check/types.rs), [`formal/DanaCore/Syntax.lean`](../../formal/DanaCore/Syntax.lean):
  - **Grain & additivity types (Wave 5 A1):** Track `Grain` on `TableTy` (inferred from `schema` `key(...)` clauses already in [`src/syntax/ast.rs`](../../src/syntax/ast.rs#L120-L143), `schema.lock` primary/unique keys, `group_by`, `distinct`, `dedupe_by`, and `promise unique(...)`) and `origin_grain` + `additivity` (`Additive`, `SemiAdditive`, `NonAdditive`) on `ColSpec`. When `join_many` / `left_join_many` joins a 1-side table to an N-side table, mark left-origin measures as `FannedOut`. Calling `sum`, `mean`, `stddev`, `variance`, or unweighted `count` on a `FannedOut` measure (or `mean` on a `NonAdditive` average) emits compile error **`E0205 (GrainFanOutError)`** with a pre-aggregate or `count_distinct` fix-it, backed by machine-checked grain soundness in `Grain.lean`.
  - **Compile-time units & currency algebra:** Add `unit USD`, `unit Cents`, and `@Unit` column/type annotations checking `+`/`-`/cmp compatibility, `*`/`/` composition, and explicit `convert_unit(.cents, from: @Cents, to: @USD, factor: 0.01)`.
- **[MODIFY]** [`src/mcp/mod.rs`](../../src/mcp/mod.rs), [`src/attest/mod.rs`](../../src/attest/mod.rs), [`grammar/dana.y`](../../grammar/dana.y) & **[NEW]** `src/syntax/sql_import.rs`:
  - **`[untrusted]` prompt-injection integrity lattice (Wave 5 A3):** Block `[untrusted]` external text from reaching `RawReadDB`, URLs/headers, file paths, or un-sanitized CSV cells without explicit validation, and isolate `[untrusted]` cells inside structured MCP handles with exact row counts.
  - **First-class `metric` declarations & verifiable receipts (Wave 5 A2):** Add `metric <name>(...) : <Ty> ... end` (`%expect 0`), `dana mcp` `list_metrics` / `evaluate_metric`, and clickable HTML5 metric badges issuing Ed25519 receipts (`metric_sha256`, `formal_tier: "core-v1.0-lean-verified"`, grain proof, input SHA-256s, suppression counts) re-verifiable via `dana verify`.
  - **SQL / dbt On-Ramp (`dana check-sql` & `dana import-sql`, Wave 5 B3):** Zero-crate SQL `SELECT`/`FROM`/`JOIN`/`WHERE`/`GROUP BY`/`HAVING`/`QUALIFY`/`ORDER BY`/`LIMIT` + CTE + `{{ ref('...') }}` parser translating existing SQL against `schema.lock` into Dana `AST` / `ExecPlan` — catching fan-out grain bugs and PII leaks immediately and emitting clean `.dana` modules.

---

## Verification Plan & Hard Step Gates

### Automated Tests

Every step runs the full verification stack before advancing:

```sh
# 1. Grammar (0 Bison shift/reduce & reduce/reduce conflicts under GCC and Clang)
make grammar CC=gcc
make clean
make grammar CC=clang

# 2. Lean 4 Formal Core (zero `sorry`, zero custom axioms, `danacore` CLI smoke)
make formal

# 3. Zero-Crate Rust Toolchain (fmt, strict clippy -D warnings, rustdoc, unit & integration suites)
make oracle

# 4. Differential Equivalence (Lean danacore == Rust Oracle == Vectorized VM == SQLite/Postgres Pushdown)
make test-diff
# Starting in Step 2, once the test target exists:
cargo test --test differential_surface_e2e

# 5. Parser Fuzzing, Adversarial Privacy Red-Team Soak & Learnability Harness
make fuzz-parsers
make fuzz-soak
make learnability

# 6. Scale, Streaming & Fresh-User 1 GB CSV Gate + DuckDB/Polars/Pandas Benchmarks
make gate-wave4
make bench
make check-v10
```

### Hard Acceptance Gates per Step

1. **Step 1 Gate:** Regression tests verify all 3 live zero-days (`fn bad() : Int`, `List(Text)` tag laundering, `sort_by |> union |> limit` `order_tags` leak) + `raw_sql` alias bypass + unpinned `require_verified` fail closed; all 4+ open `E0301` cases compile cleanly; `Cargo.toml` has 0 crates; `ldd` / `otool -L` confirms SQLite is statically linked from `third_party/sqlite/`; and zero dead Wave 3 modules remain.
2. **Step 2 Gate:** `dana check examples/*.dana examples/wts/*.dana benchmarks/w*.dana` reports **`core-v1.0-lean-verified` on 100% of files**, and `differential_surface_e2e` passes 2,000+ generated `.dana` programs across Lean `danacore`, Oracle, VM, SQLite, and Postgres with zero `E0301`s.
3. **Step 3 Gate:** `dana explain --dialect postgres` on `db.table(Order) |> group_by(.country) |> summarize(...) |> sort_desc(.n) |> limit(10)` emits a single pushed `SELECT ... GROUP BY ... ORDER BY ... LIMIT 10` query; `make gate-wave4` on the 1 GB CSV (`10.77M` rows) runs typed `group_by(.region) |> summarize(n: count())` in **`< 1.0 s` and `< 150 MB` peak RSS** (down from `8.65 s / 3,053 MB`); `--memory-limit 128MB` passes external spill tests; and PyArrow 2.6 / Polars / DuckDB Parquet v2 (`ENC_RLE`, `DELTA_*`, `LZ4_RAW`) + Arrow IPC round-trips pass.
4. **Step 4 Gate:** Bidirectional typed lambdas, row-polymorphic `Table(amount: Decimal, ..R)` preserving extra columns and `[pii]` tags, `"Order ID"` aliased headers (`#19`), $O(N+M)$ `asof_join`, `unnest`, and `Clock`/`Map`/`List`/`Date.parse` E2E suites pass Oracle == VM parity.
5. **Step 5 Gate:** Fan-out `sum` after `join_many` fails with `E0205` + fix-it (`Grain.lean` verified in `make formal`), `@Cents + @USD` fails at check time, `[untrusted]` text is blocked at sinks/MCP, `evaluate_metric` receipts pass `dana verify --pubkey`, and `dana check-sql` / `dana import-sql` catches fan-out bugs on real SQL queries.

### Manual Verification

1. Run `dana check examples/*.dana examples/wts/*.dana` and confirm every file prints `core-v1.0-lean-verified`.
2. Run `dana explain --dialect postgres` on grouped top-N and join pipelines to inspect the generated index-friendly parameterized SQL.
3. Run `dana check-sql` and `dana import-sql` on an existing SQL query containing a 1-to-many join fan-out `SUM(...)` and verify the `E0205` diagnostic and generated `.dana` fix.
4. Open an attested HTML5 report in a browser, click a `metric` value and the **"Verified by Dana"** drawer, and run `dana verify --pubkey <hex> report.html` in the terminal.
