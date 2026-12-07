# Dana v2 (`0.8.0`) — Brutal Audit, Landscape Grounding & Multi-Phase Roadmap

> **Snapshot:** `HEAD` (`920d7ae`, `Cargo.toml` `0.8.0`, `2026-12-07`)
> **Footprint:** `44,819` LOC Rust (`129` files, `0` external crates) · `24,567` LOC Lean 4 (`93` `.lean` files, `97` files / `24,733` lines total in `formal/`) · `19,726` LOC Rust tests (`51` files) · `722` LOC Bison grammar · `1,157` LOC eval scripts
> **Status:** Locked Draft for **multi-model adversarial review (`cross-review` / `plan-audit`)** before any code or authority-doc edits. Every phase below will receive its own dedicated `/plan` and adversarial review before implementation.

**Reading Convention:** Throughout this document, **Verified Facts** (backed by exact `file:line`, observed command output, or published live sources) are explicitly separated from **Engineering Judgment & Proposals**. Nothing in `docs/CHARTER.md`, `docs/REFERENCE.md`, `docs/PRIVACY.md`, `docs/CORE-IR.md`, or `docs/ROADMAP.md` has been modified yet.

---

## 0. Executive Summary

- **Do not scrap Dana.** The core thesis—*AI agents author declarative ETL under a human-owned policy, with separate Confidentiality × Integrity information-flow control (IFC), compile-time semantic grain safety, and a privacy-firewalled MCP transport*—sits at the exact frontier of 2025–2026 AI security and data-engineering research (DeepMind CaMeL, Microsoft FIDES, SAMOS, USENIX Picachv, dbt Fusion/SDF).
- **The v2 reset paid off structurally:** Deleting Mo imperative loops, DanaBook (`6.2k` LOC), dual-IR split-brain, and 14 CLI subcommands cut Rust from `178k → 44.8k` LOC and unified the frontend on one typed Core IR.
- **However, `0.8.0` is NOT ready for personal daily ETL or external developer promotion.** Five structural failures block real use and credibility today:
  1. **Unusable grain false positives + missing ETL primitives:** Live `dana check` rejects `sum(.gross - .tax)`, `sum(to_decimal(.qty) * .price)` (TPC-H Q1), `sum(if .active { .amount } else { 0.00 })`, `count_if(.active and .amount > 0.00)`, any `sum`/`mean`/`count_if` after `union`, and `.ts + .dur`.
  2. **Permanent source-outcome tainting + doc-only governance:** No program declaring any tagged source can ever write a public file (`private: false, allows: []`) or visible `stdout`, even after full host-approved suppression + shuffle + declassification; 7 core operational guarantees in `docs/PRIVACY.md` have zero code behind them.
  3. **Formal-verification loopholes & 4× bloat:** `formal/` is `24,567` LOC (`3.3×` AWS Cedar's entire Lean 4 formalization) due to brute-force `do`-unfolding boilerplate, while `DanaCore.confidentiality` leaves `suppress |> shuffle` uncovered and `DanaCore.integrity` Collapses all `.file`/`.https` sources to 100% identical trusted inputs.
  4. **`dana mcp` `dry_run` side channel & runtime/pushdown cliffs:** Protected `dry_run` fires live DB + authenticated HTTPS calls and discards results/errors (timing/network oracle + exit 0 when DB is down); SQL pushdown wraps every base table in `ROW_NUMBER()` (defeating DB index scans); `mat_slots` leaks intermediates until exit; windows are `O(P²)`.
  5. **Zero-crate plumbing tax (`14.1k` LOC = `31%` of `src/`):** Hand-rolling Parquet, Postgres, and HTTP/1.1 produced shallow adapters that reject Snappy, Parquet v2 encodings, extra JSON/Parquet columns, Postgres `UUID`/`JSONB`/`TIMESTAMP`/views, static HTTPS `?` query params, `POST`, custom headers, and `429` retries.

---

## 1. Baseline Local Verification Evidence (Observed on `920d7ae`)

### 1.1 Verification Commands Run (Read-Only on Tracked Files)

| Command | Exit | Key Observed Output / Timing | Caveats / Skips |
| --- | ---: | --- | --- |
| `python3 -B tests/audit_sources.py` | `0` | `Lean 24567`; size, FFI boundary, zero-crate, SHA-256, and comment checks passed | None |
| `make grammar CC=gcc` & `CC=clang` | `0` | `0 conflicts \| 3 examples \| 6 good tests \| 5 doc snippets \| 52 bad tests rejected \| 57 invalid byte sequences rejected` | None |
| `cargo fmt --all -- --check` | `0` | Clean | None |
| `cargo clippy --locked --all-targets -- -D warnings` | `0` | `26.24s`, 0 warnings | None |
| `RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps` | `0` | `3.27s`, 0 warnings | None |
| `make formal` | `0` | `279` Lean jobs built; axioms strictly subset of `[propext, Classical.choice, Quot.sound]`; `danacore check/fmt` + `tests/audit_formal.py` passed | `audit_formal.py` does not check `partial` or theorem signatures |
| `cargo test --locked --all-targets` | `0` | `33.39s` compile, 0 failures across all 22 test targets | **Local skips:** `postgres` and `pyarrow` absent on host; `tests/db_differential.rs:31` silently skipped SQLite too (`0.00s`); `tests/codec_interop.rs:709-725` skipped DuckDB/PyArrow interop |
| `make frontend` | `0` | `DANA_REQUIRE_BISON=1`, `guide`, and all 3 examples (`check`/`test`/`format` idempotence/`fake`) passed | None |
| `python3 -B eval/phase5_guide_eval.py --dana-bin ./target/debug/dana --self-test` | `0` | `12/12` reference tasks + `5` negative checks passed | Tests author's own reference solutions, not hidden inputs |
| `python3 -B tests/bench_streaming.py` (`--release`) | `0` | `5M` CSV: `10.009s`, `18.78 MiB` RSS (from `500k` at `17.16 MiB`); `5M` Zstd Parquet: `9.362s`, `22.20 MiB` RSS (from `500k` at `21.75 MiB`) | Keyless single-path `where \|> derive \|> select` over 500× repeated 10k rows; no `key(...)`, joins, sorts, groups, or windows |

### 1.2 Live Everyday-ETL Probe Against `./target/debug/dana check`

Five minimal valid single-table ETL programs were compiled against `./target/debug/dana check` in a temp directory with matching `schema.lock` and `dana.policy`. **All 5 failed:**

| Probe Expression | Observed Diagnostic | Root Cause |
| --- | --- | --- |
| `summarize(net: sum(.gross - .tax))` | `error[E0205]: combining operands from overlapping source origin` | `src/ir/expr.rs:40-46` |
| `summarize(rev: sum(to_decimal(.qty) * .price))` | `error[E0205]: nonlinear product of variable operands` (and same-origin) | `src/ir/expr.rs:40-46,81-86` |
| `summarize(tot: sum(if .active { .amount } else { 0.00 }))` | `error[E0205]: non-additive expression dependency` | `src/ir/expr.rs:40-46,63-69` |
| `summarize(n: count_if(.active and .amount > 0.00))` | `error[E0205]: combining operands from overlapping source origin` | `src/ir/expr.rs:40-46`, `src/ir/aggregate.rs:30` |
| `derive(end_ts: .ts + .dur)` | `error[E0102]: arithmetic requires matching numeric types, found Timestamp and Duration` | `src/ir/expr.rs:4-6,22`, `src/frontend/types.rs:651` |

---

## 2. Subsystem-by-Subsystem Brutal Audit

### 2.1 What Genuinely Works (Verified Facts)

- **Clean zero-conflict declarative syntax:** Bison IELR(1) `%expect 0`, strict UTF-8/bidi/control rejection, lossless canonical formatter, clean `schema`/`source`/`pipeline`/`fn`/`sink`/`test` DAG separation (`grammar/dana.y`, `src/frontend/`).
- **Real mechanized grain core:** `DanaCore.grain_soundness` (`formal/DanaCore/Grain.lean:100-125`) tracks exact multiset occurrence lineage (`formal/DanaCore/History.lean:15-25`, never collapsed to sets), proves join multiplicities with outer padding exclusion (`formal/DanaCore/JoinLineage.lean:33-94`), dedupe recovery (`formal/DanaCore/Recovery.lean:22-70`), and group/window multiplicity bounds `≤ 1` (`formal/DanaCore/Grain.lean:31-79`).
- **Unconditional pagination & CSV cell safety in Lean:** `safeExecution` (`formal/DanaCore/SinkSafety.lean:131-160`) unconditionally proves every emitted `RequestEvent` satisfies host/path/query-key grants and every sanitized CSV cell satisfies `safeCell`.
- **Leaf security hygiene:** `#![forbid(unsafe_code)]` across `src/` outside 5 audited FFI leaves (`docs/FFI-SAFETY.md`); SHA-256-verified static SQLite 3.54.1 (`build.rs`); OpenSSL 3 TLS 1.2+ with hostname/IP checks (`src/ffi/tls.rs`); SSRF non-global IP blocking + DNS pinning (`src/net/https/ssrf.rs:30-145`); bounded gzip/zstd decompression (`src/net/https/http1.rs:341-354`); JSON-RPC 2.0 frame/schema hardening in `dana mcp` (`src/mcp/rpc.rs`, `src/mcp/tools.rs`).
- **Bounded-RSS single-path keyless file streaming:** `18.78 MiB` (CSV) and `22.20 MiB` (Zstd Parquet) flat across `500k–5M` rows (`tests/bench_streaming.py`).

---

### 2.2 Language Expressiveness, Grain False Positives & DX (`src/frontend/`, `src/ir/`)

#### Verified Facts
- **Tiny scalar primitive set:** Only 8 unary ops (`Neg`, `Not`, `Trim`, `Lower`, `Empty`, `Coarsen`, `ValidateToken`, `ToDecimal`), 14 binary ops, `bucket`, `.round_to`, `if/else`, and `${...}` (`src/ir/mod.rs:134-160`, `src/frontend/types.rs:236-697`).
- **Grain false positives & dead ends:**
  - Same-origin rule (`src/ir/expr.rs:40-46`) + variable-product rule (`src/ir/expr.rs:81-86`) reject all 4 single-table aggregations in §1.2 plus `pivot_wider |> derive(tot: (.q1 ?? 0.00) + (.q2 ?? 0.00)) |> summarize(sum(.tot))`.
  - `Op::Union` fans out every column and drops all keys (`src/ir/plan.rs:108-114`), while `recoverable` returns `false` on `Op::Union` (`src/ir/grain.rs:121`). **No `sum`/`mean`/`count_if` can ever execute after `union`**, making the compiler's own repair hint (`src/frontend/grain.rs:133`: `"or dedupe on a certified unique origin key"`) factually false.
  - `count_if` output is marked `NonAdditive` (`src/ir/aggregate.rs:83`), preventing re-summing across coarser groups despite being additive like `count`/`sum`.
- **Missing everyday ETL primitives:**
  - **Temporal:** Zero `Date`/`Timestamp`/`Duration` arithmetic, zero component extraction (`year`/`month`/`day`/`hour`/`dow`), no `Timestamp -> Date`, no timezone conversion (UTC `Z` only, `src/frontend/literal.rs:216`), no non-ISO parsing, no `now()`/`today()`.
  - **Text:** No `.upper`, `.len`, `.starts_with`, `.ends_with`, `.replace`, `.slice`/substring, `.split`, regex, or Unicode case folding. `${...}` prints absent values as literal `"none"` (`docs/REFERENCE.md:11`).
  - **Casts & Math:** Only `to_decimal(Int)` (`src/frontend/types.rs:340-353`). No `parse_int`/`parse_decimal`/`parse_date` (despite `docs/PRIVACY.md:61` promising scalar parsing discharge), no `%`, `abs`, `floor`, `ceil`, scalar `min`/`max`, `Float.round_to`.
  - **Language & Workflow:** No comments (`docs/REFERENCE.md:7`), no multi-file `import`/`use` (`src/frontend/parser.rs:184-212`), no CLI runtime `--param` (`src/runtime/args.rs:156-283`, contradicting `docs/PRIVACY.md:43`), no `else if` (`src/frontend/parser_expr.rs:274-276`), no `match`/`let`/`in [...]`, no null-narrowing after `!= none` (`src/frontend/types.rs:269-294`), tight depth caps (`MAX_PARSE_DEPTH = 32` at `src/frontend/parser.rs:16`; `MAX_EXPR_DEPTH = 40` at `src/frontend/types.rs:16`).
  - **Relational & Adapters:** Joins require identical column names *and* nullability (`src/frontend/lower_verbs.rs:161`); no full outer/cross/non-equi/many-to-many joins; no `string_agg`/`first`/`last`/`bool_and`; windows require `order_by` and hardcode `lag`/`lead` offset 1 (`src/frontend/parser_verbs.rs:188-210,438-484`); exact flat JSON/CSV/Parquet schema matching rejects any extra upstream column (`docs/REFERENCE.md:44`, `src/frontend/doubles.rs:312-316`); HTTPS bans `?` in paths (`src/host/mod.rs:170`), making static query parameters impossible.
- **Barebones diagnostics & unusable `dana test` failures:**
  - Single fail-fast error only; `Diagnostic::render` (`src/frontend/mod.rs:65-80`) omits source excerpts, carets, and `sp.end`; `src/frontend/resolve.rs:103-105` prints raw byte offsets; `src/frontend/parser.rs:79` omits actual token found.
  - `run_tests` (`src/frontend/mod.rs:180-192`) routes even public test failures through `observer::observe` (`src/oracle/observer.rs:72-92`), collapsing every failure to `error[E0301]: test execution failed (assertion)` with zero test title, assertion index, or expected-vs-actual diff.

#### Engineering Judgment
Dana v2 is currently an expressive-syntax proof of concept, not a daily-driver ETL language. Even before touching security, the grain false positives, lack of temporal/text ops, banned `?` query params, and rejection of extra JSON/Parquet keys will stop real SaaS and institutional pipelines on day one.

---

### 2.3 Privacy, Host Isolation, Release Model & MCP Firewall (`src/host/`, `src/runtime/`, `src/mcp/`)

#### Verified Facts

| Claim in `docs/PRIVACY.md` / `docs/REFERENCE.md` | Actual State | Evidence (`file:line`) |
| --- | --- | --- |
| Host process isolation; refuse regulated execution if isolation fails (`PRIVACY.md:7`) | **Doc-only** | Zero OS sandboxing (`seccomp`/Landlock/`chroot`/UID/umask) in `src/`. `dana run` does not check permissions/symlinks on `--policy`/`--lock` (`src/runtime/args.rs:313,325`); `--allow-export` is an unauthenticated CLI flag (`src/runtime/args.rs:220-222`). |
| Approval log persistence before effects (`PRIVACY.md:7,43`) | **Doc-only** | Zero approval logging anywhere; `Policy` (`src/host/policy.rs:16-31,292-330`) has no approver/timestamp/log fields. |
| Release budget across runs; bind approval to source versions, policy, params (`PRIVACY.md:43`) | **Doc-only** | Zero persistent state or budget counter. Digest hashes static pre-clearance IR only (`src/frontend/privacy.rs:210-213`), not source data versions/hashes, policy grants, or runtime params. One `allow release "<digest>"` runs infinitely on mutating data. |
| Deny clearance on overlapping linked totals (`PRIVACY.md:50`) | **Doc-only** | `src/ir/release.rs:283-336` and `src/frontend/privacy.rs:326-384` clear each `Groups`/`Cells` node independently with zero cross-table overlap check. |
| Persist output labels as floors on subsequent reads (`PRIVACY.md:7`) | **Partial / Unpersisted** | Checked only if destination is already in `schema.lock` (`src/frontend/policy.rs:141-153`); unlocked file sinks write zero label metadata (`src/runtime/sinks.rs:323-570`). `dana schema-sync` emits public `row []`, `order []`, `tags: []` for newly discovered DB tables (`src/runtime/schema_sync.rs:240,253-254,397,410-411`). |
| Fail closed on reused `pseudonymize` version with changed key (`PRIVACY.md:46`) | **Doc-only** | `src/runtime/preflight.rs:225` checks only `sec.len() >= 32`; zero key-version history exists. |
| Fixed acknowledgement independent of success on isolated protected jobs (`PRIVACY.md:39`) | **Broken in `dana run`** | `src/runtime/mod.rs:101-110` + `src/bin/dana.rs:17-25` return exit `0` + `"ok\n"` on success vs. exit `1` + stderr on failure (1-bit status oracle). |
| One unified observer renderer across all channels (`PRIVACY.md:65,67`) | **Fragmented** | 3 renderers: `src/oracle/observer.rs` (prints raw Core IR scaled integers like `4000000000000000000`), `src/runtime/sinks.rs:572-629` (reimplemented CSV observer), and `src/mcp/firewall.rs` (string scrubbing applied only in `mcp`). Neither `observer.rs:23` nor `sinks.rs` withholds row counts/shapes controlled by `Untrusted` text. |

- **Permanent source-outcome taint breaks public releases:**
  - Every source sets `ok_ty.4 = ok_ty.all()` (`src/ir/source.rs:26-32`, `src/frontend/lower_sources.rs:571,585,614-618`). `job_outcome(p)` (`src/ir/integrity.rs:260-264`) unconditionally folds `s.1.1.4` over every declared source in the file and no release verb ever clears it.
  - Consequence 1: **No program declaring a tagged source can ever write a public file (`private: false, allows: []`) or visible `stdout`**, even after full approved `suppress_small_groups` + `shuffle` + `declassify`. Proven in the repo's own pilot (`tests/pilots_wts/release.rs:71,120-123,357`), which had to mark `"public/monthly.csv"` as `private: true, allows: [pii, ferpa, financial]` with `0600` permissions.
  - Consequence 2: One tagged source in a file taints unrelated public sinks in the same file.
  - Consequence 3: Column-level `[REDACTED:tag]` and hidden-order canonical sorting in `src/runtime/sinks.rs:295-303,526-531,574-581` and `src/runtime/dry_run.rs:613` are **100% unreachable dead code** from real `.dana` files (only exercised by hand-forged IR structs in `tests/preview_leaks.rs:421-483`).
  - Similarly for integrity: any `[untrusted]` Text column on a file/HTTPS source taints `row`/`order` axes (`src/frontend/lower_sources.rs:574-578`), preventing `validate_token` from ever discharging a file/HTTPS source for unsanitized CSV (`src/frontend/integrity.rs:25`; `tests/frontend_security.rs:311-335` had to switch to Postgres to pass).
- **`dana mcp` & `dry-run` security gaps:**
  - **Live side channel in protected `dry_run`:** `src/runtime/dry_run.rs:85-94,327` executes live DB queries and live authenticated HTTPS requests (verified in `tests/pilots_wts/registrar.rs:187-191,216` and `release.rs:301-325`), then discards both results and errors—returning exit `0` `"dry-run: protected transcript withheld\n"` even when Postgres is unreachable or credentials return `401`. An adversarial agent can leak secrets via response timing (`1 / (.secret - guess)` early abort vs. expensive sort) or conditional second-source HTTPS requests.
  - **Startup snapshot & confinement gaps:** `collect_host_file_paths` (`src/mcp/mod.rs:116,313-334`) omits data files under `--root` and snapshots inodes once at MCP startup; `FirewallContext::from_host_bindings` (`src/mcp/firewall.rs:129-144`) snapshots `--secret-file` once while `dry_run` re-reads from disk (`src/runtime/preflight.rs:209`); `MIN_LITERAL_SECRET_LEN = 4` (`src/mcp/firewall.rs:11,56`) and UTF-8-only filtering (`41`) skip short/binary keys; `dry_run` buffers entire target DB tables in RAM for public upsert diffs with no cap or timeout (`src/runtime/dry_run.rs:153,469-484`); `prepare_runtime_env` (`src/runtime/mod.rs:175`) vs. `read_file_source` (`src/runtime/preflight.rs:389`) has a preflight-to-open TOCTOU gap.
  - **Lock metadata oracle:** `dana mcp` `check` reveals locked column names, undeclared tags, and types for any policy-granted source/sink (`src/frontend/lower_sources.rs:386-389,418`, `src/frontend/privacy.rs:170`).

---

### 2.4 Formal Verification (`formal/`) & Lean-to-Rust Differential Gaps

#### Verified Facts
- **LOC breakdown (`97` files / `24,733` lines; `93` `.lean` files / `24,567` LOC — `4.1×–8.2×` over `docs/ROADMAP.md:8`'s `3–6k` target):**
  - Core semantics & typechecker: `10` files, `2,251` LOC (`9.1%`)
  - Wire codec: `2` files, `788` LOC (`3.2%`) — contains `3` `partial` functions (`Wire/Base.lean:41`, `Wire.lean:349,362`) unchecked by `tests/audit_formal.py:8`
  - Schema & type soundness: `18` files, `2,657` LOC (`10.7%`)
  - Grain & lineage: `31` files, `4,895` LOC (`19.8%`)
  - Shared NI + Confidentiality NI + Integrity NI: `29` files, **`13,739` LOC (`55.5%`)**
  - Tests/witnesses/CLI: `7` files, `403` LOC (`1.6%`)
- **Bloat cause:** Only `3` `@[simp]` lemmas (`ExprValTrace.lean:5-13`) and `0` custom tactics/macros across `24.5k` LOC; three monolithic `cases qop` theorems (`ConfDispatch.lean:32` `620` LOC, `IntegrityPlan.lean:22` `615` LOC, `IntegrityControl.lean:5` `404` LOC) manually step through imperative `do`/`forIn` binds, with verbatim duplicated lemmas (`runPlans_step_eq`/`runPlans_step_eq_int`, `zip_map_left`, `checkSource_facts`/`checkSource_trust_facts`).
- **Theorem loopholes vs. `docs/CORE-IR.md:128-137`:**
  1. **`DanaCore.confidentiality` (`Confidentiality.lean:342-462`):**
     - Conjunct 1 (equal `releaseTrace`, `347-362`) requires `a.permutations = b.permutations` and `noShuffleOrderClear L p` (`ConfCoupling.lean:12-14`)—banning shuffle order clearance.
     - Conjunct 2 (shuffle coupling, `363-377`) requires `noNewlyVisibleRelease L p ctx` (`ConfCoupling.lean:16-18`)—banning any release that exposes fields or membership. **Dana's flagship pipeline (`summarize |> suppress_small_groups |> shuffle`) is covered by NEITHER conjunct.**
     - Conjuncts 3–4 (`observer_noninterference`/`jointView`, `33-45,378-385,440-462`): whenever any source has a tag outside `L`, `transcript` (`Visibility.lean:134-138`) returns `.withheld` unconditionally; when all sources are within `L`, `LowInputs.lean:39-52,117-136` force 100% identical inputs (`x = y`) and the bijection is `id, id` (`Confidentiality.lean:63`).
     - Termination/error-channel insensitive on `bags`/`intents`; `complement` (`Relations.lean:134-138`) is single-pass only with zero theorems proving `≥ 2` hidden groups or linked-total safety.
  2. **`DanaCore.integrity` (`Integrity.lean:484-508`):**
     - Conjunct 4 (`controlTrusted p = true`, `495-504`) forces every column of every `.file` and `.https` source to be `.trusted` and 100% identical (`IntegritySource.lean:236-299`: `non_db_all_trusted`, `non_db_records_eq`). Zero untrusted variation is allowed on files or HTTPS.
     - Even on `.db` sources, `trustedInput` (`IntegritySource.lean:13-19`) demands exact sequence `=` (not `Perm`, contradicting `docs/CORE-IR.md:134`), `dbInputsConform` (`IntegritySource.lean:26-40`) assumes away DB shape/decode errors, and `interpretsCells` (`Check.lean:86-89`) covers only unsanitized CSV Text sinks.
     - `pagination_noninterference` (`RequestSafety.lean:126-133`) is near-tautological (`validationLog` duplicates `paginate.go`).
  3. **`DanaCore.schema_soundness` (`Soundness.lean:91-110`):**
     - Proves only absence of `.invalid` (`safeResult`, `ExpressionSoundness.lean:5-7`; `planFailure`, `PlanProgress.lean:16-20`), not actual `.ok` progress on valid inputs; `SourceFailure`/`TestFailure` (`Failures.lean:5-9,85-88`) do not even exclude `.invalid`.
- **Lean-to-Rust differential blind spots:**
  - Lean verifies `0` lines of Rust (`44.8k` LOC).
  - `formal/Main.lean` does **not** expose `observe`, `observeRows`, or `releaseViews`—zero differential testing of `src/oracle/observer.rs` against `Visibility.lean`.
  - `approval.rs` digest computation is not modeled in Lean.
  - `vm::execute_live_program`, `optimize_parquet_read`, and `tests/db_differential.rs` never invoke `danacore`.
  - "Randomized" Lean differential testing is only `320` `i64` arithmetic pairs (`tests/differential_lean.rs:176-270`), `320` 1-column Decimal fixed-template plans (`tests/differential_lean/coverage.rs:340-450`), and `80` fixed 5-step Int/Text plans (`tests/vm_differential.rs:109-347`). `tests/frontend_regressions.rs:568-577` checks only `status.success()`, and `tests/https_client.rs:281-301` silently skips if `danacore` is absent.

---

### 2.5 Execution Engines, Streaming, SQL Pushdown & Zero-Crate Adapters (`src/vm/`, `src/oracle/`, `src/plan/`, `src/formats/`, `src/db/`, `src/net/`, `src/ffi/`)

#### Verified Facts
- **Semantic duplication & drift:** `src/oracle/` is a production dependency (`dana test`, VM, DB, formats all import it), yet semantics are duplicated across 3 scalar evaluators, 3 aggregate engines, 3 window engines (both Rust engines run **`O(P²)`** `running_sum` and `rank`, `src/vm/rel.rs:510-537`), 4 admission loops, 2 suppression engines, 2 pagination engines, 2 VM DAG loops, and 3 CSV formula sanitizers—which **already drifted** (`src/formats/csv_write.rs:13-26` prefixes `'` on trusted `" \tabc"` while `src/oracle/sink.rs:6-15` and `src/vm/plan_exec.rs:78-87` do not).
- **Row-oriented VM under a columnar skin:** `eval_filter_mask` (`src/vm/expr.rs:104-112`) and `DeriveConsumer::push` (`src/vm/stream.rs:246-251`) unpack `ColumnBatch` cells row-by-row into boxed `Payload` enums.
- **Streaming vs. O(N) materialization:**
  - `Join`, `Union`, `Sort`, `Window`, `Wider`, `Shuffle`, `stdout`, `dry-run` diffs, and **any source with `key(...)`** (`ExactKeySet`, `src/formats/mod.rs:103,214-218`) materialize O(N) in RAM with zero spill-to-disk.
  - **Memory retention bug:** `take_or_borrow` (`src/vm/live.rs:625-632`) clones `Vec<ColumnBatch>` and never frees `mat_slots[j]` until process exit.
  - **`Limit` does not stop upstream reads:** `LimitConsumer::push` (`src/vm/stream.rs:285-298`) ignores batches after `remaining == 0` while scanning the entire input file.
  - **SQLite silent RAM sort:** Keyless or keyed `Float`/`Decimal`/`Timestamp` tables materialize into `Vec<Vec<Value>>` (`src/db/sqlite.rs:266-271,318,354-383`).
  - **Parquet RowGroup RAM spike:** `stream_parquet_source` (`src/formats/parquet/reader.rs:243-250`) decodes every read column of an entire RowGroup into boxed `Vec<Vec<Payload>>` at once (explodes RAM on 1M–10M-row external Spark/Snowflake RowGroups).
- **SQL pushdown cliff & coverage holes (`src/plan/`):**
  - **The `ROW_NUMBER()` index killer:** `compile_read` (`src/plan/sql_gen.rs:269-273`) unconditionally wraps every base table in `ROW_NUMBER() OVER (ORDER BY pk ASC NULLS LAST) AS "__dana$ord"`, blocking index pushdown of downstream `WHERE` predicates into base table scans on both Postgres and SQLite.
  - **Major pushdown bailouts:** Zero pushdown for any DB source with schema `where` constraints (`pushdown.rs:367-372`), any suppressed summary (`pushdown.rs:178-182`), any `Decimal` op on SQLite (`pushdown.rs:456-461`), any `Decimal` arithmetic on Postgres (`pushdown.rs:642-674`), or `mean`/`variance`/`stddev`/`median`/`percentile`; `sum(Decimal)`/`sum(Int)`/`rolling_mean` seal the SQL group, kicking trailing `sort`/`limit`/`where` back to VM.
  - **Corrupt-row divergence:** Pushed SQL skips domain validation on filtered-out rows/columns (`src/db/postgres/mod.rs:103-115`), whereas unpushed reads fail on them (`src/db/postgres/mod.rs:452-462`).
- **Hand-rolled adapter defects & missing production features (`14,067` LOC = `31%` of `src/`):**
  - **Parquet (`src/formats/parquet/`):** Rejects `SNAPPY` (Spark/PyArrow/Snowflake/BigQuery default, `tests/codec_interop/external_parquet.rs:81`), `LZ4`, `BROTLI`, `DELTA_*`, `BYTE_STREAM_SPLIT`, naive timestamps (`is_adjusted_to_utc: false`), `INT8`/`INT16`/`UINT*`, `FIXED_LEN_BYTE_ARRAY`, nested types, and extra columns (`reader.rs:106`). **Bugs:** sets `has_type_defined_column_orders = true` when absent (`thrift_meta.rs:477-480`, spec violation); `expr_can_error` returns `false` on `Term::Bucket` (`src/vm/expr.rs:85`, contradicting `src/ir/expr.rs:99` and `i64::MIN` overflow at `src/vm/expr.rs:333-336`, enabling unsound pruning); skips unprojected `Float`/`Text`/`Decimal` domain checks (`reader.rs:193-200`).
  - **PostgreSQL (`src/db/postgres/`):** Rejects `UUID`, `JSON`/`JSONB`, `TIMESTAMP`, `TIME`, `INET`, arrays, enums, views (`relkind IN ('r','p')`, `catalog.rs:66-104`), materialized views, generated columns, Unix sockets, `MD5`/`SCRAM-SHA-256-PLUS`/mTLS, SASLprep, and extra URI params (`application_name`/`statement_timeout`). **Bugs:** `clear_io_timeouts()` (`postgres/mod.rs:35`) enables infinite hangs on stalled peers; `BackendKeyData` discarded (`auth.rs:176`, no query cancel); no `COPY` (unnamed multi-row `INSERT` chunks, `upsert.rs:122-164`); 2 RTTs per query (`postgres/mod.rs:155-221`); `Duration` `ORDER BY` inconsistency (`postgres/mod.rs:406-426` vs. `pushdown.rs:462`).
  - **SQLite (`src/db/sqlite.rs`):** Re-prepares upsert SQL every batch and steps row-by-row (`sqlite.rs:601-627`); rejects `INTEGER PRIMARY KEY` without redundant `NOT NULL` (`sqlite.rs:133-139`); rejects `NUMERIC`/`DECIMAL` affinity (`sqlite.rs:116-140`).
  - **HTTPS (`src/net/https/`):** HTTP/1.1 only (no HTTP/2, no `HTTPS_PROXY`, no `br`/`zstd`), no `429`/`503` retries (`wire.rs:44-53`), `GET` only (no `POST`, custom headers, Basic/OAuth2/SigV4, or static `?` params), hardcodes `"per_page"` (`paginate.rs:25`), requires top-level JSON object with flat `items_key` array (`paginate.rs:112-117`, breaking GitHub/Canvas top-level arrays and nested `data.items`), blocking DNS ignores timeouts (`ssrf.rs:128-130`).
  - **FFI & file safety (`src/ffi/`, `src/formats/fs_safe.rs`, `src/runtime/sinks.rs`):** `tls.rs:116-135` calls `drain_openssl_errors()` before `io::Error::last_os_error()` (`errno` clobber); `tls.rs:228-260` creates a new `SSL_CTX` and reloads OS CAs per connection; `tls.rs:431-443` runs blocking `SSL_shutdown` in `Drop` (hangs indefinitely on timeout-cleared Postgres sockets); `sqlite.rs:292-316` ignores non-empty `tail`; `fs_safe.rs:12-35` hardcodes arch `O_NOFOLLOW`; `PendingCommits::commit_all` (`sinks.rs:81-127`) is non-atomic across multiple sinks.

---

### 2.6 Pilots & Guide-Only AI Eval (`tests/pilots_wts/`, `eval/phase5_*.py`)

#### Verified Facts
- **Pilots are small localhost integration mocks:** `tests/pilots_wts/` tests `17` students / `18` enrollments (`enrollment.rs`), `4` rows across `2` hardcoded localhost TLS JSON pages (`registrar.rs`), `12` rows (`release.rs`), and a 2-row Parquet unit test (`vm_live.rs`). Real Populi/external SaaS APIs were never run (and would fail due to extra JSON keys and `?` query params).
- **12/12 AI Eval (`docs/EVAL-PHASE5.md`) has clean execution isolation, but weak tasks & grading:**
  - `T08` (`eval/phase5_tasks_b.py:58-117`) is copied nearly verbatim from `docs/REFERENCE.md:120-132`, which is injected directly into the prompt (`eval/phase5_guide_eval.py:184-186`).
  - Prompts dictate near-verbatim Dana syntax (`phase5_tasks_a.py:74-75,269-277`; `phase5_tasks_b.py:182-183`).
  - Grading (`phase5_guide_eval.py:60-165`) runs **zero hidden test inputs** (only the model's self-written `test` block—`test "t" { assert true }` passes Gate 3), `explain` substring checks do not inspect filter/derive/fn/sort expressions (`src/runtime/explain.rs:333-394`), the 12 generated `.dana` programs are not committed anywhere in the repo, and only 1 model (`gemini-4-neon-high`, `n=1`) was tested.

---

### 2.7 Concrete Cut, Delete & Consolidation Inventory

| Target (`file:line`) | LOC | Action & Rationale |
| --- | ---: | --- |
| `TlsServerAcceptor` (`src/ffi/tls.rs:445-544`) | ~100 | **Move to test harness / `#[cfg(test)]`.** Test-only `unsafe` OpenSSL server FFI shipped in prod binary with 0 callers in `src/`. |
| Dead VM/DB items (`src/vm/stream.rs:61-97,547-570`; `src/vm/expr.rs:94-102`; `src/vm/agg.rs:25,219-223`; `src/db/postgres/mod.rs:314-344`; `src/db/postgres/codec.rs:27,306-308`; `src/db/sqlite_ext.rs:191-207`) | ~220 | **Delete outright.** Confirmed 0 production callers. |
| Dead observer branches (`src/runtime/sinks.rs:295-303,526-531,574-581`) | ~90 | **Delete / unify** into one shared `observer` module once release-cleared output semantics are fixed. |
| `src/frontend/fake.rs` | `511` | **Cut or replace with ~100-LOC fixture emitter.** Generates tautological assertions, never emits `none`, sorts `None` backwards (`232`), fails ~89% on bounded ranges (`388-393`). |
| Duplicated CLI / env / `LiveHost` / preflight plumbing (`src/bin/dana.rs:158-202`, `src/runtime/explain.rs:26-74`, `src/runtime/args.rs`, `src/runtime/dry_run.rs:211-684`, `src/mcp/mod.rs:168-311`) | ~900 | **Consolidate** into one shared CLI arg/host-config parser and one `RuntimeHost`. |
| Duplicate semantic helpers (`src/frontend/privacy.rs:24-104` vs `src/ir/release.rs:4-83`; `src/formats/csv_write.rs:13-26` vs `src/oracle/sink.rs:6-15`; `src/frontend/lexer_words.rs:5-107`; duplicate `Expr` walkers) | ~500 | **Consolidate** into single source-of-truth helpers. |
| `formal/` NI proof boilerplate (`ConfDispatch`, `IntegrityPlan`, `IntegrityControl`, duplicated `checkSource`/`runPlans` proofs) | ~6,000–8,000 | **Refactor & compress** using inductive check specs, inversion lemmas, `@[simp]` sets, and small tactics (target `formal/` total `~6–8k` LOC). |
| Hand-rolled commodity I/O (`src/formats/parquet/`, `src/db/postgres/`, `src/net/https/` wire) | up to ~10k | **Replace/delegate** inside `crates/dana-exec` under the approved workspace split (§4). |

---

## 3. Live 2025–2026 Landscape & Prior Art Grounding (Exa / Firecrawl)

| Area | Verified 2024–2026 Sources | Strategic Takeaway for Dana |
| --- | --- | --- |
| **Agent IFC & MCP Firewalls** | DeepMind **CaMeL** ([SaTML 2026](https://doi.org/10.1109/satml68715.2026.00040)); Microsoft **FIDES** ([NeurIPS 2025/2026](https://arxiv.org/html/2505.23643v2), [Agent Framework May 2026](https://devblogs.microsoft.com/agent-framework/fides/)); **SAMOS** MCP IFC gateway ([PACMI 2025](https://doi.org/10.1145/3766882.3767177)); Piotrovskyi Database MCP PII Disclosure ([Aug 2026](https://doi.org/10.66308/air.e2026067)); [Supabase MCP](https://simonwillison.net/2025/Jul/6/supabase-mcp-lethal-trifecta/), [GitHub MCP](https://invariantlabs.ai/blog/mcp-github-vulnerability), [Postgres MCP SQLi](https://securitylabs.datadoghq.com/articles/mcp-vulnerability-case-study-SQL-injection-in-the-postgresql-mcp-server.md) | Dana's `(Confidentiality, Integrity)` lattice + opaque handles + capability policy is validated by the entire AI security field—and **no one else** pairs it with a typed ETL compiler, grain proofs, and isolated MCP broker. |
| **Formal Policy Monitors & Lean+DRT** | **Picachv** ([USENIX Security 2025](https://www.usenix.org/system/files/usenixsecurity25-chen-haobin.pdf): Coq policy monitor integrated into Polars on TPC-H); **AWS Cedar** ([arXiv:2407.01688](https://arxiv.org/abs/2407.01688): `1,673` LOC Lean model + `5,714` LOC proofs = `7,387` LOC total + `100M` nightly type-directed `cargo-fuzz` DRT) | Proves the winning architecture: **tiny, honest Lean TCB + massive type-directed DRT + battle-tested execution engine**, not 24.7k LOC of proof boilerplate coupled to hand-rolled Parquet/Postgres. |
| **Data DSL Adoption vs. SQL Gravity** | **GoogleSQL Pipe Syntax** ([VLDB 2024](https://vldb.org/pvldb/vol17/p4051-shute.pdf), BigQuery Feb 2025, Spark 4.0); **dbt Fusion / SDF** ([Oct 2025](https://www.getdbt.com/blog/dbt-fusion-experience), [PII classifiers](https://www.getdbt.com/blog/where-we-re-headed-with-the-dbt-fusion-engine)); **SQLMesh** ([stateful VDEs](https://www.tobikodata.com/blog/dbt-sdf)); David Jayatillake (["SQL Forever"](https://davidsj.substack.com/p/sql-forever), Oct 2024) | Standalone data DSLs die when they demand a full engine rewrite and force authors to maintain every connector alone. Adoption requires **compile-to-SQL / DuckDB interop, LSP ergonomics, and real connector compatibility**. |
| **Semantic Grain / Fan-Out** | Motley open comparison suite ([Oct 2026](https://motley.ai/blog-posts/four-open-source-semantic-layers-side-by-side/): Cube, Malloy `#1762`, MetricFlow, SLayer); Credible ([Malloy vs. SQL](https://www.credibledata.com/docs/concepts/malloy-vs-sql)) | Join fan-out remains *"the most expensive bug in analytics"* and even mature semantic layers have live bugs. Fixing Dana's intra-row grain calculus gives Dana a genuine, mechanized moat. |
| **Disclosure Control & Governance** | **2010 U.S. Census Reconstruction** ([Abowd et al.](https://doi.org/10.3386/w31995)); *Science Advances* ([Gadotti et al., 2024](https://www.science.org/doi/10.1126/sciadv.adn7053)); **CA DSH DDG v2.0** ([10-10-10 complementary suppression](https://www.dsh.ca.gov/Publications/Reports_and_Data/docs/DSH-DDGv2.0.pdf)); **Spatial Epi** ([Release Register & differencing](https://www.spatial-epidemiology.org/privacy-preserving-spatial-analytics/disclosure-review-and-release-governance/)); **Tumult Analytics** ([arXiv:2212.04133](https://arxiv.org/abs/2212.04133)) | Single-table `k`-suppression without a persistent **Release Register** and multi-cell sum-of-suppressed checks is defeated by repeated runs and linked tables; differential privacy (DP) is the only mathematically composable defense for repeat queries. |

---

## 4. Locked Strategic Architecture Decision (Owner-Approved)

**Decision:** Adopt a **Zero-Crate TCB + Audited Execution/Adapter Layer** Cargo workspace split (following AWS Cedar + USENIX Picachv):

```mermaid
flowchart TD
  SRC[".dana + dana.policy + schema.lock"] --> CORE["crates/dana-core (0 external crates, #![forbid(unsafe_code)])\nLexer · Parser · Core IR · Type/IFC/Integrity/Grain/Policy · Digest · Oracle · Observer · MCP Firewall"]
  CORE --> LEAN["formal/ (Compact Lean 4 Spec & Proofs, ~6-8k LOC)\n+ Continuous Type-Directed DRT"]
  CORE --> EXEC["crates/dana-exec (Audited, Pinned Execution & I/O Layer)\nParquet (Snappy/v2) · Postgres (UUID/JSONB/COPY) · HTTPS (H2/429/OAuth) · SQL/Analytical Engine"]
  EXEC --> BROKER["OS-Isolated Broker + Append-Only Release Ledger + CLI/MCP"]
```

- **`crates/dana-core` (The Trusted Computing Base):** Strictly **0 external Rust crates**, `#![forbid(unsafe_code)]`, deterministic, small, and human/Lean auditable. Owns syntax, Core IR, type/confidentiality/integrity/grain/policy checking, canonical pre-clearance digest, naive reference oracle, unified observer renderer, and MCP privacy firewall logic.
- **`crates/dana-exec` (Untrusted Execution & Adapter Layer):** Executes only checked Core IR plans under capability-broker confinement using battle-tested, pinned/audited execution & I/O backends (exact choice between embedded DuckDB amalgamation vs. minimal `cargo-vet`-audited Rust crates like `parquet`/`postgres`/`rustls`/`ureq` is an explicit Phase 2 review item in §7).
- **Charter Amendment Gate:** Because `docs/CHARTER.md` Principle 3 and `tests/audit_sources.py:83-96` currently enforce zero crates repo-wide, updating them to scope the zero-crate invariant to `crates/dana-core` (plus a strict pinned/audited allowlist for `crates/dana-exec`) requires explicit human sign-off in Phase 0.

---

## 5. Pillar 1 Trust Fixes vs. Ranked Category-Defining GOAT Bets

### Pillar 1 — Non-Negotiable Foundation & Trust Fixes (Phases 0–1)
1. **Fix grain expression calculus** so intra-row combinations (`sum(.gross - .tax)`, `sum(to_decimal(.qty) * .price)`, `sum(if .active { .amount } else { 0.00 })`, `count_if(.a and .b)`) and disjoint-source `union` recovery work cleanly and remain Lean-proved.
2. **Fix permanent `job_outcome` tainting** so host-approved releases can actually write public files/stdout while bounding pre-release failure channels honestly.
3. **Eliminate `dry_run` side channels, soundness/FFI/codec bugs & doc-vs-code lies:** Stop running live protected queries in `dana mcp` `dry_run`; fix `tls.rs` `errno`/blocking-`drop`, `thrift_meta.rs` `column_orders`, `bucket` pruning, `csv_write.rs` drift, `mat_slots` leak, `O(P²)` windows, `ROW_NUMBER()` index fence; cut dead code & broken `dana fake`; align `docs/PRIVACY.md` and `docs/CORE-IR.md` 100% with implemented reality.
4. **Make the language minimally complete for real ETL:** Temporal arithmetic/extraction, full Text + ReDoS-safe regex, scalar casts/parsing, `%`/`abs`/`floor`/`ceil`, `else if`/`let`/`in`, comments, multi-file `import`, CLI `--param`, schema evolution (`extra_columns`), static HTTPS `?` params/custom headers/`429` retries, source-excerpt diagnostics, and `dana test` expected-vs-actual diffs.

### Ranked Category-Defining GOAT Bets (Phases 2–5)
1. **Bet 1 — Zero-Leak Agent Data Firewall (`dana mcp` + OS-Isolated Broker + Human Approval Cards):** OS-isolated broker (credentials invisible to agent); `dry_run` iterates on schema-calibrated synthetic twins (zero live protected execution); structured Human Approval Cards (column lineage, tag flow, grain proof, plan digest, release delta) recorded to a tamper-evident Release Ledger.
2. **Bet 2 — Mechanized Within-Row + Cross-Row Semantic Grain (Beat Malloy & MetricFlow):** First ETL language proving absence of join fan-out and average-of-averages in Lean 4 while compiling TPC-H Q1, conditional sums, multi-column `count_if`, and disjoint-source `union` rollups cleanly.
3. **Bet 3 — Compile-to-SQL / DuckDB Adoption Wedge + Semantic LSP:** `dana compile --target postgres|duckdb` emitting clean, index-friendly parameterized SQL with `dana-digest` headers for incremental adoption inside existing warehouses, paired with a semantic LSP displaying inline `[pii, untrusted] · Current/FannedOut` badges on every `.col`.
4. **Bet 4 — Real Statistical Disclosure Control + Hash-Chained Release Ledger (+ Optional DP Verb):** Append-only Release Ledger binding plan digest + input snapshot hashes + policy hash + approver + release budget; multi-cell sum-of-suppressed complementary suppression (handling CA DSH `10-10-10`); optional formally checked Differential Privacy verb (`dp_summarize(epsilon: ...)`).
5. **Bet 5 — Cedar-Grade Formal Core (`~6–8k` LOC Lean + Continuous `10M+` Type-Directed DRT):** Cut `formal/` bloat by ~65%, close the `suppress`+`shuffle` and `.file`/`.https` NI loopholes, expose `observe` in `Main.lean`, and run nightly type-directed `cargo-fuzz` DRT across `danacore == oracle == exec == postgres`.
6. **Bet 6 — Enterprise-Ready Execution & Adapter Survival Kit (`crates/dana-exec`):** Full Snappy + Parquet v2 + naive timestamps + extra-column handling; Postgres `UUID`/`JSONB`/`TIMESTAMP`/views/`COPY`/timeouts/query-cancel; HTTPS HTTP/2, `POST`, custom headers, OAuth2, `429` retry-after, top-level arrays, nested envelopes; 20–30× faster vectorized execution with spill-to-disk.

---

## 6. Multi-Phase Macro Roadmap (`0.8.0 → 0.9.x`, Pre-1.0 Discipline)

> **Important Sequencing Rule:** Whenever a phase modifies Core IR (`src/ir/`), the corresponding `formal/DanaCore/` model and proofs update **in the same PR** so `make formal` and differential parity never break. The larger `formal/` compression and NI theorem overhaul runs in Phase 4.

| Phase & Target Version | Core Scope & Deliverables | Hard Objective Verification Gate (Zero Silent Skips) | Adoption Readiness After Phase |
| --- | --- | --- | --- |
| **Phase 0 — Truth, Soundness & Bug Scrub** (`0.8.1`, 1–2 wks) | Fix intra-row grain calculus + `union` recovery + `count_if` additivity (in Rust + Lean); fix `job_outcome` release-to-public output flow; disable live protected queries in `mcp dry_run` (synthetic/plan-only preview); fix `tls.rs` `errno`/blocking-`drop`, `thrift_meta.rs`, `bucket` pruning, `csv_write.rs` drift, `mat_slots` leak, `O(P²)` windows; cut `TlsServerAcceptor` from prod, dead VM/DB code, broken `dana fake`, and CLI/runtime duplication; reconcile `docs/PRIVACY.md` & `docs/CORE-IR.md` honestly; approve Charter workspace split (`dana-core` vs `dana-exec`). | All 5 §1.2 ETL probes compile & pass differential tests; approved release pilot writes a true `private: false, allows: []` public file; `mcp dry_run` emits 0 outbound DB/HTTPS calls on protected jobs; `make grammar`, `make formal`, `cargo clippy -D warnings`, `cargo test` green; 0 doc claims without code backing. | Honest, bug-free research core |
| **Phase 1 — Real-World ETL Expressiveness & DX** (`0.8.2`, 2–3 wks) | Date/Timestamp/Duration arithmetic & extraction; `.upper`/`.len`/`.starts_with`/`.ends_with`/`.replace`/`.slice`/`.split`/ReDoS-safe regex; scalar casts & `parse_*` (with real integrity discharge); `%`/`abs`/`floor`/`ceil`; `else if`, `let`, `in [...]`; comments; multi-file `import`; CLI `--param`; per-source `extra_columns: ignore\|quarantine\|reject`; static HTTPS `?` params; source-excerpt compiler diagnostics + expected-vs-actual `dana test` diffs. | TPC-H Q1 + 3 real-world institutional ETL scripts compile & pass offline tests with readable diffs; Bison `%expect 0` under GCC & Clang; `make formal` & Lean parity green on every new IR op; formatter idempotent across corpus. | **Personal daily ETL alpha (`0.9.0-alpha`)** |
| **Phase 2 — Workspace Split & Execution/Adapter Reality** (`0.8.3`, 3–4 wks) | Split into `crates/dana-core` (`0` crates, `#![forbid(unsafe_code)]`) + `crates/dana-exec` (audited/pinned adapters or DuckDB engine); support Snappy + Parquet v2 + naive timestamps + streaming RowGroups; Postgres `UUID`/`JSONB`/`TIMESTAMP`/views/`COPY`/timeouts/query-cancel; HTTPS HTTP/2 + `POST` + custom headers + OAuth2 + `429` retry + top-level arrays/nested envelopes; eliminate `ROW_NUMBER()` index-blocking SQL fence when order is unobserved; `Limit` cancellation, streaming `Join` probe, and spill-to-disk. | Mandatory (`DANA_REQUIRE_*=1`) interop against external DuckDB/PyArrow Snappy+v2 Parquet & live Postgres (`UUID`/`JSONB`/views/1M-row `COPY`); `EXPLAIN` verifies DB index usage on `where(.pk == ...)`; published multi-million-row benchmark covering `join`, `group_by`, `sort`, `window`, and `key(...)` with bounded RSS. | Ready for real production-sized personal jobs |
| **Phase 3 — Real Governance, OS Broker & Unmocked Pilots** (`0.9.0-rc`, 3–4 wks) | OS-isolated `dana mcp` broker (Landlock/sandbox-exec/separate creds, live inode/secret refresh, synthetic-twin `dry_run`); append-only hash-chained **Release Ledger** (digest + input snapshot hash + policy hash + approver + release budget); `pseudonymize` key-version pinning; multi-cell sum-of-suppressed complementary suppression; persistent output label manifests & fail-closed `schema-sync` defaults; atomic/compensated multi-sink commit reporting; **3 unmocked production-shaped pilots** + redesigned hidden-test multi-model AI eval (Claude/Codex/Gemini) with all generated `.dana` programs committed. | Adversarial broker red-team suite (timing/OOM/TOCTOU/rotation/cross-run differencing/CA DSH `10-10-10`) passes 100%; 3 real external workloads complete end-to-end with verified audit ledger entries; multi-model hidden-test eval score published transparently with full artifacts. | Ready for controlled design partners |
| **Phase 4 — Cedar-Grade Formal Core & DRT** (`0.9.0`, 3–4 wks) | Compress `formal/` from `24.7k → ~6–8k` LOC via inductive specs, inversion lemmas, `@[simp]` sets, and tactics; unify `suppress` + `shuffle` in `DanaCore.confidentiality`; fix `DanaCore.integrity` (allow untrusted `.file`/`.https` variation and bag `Perm` ordering); prove real `.ok` progress in `schema_soundness`; expose `observe`/`releaseViews` in `Main.lean`; harden `audit_formal.py` (ban `partial` in proofs, pin exact theorem signatures); build type-directed `cargo-fuzz` DRT harness across `danacore == oracle == exec == sqlite == postgres`. | `formal/` ≤ `8.5k` LOC with 0 `sorry`/axioms/`partial` escapes; `observe` parity verified against `Main.lean`; `≥ 1M` type-directed DRT runs with 0 divergences across `danacore`, `dana-core`, and `dana-exec`. | **Public `0.9.0` external developer preview** |
| **Phase 5 — Adoption Wedge & Production Soak** (`0.9.x → 1.0.0` candidate) | `dana compile --target postgres\|duckdb` with provenance headers; real semantic LSP (hover IFC/grain badges, goto-def, completions, diagnostics, VS Code + Zed extensions); Human Approval Card workflow; optional DP release verb (`dp_summarize` integrated with Release Ledger); multi-month soak with `≥ 3` external teams on real regulated pipelines. | External teams run production pipelines across `≥ 2` minor releases without soundness regressions, silent schema breaks, or governance bypasses before ever considering `1.0.0`. | Broad adoption / `1.0.0` eligibility |

### Explicit Non-Goals & Deferred Scope
- No general-purpose imperative scripting (`var`/`while`/`for`), ambient I/O, arbitrary raw SQL strings, or external Dana package registry.
- No embedded notebooks (DanaBook), charts, HTML presentation engines, or external app couplings (`--modb`, `keel-qa`, `mosh`) inside the `dana` repository.
- No claiming Lean 4 end-to-end proof of Rust/C execution adapters, OS isolation, cryptography, or statistical anonymity against arbitrary auxiliary data.

---

## 7. Adversarial Review Brief for External Models & Agents

Before we write a Phase 0 `/plan` or touch code, external reviewers (`cross-review` / `plan-audit`) should directly verify §1–§2 against the repository and attack these **8 open architectural questions**:

1. **Intra-row grain soundness (`src/ir/expr.rs:40-46`, `formal/DanaCore/OperandLineage.lean`):** What is the minimal, Lean-provable static rule that accepts safe single-row combinations (`sum(.gross - .tax)`, `sum(to_decimal(.qty) * .price)`, `sum(if .active { .amount } else { 0.00 })`, `count_if(.a and .b)`) and disjoint-source `union` rollups while still proving exact multiset multiplicity `m(d, u, G) ≤ 1` and blocking join fan-out and ratio/summary re-aggregation (`.a / .b`, `mean(mean)`)?
2. **Release-to-public output vs. failure covert channel (`src/ir/integrity.rs:260-264`):** How should Dana allow an approved release derived from a tagged source to write a public file (`private: false, allows: []`) or `stdout` without opening a pre-release failure/abort channel to untrusted agents? (Specifically: separating *output data clearance* from *execution-channel isolation*, where `dana mcp` never executes unapproved protected dataflows and host-run batch jobs require explicit human approval.)
3. **`crates/dana-exec` engine choice (Phase 2):** Compare (a) **embedded DuckDB C/C++ amalgamation** vs. (b) **minimal `cargo-vet`-audited Rust crates** (`parquet`/`arrow-array`, `postgres`, `rustls`, `ureq`) vs. (c) **Apache DataFusion** on: binary size, exact `Decimal(38,18)` + `NULLS LAST` + overflow fidelity to Core IR, supply-chain audit surface, and long-term maintenance cost.
4. **Honest theorem boundaries for `DanaCore.confidentiality` & `DanaCore.integrity`:** Can `Confidentiality.lean` cleanly unify `suppress` + `shuffle` in one induction over trace-coupled schedules? And for `Integrity.lean`, should we replace `controlTrusted` with a narrower, non-vacuous theorem that allows untrusted `.file`/`.https` payload & bag-order (`Perm`) variation modulo validated transitions?
5. **Differential Privacy timing:** Should `dp_summarize` stay deferred to Phase 5 (`0.9.x`), or is a minimal bounded-contribution Laplace mechanism needed in Phase 3 alongside the Release Ledger because `k`-suppression alone cannot stop cross-run differencing?
6. **Schema evolution (`extra_columns: ignore`) & `schema.lock` security:** Does ignoring undeclared upstream JSON/Parquet/CSV columns create any confused-deputy, policy-bypass, or silent-data-drop risk that must be constrained in `schema.lock`?
7. **`dana compile --target postgres|duckdb` trust boundary:** When Dana emits standalone SQL for external orchestrators (dbt/Airflow), how do we ensure runtime admission, `schema.lock` drift checks, and release approvals aren't silently bypassed?
8. **Audit falsification check:** Did this audit mischaracterize any existing mechanism, over- or under-estimate any cut candidate, or miss any deeper vulnerability in `src/`, `formal/`, `grammar/`, or `tests/`?
