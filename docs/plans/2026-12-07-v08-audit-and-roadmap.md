# Dana v2 (`0.8.0`) — Unified Master Audit & Multi-Phase Roadmap

> **Snapshot:** `HEAD` (`920d7ae`, `Cargo.toml` `0.8.0`, `2026-12-07`)
> **Footprint:** `44,819` LOC Rust (`129` files, `0` external crates) · `24,567` LOC Lean 4 (`93` `.lean` files, `97` files / `24,733` lines in `formal/`) · `19,726` LOC tests (`51` files) · `722` LOC Bison grammar (`grammar/`) · `1,157` LOC eval scripts (`eval/`)
> **Synthesis Basis:** Combines and reconciles three independent read-only audits of `920d7ae` — PR #58 (landscape, IFC/MCP, Lean loopholes, workspace split), the companion reproduction-driven critical review (`D01–D12`, Guarantee Ledger, Scorecard, Pivot/Stop rules), and PR #57 (subtractive architecture surgery, `1 + 1 = 2` suppression proof, two-tier observability, partial DB projection, `dana.ledger`, `https(...)` scope).
> **Status:** Locked Macro Roadmap (owner decisions recorded in §3). Each phase receives its own dedicated `/plan` and adversarial review before code or authority-doc edits begin.

**Convention:** Verified facts cite exact `file:line`, observed command output, or published live sources; engineering judgments and proposals are labeled explicitly. Zero tracked code or authority docs (`CHARTER.md`, `REFERENCE.md`, `PRIVACY.md`, `CORE-IR.md`, `ROADMAP.md`) have been altered yet.

---

## 1. Executive Verdict

**Keep Dana's thesis and single-IR foundation. Do not start over. Do not broadly promote `0.8.0` for unattended protected-data production workloads.**

The testable product hypothesis that justifies Dana's existence:

> *An AI agent can author and refine useful regulated data transformations without ever seeing protected records, while a human can audit sources, transforms, destinations, releases, and assumptions in minutes, and an operator can run and recover jobs reliably.*

Live 2025–2026 research validates this intersection: DeepMind **CaMeL** ([SaTML 2026](https://doi.org/10.1109/satml68715.2026.00040)), Microsoft **FIDES** ([NeurIPS 2025/2026](https://arxiv.org/html/2505.23643v2), [Agent Framework May 2026](https://devblogs.microsoft.com/agent-framework/fides/)), **SAMOS** ([PACMI 2025](https://doi.org/10.1145/3766882.3767177)), and **Piotrovskyi** ([Aug 2026](https://doi.org/10.66308/air.e2026067)) all converged on `(Confidentiality × Integrity)` IFC + capability policies + opaque handles after MCP database leaks ([Supabase MCP](https://simonwillison.net/2025/Jul/6/supabase-mcp-lethal-trifecta/), [GitHub MCP](https://invariantlabs.ai/blog/mcp-github-vulnerability), [Postgres MCP SQLi](https://securitylabs.datadoghq.com/articles/mcp-vulnerability-case-study-SQL-injection-in-the-postgresql-mcp-server.md)). **Picachv** ([USENIX Security 2025](https://www.usenix.org/system/files/usenixsecurity25-chen-haobin.pdf)) proved formally verified relational policy monitors work over real engines, **dbt Fusion / SDF** ([Oct 2025](https://www.getdbt.com/blog/dbt-fusion-experience)) validated static PII classifier propagation in Rust, and **Motley's Oct 2026 benchmark** ([Cube, Malloy, MetricFlow, SLayer](https://motley.ai/blog-posts/four-open-source-semantic-layers-side-by-side/)) showed even Malloy still ships join fan-out bugs (`malloy#1762`).

**Why `0.8.0` cannot be trusted or adopted yet:**
1. **Verified silent correctness & availability defects (`D01–D06`):** Silent Postgres precision loss (`atttypmod` ignored), SQL pushdown and Parquet projection bypassing source admission checks, 10k-helper stack overflow (`SIGABRT`) and 148-byte exponential helper expansion killing `dana mcp`, and multi-sink SQLite self-deadlock (`database is locked`).
2. **Real-world usability walls (`D07`, interop, observability):** Same-table `sum(.gross - .tax)` / `sum(to_decimal(.qty) * .price)` / `count_if(.a and .b)` fail `E0205`; permanent `job_outcome` taint blocks writing public release files/stdout; wide Postgres tables with 1 unused `jsonb`/`uuid` column and SQL Views fail; Snappy/Delta Parquet fails; `dana test` hides diffs on synthetic fixtures; protected `dana mcp` `dry_run` executes live I/O then swallows crashes with exit `0`.
3. **Formal, suppression & governance gaps:** `formal/` bloated to `24.5k` LOC (`3.3×` [AWS Cedar's 7.4k-LOC Lean formalization](https://arxiv.org/abs/2407.01688)) while leaving `suppress |> shuffle` uncovered in `Confidentiality.lean` and collapsing `.file` sources in `Integrity.lean`; complementary suppression breaks on `1 + 1 = 2` (`m >= 2` failing groups); 5+ host-broker guarantees in `docs/PRIVACY.md` have zero code behind them; the `12/12` AI eval lacks an independent expected-result oracle.

---

## 2. Consolidated Code-Verified Evidence (`920d7ae`)

### 2.1 Earned Strengths Confirmed by Live Verification
- **Clean local gates:** `make grammar CC=gcc` & `CC=clang` (`0` conflicts, `52` bad + `57` invalid byte sequences rejected), `tests/audit_sources.py`, `cargo fmt --check`, `cargo clippy --locked --all-targets -- -D warnings`, `cargo doc --no-deps`, `make formal` (`279` jobs, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`/custom axioms), `make frontend`, and `cargo test --locked --all-targets` (`118` passed when Postgres 17 + PyArrow 26 installed; `0` failures).
- **Strong core building blocks:** Single typed Core IR; genuine multiset occurrence-lineage `DanaCore.grain_soundness` (`formal/DanaCore/Grain.lean:100-125`, `History.lean:15-25`); `#![forbid(unsafe_code)]` outside 5 audited leaf FFI modules (`docs/FFI-SAFETY.md`); SHA-256-verified static SQLite 3.54.1; `HostFs` `O_NOFOLLOW`/`0700`/`0600`/(dev, ino) checks (`src/formats/fs_safe.rs`); flat RSS on keyless unary file streaming (`5M` CSV: `10.0s–12.8s` at `12.5–18.8 MiB`; `5M` Zstd Parquet: `9.4s–11.4s` at `22.2–22.5 MiB`).

### 2.2 Master Defect & Gap Register (All Verified Against Code)

| ID | Category | Verified Fact (`file:line` / Repro) |
|---|---|---|
| **D01** | Silent Postgres data loss | `verify_table_lock` (`src/db/postgres/catalog.rs:39-96`) checks OIDs but omits `atttypmod`; upserts to `numeric(10,2)`, `timestamptz(0)`, and `real` silently truncate/round with exit `0`. |
| **D02** | Pushdown admission bypass | Pushed `COUNT(*)` on a non-STRICT SQLite table containing `'bad'` in `INTEGER NOT NULL` returns `1`, while unpushed execution rejects with a decode error (`src/runtime/db_session.rs:70-159`, `src/db/sqlite.rs`). |
| **D03** | Parquet projection bypass | Selecting only `.id` skips domain checks on an unprojected `Float` column containing `NaN` (`src/formats/parquet/reader.rs:193-250`); full scan fails. Also: `thrift_meta.rs:477-480` treats absent `column_orders` as `TYPE_DEFINED_ORDER`; `src/vm/expr.rs:85` marks `Term::Bucket` non-fallible despite `i64::MIN` overflow (`vm/expr.rs:333-336`). |
| **D04** | Broker/CLI stack overflow | Recursive `dfs_fn` / `dfs_pipeline` (`src/frontend/resolve_scope.rs:399-455`) aborts `dana check` and kills `dana mcp` with `SIGABRT` on a 390 KB file of 10,000 chained helpers (well under MCP's 4 MiB limit). |
| **D05** | Exponential IR DoS | `ExprKind::Var` (`src/frontend/types.rs:222,245`) clones expanded helper trees without charging `budget.nodes`; a 148-byte `dup` chain produces `131,073` IR nodes (`> MAX_EXPR_NODES = 16_384`). |
| **D06** | SQLite multi-sink & read+write locks | Each SQLite sink opens its own `BEGIN IMMEDIATE` connection before execution (`src/vm/live.rs:121-127`, `src/db/sqlite.rs:538-541`), deadlocking two sinks to the same DB (`database is locked`, 5s) and risking single-thread read+upsert `SQLITE_BUSY`. |
| **D07** | Grain false positives | Same-origin rule (`src/ir/expr.rs:40-46`) + variable-product rule (`expr.rs:81-86`) reject `sum(.gross - .tax)`, `sum(to_decimal(.qty) * .price)` (TPC-H Q1), `sum(if .active { .amount } else { 0.00 })`, and `count_if(.active and .amount > 0.00)`. `Op::Union` kills additivity with no recovery (`src/ir/grain.rs:121`), making `src/frontend/grain.rs:133`'s hint false. `count_if` output is marked `NonAdditive` (`src/ir/aggregate.rs:83`). |
| **D08** | Permanent source-outcome taint | `job_outcome` (`src/ir/integrity.rs:260-264`) permanently folds every declared source's tags and never clears on releases; no program reading a tagged source can write a public file (`private: false, allows: []`) or visible `stdout` (`tests/pilots_wts/release.rs:71`). Column-redaction branches in `src/runtime/sinks.rs:295-303,526-531` are dead code. |
| **D09** | `1 + 1 = 2` suppression reconstruction | Complementary suppression (`src/oracle/suppress.rs:6-83`, `src/vm/agg.rs:595-674`) only fires when `failing_count == 1`. If `N = 100`, `"Arts": 98`, `"Music": 1`, `"History": 1` (`k = 5`), 2 groups fail so masking emits `98, none, none`, uniquely solving `Music = 1, History = 1`. |
| **D10** | Doc-only `PRIVACY.md` host guarantees | Zero code exists for OS process isolation, private pre-effect approval logs, cross-run release budgets / source-version binding, linked-total overlap checks, `pseudonymize` key-version rotation protection, or unlocked output floor persistence (`schema-sync` defaults new DB tables to public `row []`, `src/runtime/schema_sync.rs:240-254`). `dana run` leaks exit `0` vs `1` on protected jobs (`src/runtime/mod.rs:101-110`). |
| **D11** | Miscalibrated observability & MCP side channels | `dana mcp` `dry_run` executes live DB queries on protected jobs then discards both output and errors, returning exit `0` (`src/runtime/dry_run.rs:85-94`) — timing side channel + zero diagnostics. `dana test` withholds diffs on agent-authored synthetic fixtures and prints bare `error[E0301]` on public tests (`src/frontend/mod.rs:180-192`). `dana run --allow-export` hides sysadmin errors from human operators. MCP snapshots inodes/secrets once at startup (`src/mcp/mod.rs:116`, `firewall.rs:129-144`) and over-scrubs 4-char secrets (`firewall.rs:11`). |
| **D12** | Lean NI loopholes, 24.5k bloat & DRT chasm | `Confidentiality.lean:349,363` splits `noShuffleOrderClear` vs. `noNewlyVisibleRelease` (neither covers `suppress \|> shuffle`) and makes `observe` degenerate via `jobOutcome`. `Integrity.lean:495` (`controlTrusted`) forces all `.file` columns to be `.trusted` and identical (`IntegritySource.lean:236-299`) and demands sequence `=` instead of `Perm`. `Soundness.lean` proves only absence of `.invalid`. `Main.lean` omits `observe`; `execute_live_program` & SQL pushdown are never diff-tested against Lean; `audit_formal.py` omits `partial` (3 hits in `Wire*.lean`) and theorem signatures. |
| **D13** | Engine, streaming, pushdown & FFI defects | `check_source` builds discarded `test_envs` on every `check`/`explain`/`run` (`src/frontend/mod.rs:156`); `execute_live_program` executes dead `test`/unused `program.2` nodes (`src/frontend/lower.rs:258-285`, `src/vm/live.rs:235`); 6 static check passes per `dana run`; row-by-row `Payload` boxing; `mat_slots` deep-cloned and retained until exit (`vm/live.rs:625-632`); `O(P²)` windows (`vm/rel.rs:506-558`, `16k` rows = `14.25s`); `Limit` does not cancel upstream (`vm/stream.rs:285-298`); `Join`/`Union`/`key(...)` materialize O(N) RAM; `Float` sum uses 2,098-bit heap `BigInt`s (`vm/agg.rs:72-110`); `csv_write.rs:13-26` sanitizer drifts from `oracle/sink.rs:6-15`; SQL pushdown `ROW_NUMBER()` base CTE blocks DB index scans (`src/plan/sql_gen.rs:269-273`); Postgres clears I/O timeouts (`src/db/postgres/mod.rs:35`) and drops `BackendKeyData`; `tls.rs:116-135` clobbers `errno` and blocks in `Drop` (`tls.rs:431-443`); SQLite re-prepares upsert SQL per batch (`db/sqlite.rs:601-627`). |
| **D14** | Real-world interop & language walls | Rejects Snappy/Delta Parquet, naive timestamps, extra JSON/Parquet/CSV columns, Postgres `UUID`/`JSONB`/`TIMESTAMP`/views, and tables with any 1 unused unsupported column (`src/frontend/lower_sources.rs:381-392`, `postgres/catalog.rs:310-334`). Missing temporal arithmetic/parts, core Text ops (`.upper`/`.replace`/`.slice`/`.split`/`.starts_with`/`.ends_with`/`.len`), `try_parse_*`, `else if`/`let`, CLI `--param`, multi-file imports, and `--help`/`--version` (exit `1`). |
| **D15** | Verification & eval gaps | `Makefile:39-46` semicolon loop masks earlier failures; `tests/db_differential.rs:31` silently skips SQLite when `initdb` is absent; `.github/workflows/ci.yml` builds Lean/Rust 5× per PR without DuckDB; `tests/fuzz_parsers.rs` is a 0.19s non-coverage PRNG; `eval/phase5_*.py` (`12/12`) accepts deliberately wrong programs (`T01 sum→max`, `T10 +→-`) because it runs zero host-owned hidden datasets, copies `T08` from `REFERENCE.md:120-132`, and omits generated outputs from the repo; `tests/pilots_wts/` are 4–17 row localhost mocks. |

---

## 3. Locked Architectural Decisions (Owner-Approved Hybrid)

1. **Cut `https(...)` completely (Option A — Approved):** Remove `https(...)`, `src/net/` (`1,526` LOC), `src/oracle/pagination.rs`, IR `Adapter::Https`/`Pages`/`RequestEvent`/`Fake::Pages`/`Grant::AllowHttps`, and Lean `Pagination.lean`/`RequestSafety.lean`/`RequestObservation.lean` (~`2.8k+` Rust LOC + ~`2.5k+` Lean LOC removed). Dana focuses 100% on **regulated Files/Parquet + SQLite/Postgres + MCP Firewall**. Complex SaaS OAuth2/`POST`/GraphQL/`429` extraction belongs in external extractors (e.g., `trusted-ts` actors) landing staged JSONL/Parquet for host-governed Dana ingestion.
2. **Zero-Crate TCB + `cargo-vet`-Admitted Execution Workspace Split (Approved):**
   - `crates/dana-core` (**strictly `0` external Rust crates, `#![forbid(unsafe_code)]`**): lexer, parser, formatter, Core IR, type/IFC/integrity/grain/policy checker, canonical digest, reference oracle, unified observer, and MCP privacy firewall.
   - `crates/dana-exec` (untrusted execution & I/O layer behind typed Core IR + broker): allow `dev-dependencies` immediately (`cargo-fuzz`/PBT) and govern runtime adapters via explicit **`cargo-vet`-audited admission**—running one bounded Snappy/Parquet or Postgres experiment before replacing working custom code wholesale.
   - Charter amendment (`docs/CHARTER.md` Principle 3 + `tests/audit_sources.py`) is an explicit Phase 0 human sign-off item.
3. **Keep `grammar/dana.y` C/Bison `%expect 0` recognizer:** At 517 LOC, it is a cheap mechanical ambiguity proof as Phase 1 adds `else if`, `let`, `import`, and `--param`. Fix the 1-line `Makefile` dependency and contextual identifier nonterminal instead of deleting it.
4. **Keep `group_by(...) |> summarize(...)` syntax:** Avoid unnecessary breaking churn on idiomatic, AI-familiar syntax.
5. **Preserve exact `Float` aggregation semantics via Shewchuk expansion / superaccumulator:** Replace 2,098-bit heap `BigInt`s (`src/vm/agg.rs:72-110`) with a fixed-size stack superaccumulator—fast, zero-heap, order-independent, and Lean-exact (do *not* degrade to order-dependent IEEE-754/Welford).
6. **Keep strict zero-comment code discipline + adopt named IR struct fields:** Replace positional tuples on `TableTy`, `Context`, `Column`, etc. with descriptive named fields so security-sensitive code is self-documenting without comments; keep safety/rationale proofs in `docs/`.
7. **Defer speculative Phase 5 bets until earned by measured workflow evidence:** Semantic LSP, `dana compile --target postgres|duckdb`, `sum_by`, wholesale VM/engine rewrites, and `(ε, δ)` Differential Privacy stay gated behind Phase 4's real-world scorecard.

---

## 4. Subtractive Surgery Inventory (Target `>= 6,000+` Net LOC Removed in Phase 0)

| Target | Est. Removal | Action |
|---|---:|---|
| Entire `https(...)` subsystem (`src/net/`, `src/oracle/pagination.rs`, IR/frontend/host/runtime HTTPS paths, `tests/https_client*`, `tests/pagination.rs`, Lean `Pagination`/`RequestSafety`/`RequestObservation`) | ~`2,800` Rust + ~`2,500` Lean | **Delete outright** (Owner Decision #1). |
| Duplicate `frontend` static checker (`src/frontend/{types,privacy,integrity,grain,policy,lower*}.rs` clones of `src/ir/`) | ~`1,350` Rust | Return structured `(NodeId, CheckErr)` from `src/ir/`; lower & check once. |
| Unrolled Wire 2.0 codec (`src/ir/wire/types{0,1,2}.rs`) | ~`1,450` Rust | Replace with declarative `macro_rules!` in `src/ir/wire.rs`. |
| Shadow test-only `vm::eval` (`src/vm/mod.rs`, `plan_exec.rs`) + dead VM/DB items (`SharedConsumer`, `JoinLeftStreamConsumer`, `eval_expr_column`, `AggAcc::CountDistinct`, unused `stream_*` fns) | ~`750` Rust | Delete; route `dana test` & `vm_differential` through `execute_live_program`. |
| `dana fake` (`src/frontend/fake.rs`) + prod `TlsServerAcceptor` (`src/ffi/tls.rs:445-544`) | ~`660` Rust | Delete broken `dana fake`; move `TlsServerAcceptor` to test-only harness. |
| Duplicated CLI/env/`LiveHost`/JSON/sanitizer helpers (`args.rs`/`dry_run.rs`/`mcp/mod.rs`/`explain.rs`, 4 JSON escapers, 3 formula sanitizers) | ~`900` Rust | Consolidate into single authoritative helpers. |
| 5× duplicate CI jobs (`.github/workflows/ci.yml`) | ~80% CI runtime | Collapse into 1 cached `formal` job + 1 full `test` job with mandatory Postgres + PyArrow + DuckDB. |

---

## 5. Five-Phase Gate-Based Hybrid Roadmap (`0.8.1 → 0.12.0-beta`)

> **Lockstep Rule:** Whenever a phase modifies Core IR (`src/ir/`), `formal/DanaCore/` and differential tests update in the same PR. No calendar estimates before Phase 0 sizing; advancement is strictly gate-driven.

### Phase 0 (`0.8.1`) — Stop the Bleeding, Subtractive Surgery & Truth Reset
- **Correctness & Broker DoS blockers (`D01–D06`, `D11`, `D13`):**
  - Check PostgreSQL `atttypmod` precision/scale and reject silent narrowing (`numeric(p,s)`, `timestamptz(p)`, `real`).
  - Enforce one unbypassable **source-admission invariant** across SQL pushdown and Parquet projection (disable non-conforming optimizations until compliant); fix `thrift_meta.rs:477` `column_orders` and `Term::Bucket` fallibility (`vm/expr.rs:85`).
  - Replace recursive `dfs_fn`/`dfs_pipeline` with iterative traversal; charge expanded IR node cost before cloning in `ExprKind::Var`; enforce global per-program budgets and isolate compilation in a bounded worker so authored code cannot kill `dana mcp`.
  - Resolve physical SQLite DB identity so multi-sink / read+upsert jobs share compatible transactions or reject cleanly before execution; restore Postgres I/O timeouts + `BackendKeyData` query cancel; fix `tls.rs` `errno` clobber and blocking `Drop`; fix SQLite per-batch upsert re-prepare.
  - Fix `mat_slots` deep-clone/retention leak, `O(P²)` windows (`rank`, `running_sum`, `rolling_mean`), `csv_write.rs` formula-sanitizer drift, `Makefile:39-46` semicolon loop, `--help`/`--version` exit codes, and `CONTRIBUTING.md`.
- **Subtractive cleanup & single-engine truth:**
  - Execute §4 deletions: cut `https(...)`, `dana fake`, shadow `vm::eval`, dead stubs, prod `TlsServerAcceptor`, duplicate `frontend` checker (add `(NodeId, CheckErr)` to `src/ir/`), unrolled wire codec, dead `program.2` execution in `execute_live_program`, `build_test_envs` outside `dana test`, and 5× CI duplication (making Postgres + PyArrow + DuckDB mandatory with zero silent skips).
  - Replace opaque IR tuples (`TableTy`, `Context`, `Column`) with named struct fields.
- **Truth alignment:** Reconcile `docs/PRIVACY.md`, `docs/CORE-IR.md`, `docs/EVAL-PHASE5.md`, and `README.md` with actual code; publish initial **Guarantee Ledger**; obtain human sign-off on `CHARTER.md` workspace split + `https(...)` removal.
- **Exit Gate:** All `D01–D06` repros pass; net `>= 6,000` LOC removed (Rust + Lean); `100%` of differential tests hit `execute_live_program`; `0` silent CI skips; `0` doc claims unsupported by code.

### Phase 1 (`0.9.0-alpha`) — Real Workflow Usability, Two-Tier Observability & Interop
- **Grain & release usability (`D07`, `D08`):**
  - Refine intra-row grain calculus (Rust + Lean in lockstep) so `sum(.gross - .tax)`, `sum(to_decimal(.qty) * .price)`, `sum(if .active { .amount } else { 0.00 })`, `count_if(.a and .b)`, disjoint-source `union` recovery, and `count_if` re-summing compile cleanly while retaining fan-out proofs.
  - Decouple host-approved release clearance from `job_outcome` so approved releases can write true public files (`private: false, allows: []`) and visible `stdout` while keeping unapproved protected runs isolated.
- **Two-tier Human / Agent observability (`D11`):**
  - Full assertion diffs, test titles, and spans in `dana test` on all schemas (fixtures are 100% synthetic).
  - Remove live-data `dry_run` from `dana mcp`; replace with read-only structural discovery (`lock_catalog`, `column_lineage`, JSON `explain`, zero-PII quarantine stub generation); fix MCP 4-char secret over-scrubbing and startup-only inode/secret snapshots.
  - Give humans privileged `dana dry-run` diffs and actionable `--allow-export` operator errors.
- **Workflow-driven ETL essentials & adapter split (`D14`):**
  - Add temporal `+`/`-` & parts (`year`/`month`/`day`/`hour`/`dow`, `Timestamp -> Date`), core Text ops (`.upper`/`.len`/`.starts_with`/`.ends_with`/`.replace`/`.slice`/`.split`), `try_parse_*` (real integrity discharge), `%`/`abs`/`floor`/`ceil`, `else if`/`let`, CLI `--param`, acyclic local `import`, source-excerpt compiler diagnostics.
  - Support **partial `schema.lock` projection + SQL Views (`relkind IN ('r','p','v','m')`) + Postgres `uuid`/`timestamp`/`int2`/`int4`** and per-source `extra_columns: ignore | quarantine | reject` on JSON/CSV/Parquet.
  - Drop `ROW_NUMBER()`/`AS MATERIALIZED` base CTE fence on non-fallible SQL pushdown; add `Limit` early cancellation; replace 2,098-bit `Float` `BigInt`s with stack Shewchuk superaccumulator; stream `Join` left-probe and batch-stream Parquet pages.
  - Split workspace into `crates/dana-core` (`0` external crates, `#![forbid(unsafe_code)]`) + `crates/dana-exec` (`cargo-vet`); run **one bounded experiment** comparing vetted `parquet` crate vs. ~250-LOC pure-Rust Snappy/Delta to close the default Snappy/Delta Parquet wall.
- **Exit Gate:** TPC-H Q1 + 3 real institutional workflows compile and pass independent host-owned correctness fixtures against live Postgres (wide tables + views) and default DuckDB/PyArrow Snappy+Delta Parquet; `EXPLAIN` confirms DB index usage on `where(.pk == ...)`; `0` live DB/file data reads from MCP discovery tools.

### Phase 2 (`0.10.0`) — Reference Host Deployment, `dana.ledger` & Operational Recovery
- **Reference host deployment (`D10`):** Ship one documented, tested deployment separating agent authoring, bounded compiler workers, and privileged execution, verified by OS-isolation denial drills (private files, creds, policy, alternate I/O).
- **Private vendored-SQLite `dana.ledger` (`D09`, `D10`):**
  - Append-only pre-effect audit receipts (digest, source snapshot hashes, policy hash, approver, timestamp).
  - Per-digest release budget enforcement and `(key_name, version) -> fingerprint` `pseudonymize` key registry (fail closed on rotation/reuse).
  - Persistent output label floor registration + fail-closed `schema-sync` defaults on newly discovered tables.
  - Fix complementary suppression (`mode: drop`/`mask`/`suppress_small_cells`) to enforce **hidden residual sum `>= k`** (closing the `1 + 1 = 2` reconstruction hole).
- **Operator & adoption basics:** Per-destination private run journals, idempotent reruns, partial-commit recovery drills, installable release binaries for Linux + macOS Apple Silicon, 10-minute synthetic quickstart, vulnerability disclosure route, and complete **Guarantee Ledger** (mapping every theorem premise → code path → test evidence → external operator obligation).
- **Exit Gate:** An independent engineer installs and completes failure/recovery drills from docs alone; adversarial broker + `1 + 1 = 2` + key-rotation + exhausted-budget drills pass 100%. Ready for supervised design partners.

### Phase 3 (`0.11.0`) — Formal Core Tightening & Cedar-Grade Coverage-Guided DRT
- **Close Lean loopholes (`D12`):**
  - Unify `Confidentiality.lean` across combined `release + shuffle` pipelines and post-release transcripts.
  - Generalize `Integrity.lean`: remove vacuous `controlTrusted` collapse on untrusted `.file` sources and allow `List.Perm` on untrusted ordering.
  - Prove real `.ok` progress in `schema_soundness`; expose `observe`/`releaseViews` in `Main.lean` for differential parity against `src/oracle/observer.rs`.
  - Compress `formal/` (`24.5k → ~7–10k` LOC, aided by removing HTTPS/pagination) via inductive specs, inversion lemmas, `@[simp]` sets, and tactics; harden `audit_formal.py` (ban `partial` in proofs, pin exact theorem signatures).
- **Cedar-grade DRT:** Link Lean in-process via C FFI + structure-aware `cargo-fuzz` (`libFuzzer`, admitted via `dev-dependencies`) differentially testing **`danacore == execute_live_program == SQLite == Postgres == observer`** and all parsers, retaining minimized counterexamples.
- **Exit Gate:** Zero `sorry`/custom axioms; combined `suppress + shuffle` & untrusted-file/order integrity proved; `>= 10M` coverage-guided DRT runs with `0` divergences.

### Phase 4 (`0.12.0-beta`) — Independent Value Proof, Multi-Vendor Eval & Scope Pruning
- **Independent held-out benchmark (`D15`):** 20–30 externally grounded business workflow tasks (including schema changes and error recovery), host-owned input/output fixtures, mutation-tested grader (must reject `T01 sum→max` and `T10 +→-`), multi-turn blind `dana mcp` debugging across Claude, GPT/Codex, and Gemini with all raw outputs archived.
- **Two honest baselines & real soak:** Compare Dana against (1) the org's actual incumbent workflow and (2) a controlled restricted-SQL + matched-broker baseline; run a 14–30 day shadow-parity soak on WTS + `>= 2` external design partners.
- **Scope pruning & conditional Phase 5 (`0.13.x` → `1.0.0` candidate):** Retire unused operators/adapters completely (syntax → IR → Lean → docs). Only greenlight **Phase 5 bets** (`sum_by`, semantic LSP, `dana compile --target postgres|duckdb`, vectorized VM acceleration, or optional `(ε, δ)`-DP) if Phase 4's scorecard justifies them. Never tag `1.0.0` until `>= 3` external teams operate Dana across upgrades and failure drills without maintainer rescue.

---

## 6. Product Scorecard & Pivot / Stop Conditions

| Dimension | Metric | Gate / Use |
|---|---|---|
| **Correctness** | Independently correct outputs on host-owned fixtures; wrong-result severity | Hard veto (`0` silent mismatches) |
| **Observation control** | Prohibited observations across paired/adversarial channel probes | Hard veto within declared threat model |
| **Expressiveness** | Legitimate false rejections (`E0205`), workarounds, external preprocessing | Drives Phase 1/4 deepening vs. pruning |
| **Reviewability** | Human minutes to audit sources, effects, releases, assumptions & planted bugs | Tests Charter's core review claim |
| **Authoring & repair** | Multi-vendor held-out pass rate, blind MCP repair time using allowed info | `>= 85%` beta gate across 3 vendors |
| **Operation & ownership** | Setup, policy work, recovery drills without maintainer rescue; LOC/defect cost | Decides adapter substitution & cuts |
| **Adoption** | Unassisted repeated runs + migration of a second workflow without persuasion | Prerequisite for external beta / `1.0.0` |

**Pivot & Stop Rules:**
- **Pivot to checked-IR broker/library** if users love the isolated execution boundary but Dana syntax fails to beat restricted SQL + matched broker on reviewability or repairability.
- **Adopt a vetted engine/crate** in `crates/dana-exec` only when a bounded experiment proves semantic fidelity (`Decimal`, `NULLS LAST`, overflow, admission) at lower total maintenance cost.
- **Pause promotion or narrow scope** if supported paths still silently alter results, the host boundary cannot be operated by someone other than the author, or partners stop using it after trial.
