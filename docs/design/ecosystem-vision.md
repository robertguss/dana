# Dana + Mo Ecosystem Vision & Brainstorm

> **Status:** Living Brainstorm & Architecture Capture (Post-`v0.7.2`, pre-1.0)
> **Master Audit & GOAT Roadmap:** [goat-audit-and-vision.md](goat-audit-and-vision.md) (Ground-truth `v0.7.3` audit, 8 category-defining breakthroughs, 4-wave Dana roadmap, & cross-ecosystem elevation plan)
> **Scope:** Uniting **Dana** with **Mo**, **MoDB**, **Arvo**, **MoBrowse**, **Mosh**, and **Keel Data Stack** to power interactive data apps, dashboards, and an end-to-end two-language ecosystem.

---

## 1. Baseline Snapshot (`Dana v0.7.2`)

Dana is already a self-contained, zero-crate compiler and vectorized data runtime (`v0.7.2`), with `v1.0` GA intentionally held for sustained real-world soak:

- **Engine & Verification:** Zero external Rust crates, 0-conflict Bison IELR(1) grammar, **Lean 4** soundness & PII/FERPA non-interference proofs over Core IR (`docs/design/core-ir.md`), 2,048-row vectorized columnar VM with pure-UDF inlining, 13-parser fuzzing, 10k-case differential soak (`Oracle == VM == SQLite`), and two blind 4-model / 2-family AI learnability evals passing **100%** strictly from `dana guide` (`24/24` on `v0.3`, `16/16` on `v0.7.2`, `0` privacy leaks — [learnability-v0.3-results.md](../evals/learnability-v0.3-results.md), [learnability-v0.7-results.md](../evals/learnability-v0.7-results.md)).
- **Performance ([benchmarks/RESULTS.md](../../benchmarks/RESULTS.md)):** **3.4×–5.5× faster than Pandas** across all 4 benchmarks, and **faster than Polars** on 500k×50k Parquet joins (**1.83×**), 250k SQLite pushdown + FERPA privacy (**3.35×**), and 200k Zstd Parquet + Stats + HTML reports (**1.95×**) — while using exact fixed-point `Decimal` arithmetic.
- **Privacy & Governance ([privacy.md](privacy.md)):** Compile-time `[pii]`, `[ferpa]`, `[health]`, `[financial]`, `[secret]`, and custom `tag` propagation; audited declassifiers (`redact`, HMAC-SHA256 `pseudonymize`, `bucket`, `coarsen`, `.round_to`, `suppress_small_groups`, row-level k-anonymity `suppress_small_cells`, `shuffle`); `dana.policy` org ceilings; atomic `0700`/`0600` private exports with CSV formula sanitization; and auto-redacted crashes, `dry-run` diffs, `profile()`, and `dana repl`.
- **Files, DBs & Networking:** CSV/TSV/JSONL (`.gz`/`.zst` + quarantine), Zstd/Snappy/Gzip Apache Parquet, multi-sheet `.xlsx`, SQLite (`--attach`), PostgreSQL (TLS + SCRAM-SHA-256 + multi-schema `schema.lock` + parameterized SQL pushdown), `HttpsAllow`, `LocalHttpAllow` (with `ready:FILE`), `LocalSocketAllow` (UDS), typed `Json.encode` / `struct` HTTP bodies, `List(Text).join`, and `JsonResponse.has?` ([examples/modb-catalog-sync.dana](../../examples/modb-catalog-sync.dana)).

---

## 2. The Two-Language Architecture (`Mo` + `Dana` Ecosystem Map)

Mo already has a deep vertical stack; adding Dana turns the pair into a complete **operational systems + analytical data & privacy** platform without Python or JVM sprawl:

| Role | Mo Ecosystem | Dana Ecosystem | How They Complement Each Other |
| --- | --- | --- | --- |
| **Core Runtime** | **Mo** (`mo`): long-running systems, services, actors, web/agents | **Dana** (`dana`): columnar analytics, SQL pushdown, stats, privacy proofs | Mo orchestrates state, UI, requests, and agents; Dana crunches 100k–10M+ row tables and enforces privacy mathematically. |
| **Database Layer** | **MoDB** (`modb`): single-file ACID CoW B+Tree, hash-chained audit ledger, BM25+/vector search, speculative `World`s, grants, feeds | **SQLite / PostgreSQL / Parquet / Excel** via Dana pipelines | True HTAP bridge: Dana aggregates heavy warehouse tables and syncs curated metrics into MoDB, or analyzes MoDB views & audit logs. |
| **Web & Data Apps** | **Arvo** (`arvo`): Inertia v2 + React 19 + Tailwind v4, passkeys/MFA/RBAC | **Dana pipelines + `Stats` + chart/table/profile JSON** | Arvo renders fast interactive dashboards with auth/RBAC; Dana executes queries under the user's RBAC privacy ceiling (`dana.policy` + `--allow-export`). |
| **Browser & Visual QA** | **MoBrowse** (`Mobrowse.Arvo`): pure-Mo headless/visual browser & screenshot diffs inside `mo test` | **Dana SVG / HTML5 Reports & Arvo UI** | `Mobrowse.Arvo` pixel-diffs Arvo+Dana dashboards and charts in milliseconds during `mo test`. |
| **AI Coding Agent** | **Mosh** (`mosh`): Recon code graphs, `Modb.Taint`, Adaptive Language Uniforms | **`dana index --json` / `dana lsp`** | Mosh gets compiler-exact Dana symbol graphs, live sensitivity tag inspection, and zero-waste check/test/format loops. |
| **Data Ops CLIs** | — | **Keel Data Stack** (`keel-stack`) + **WTS Data Lake** | Dana handles typed ETL + SQL pushdown + FERPA declassification; Keel handles LightGBM/TreeSHAP scoring, ODCS data contracts, drift, and PII scans (`make keel-qa`). |

### Core Synergy Pillars

1. **Arvo + Dana = Privacy-Verified Data Apps & Dashboards**
   - Build Evidence.dev / Streamlit / Metabase-grade single-binary apps with full **passkeys, TOTP MFA, multi-tenant orgs, and RBAC** from `Arvo.Auth` + `Arvo.Policy`, backed by **Dana's compiler-verified PII/FERPA guarantees**.
   - Map Arvo user clearances/roles directly onto Dana `--policy` and `--allow-export`: a route without `[ferpa]` clearance cannot even compile or run an un-declassified Dana export to that view.
   - Support live dashboard updates via Arvo SSE streams when underlying MoDB/SQLite/Postgres data updates, and test the entire UI visually inside `mo test` using `Mobrowse.Arvo`.

2. **MoDB + Dana = Operational Memory Meets Columnar Analytics (HTAP)**
   - **Shared Sensitivity & Schema Bridge (`dana schema-sync --modb`):** Introspect MoDB's `/describe` (`OnboardingManifest`) endpoint and emit Dana `schema` definitions + `schema.lock` that preserve MoDB's sensitivity tags (`[pii]`, `[ferpa]`, etc.) directly inside Dana's type checker.
   - **First-Class Paged Views & Incremental Feeds:** Consume MoDB keyset pagination (`POST /views/query/paged`) and `feeds.mo` change feeds (`after_txid`) natively into typed `Table(S)` streams without hand-rolled cursor boilerplate.
   - **Speculative `World` Writebacks:** Dana computes heavy batch scores, anomaly tables, or retention projections over Postgres/Parquet and writes candidate updates into a **MoDB `World`** — letting an Arvo reviewer inspect diffs and approve/land them into the unbroken `_modb_audit` hash chain.
   - **Ledger & Telemetry Analytics:** Run Dana directly over `_modb_audit` and `.mosh/state.modb` to measure agent cost, prompt-cache hit rates, failure patterns, and latency distributions.

3. **Mosh + Dana = First-Class AI Developer Experience**
   - Add `dana index --json` (and `dana lsp`) so Mosh builds zero-LLM PEEK orientation maps, call graphs, and test-stem links for `.dana` projects, and surfaces `[pii]`/`[ferpa]` tag flow and SQL pushdown boundaries right inside editors and agent context.

---

## 3. Core Dana Language & Runtime Roadmap Candidates (Selected Tracks: 1, 3, 4)

### Track 1 — `v0.7.3` DX & Testability Polish
Directly closes the 4 paper cuts surfaced by all four frontier/compact AI models in [learnability-v0.7-results.md](../evals/learnability-v0.7-results.md), plus machine-readable CLI execution:
1. **Rich Assertion Failure Diagnostics:** Report source `file:line`, assertion expression, and evaluated LHS vs. RHS values on `PromiseViolation: assertion failed` in `dana test` / `examples` / `promise`.
2. **`Console.fake().printed_tables` + `DynamicTable` (`crosstab`):** Either capture formatted `DynamicTable` snapshots cleanly or provide a dedicated accessor and align `dana guide` §10.
3. **In-Memory Write Test Fakes (`Files.in_memory` writer & `WriteTable.fake` / `DB.in_memory` writer):** Allow `main(...)` functions taking `WriteFiles(...)` and `WriteTable(...)` to be tested end-to-end inside offline `dana test` blocks without disk side effects.
4. **Structured Machine Output (`dana run --json` / `to_json` helpers):** Emit typed JSON bundles (returned values, printed tables/profiles, charts, diagnostics, dry-run diffs) for Arvo, Mosh, and scripts.
5. **Guide & Release Polish:** Document `dana format` wrapping/collapsing heuristics and `Decimal` interpolation formatting (`320.00` -> `320`) in `dana guide`, and restore automated `HOMEBREW_TAP_TOKEN` bumps for `robertguss/homebrew-tap`.

### Track 3 — `v0.8` Native Mo / MoDB / Arvo Interop
1. **`dana schema-sync --modb <URL|ready:FILE>`:** Generate `schema` + `schema.lock` (preserving MoDB sensitivity classifications) from MoDB `/describe`.
2. **MoDB Client Ergonomics (`vendor/` module or stdlib helpers):** Clean keyset-paged query & incremental `feeds.mo` watermark checkpointing, plus MoDB `World` writeback helpers.
3. **Structured Visualization/Table Serialization:** Export Dana `Table`, `Profile`, and `chart_*` specs as clean JSON for React/Canvas rendering inside Arvo apps (alongside server-rendered standalone SVG/HTML).
4. **Arvo Execution Bridge (`dana run --json` & optional warm `dana serve --socket`):** Support clean isolated subprocess calls for batch reports/ETL and/or persistent UDS worker execution with explicit per-request `--policy` and `--allow-export` enforcement for sub-ms interactive dashboard filtering.

### Track 4 — `v0.8`–`v0.9` Ecosystem & Scale Capabilities
1. **`dana lsp` + `dana index --json` + Mosh Uniform:** Zero-crate Language Server + compiler-exact code indexer giving hover types, schema/privacy tag provenance, SQL pushdown indicators, and Mosh adaptive language tooling.
2. **Cloud Object Storage (`S3Allow(...)`) & Out-of-Core Streaming:** Capability-gated S3/R2 Parquet/CSV reads/writes and external spill/streaming for multi-GB datasets larger than RAM.
3. **Tight `keel-stack` Integration:** Streamlined workflows pairing Dana ETL/privacy with `maskkeel`, `datakeel` (ODCS contracts), `driftkeel`, and Keel's zero-Python LightGBM + TreeSHAP scoring.

---

## 4. Candidate Dana Ecosystem Projects (Mirroring Mo's Ecosystem)

| Project | Role | Stack | Highlights |
| --- | --- | --- | --- |
| **`arvo-dana`** | Data-app web bridge & UI kit | Arvo + MoDB + Dana + React 19 | Typed Arvo↔Dana execution helper (subprocess and/or warm UDS worker), RBAC→`dana.policy` enforcement, React chart/table/profile components consuming Dana JSON/SVG, and `Mobrowse.Arvo` visual test helpers. |
| **`DanaBook`** | Single-binary reactive data notebook & explorer | Arvo + `dana repl`/worker + MoDB | Reactive cells (Marimo/Observable-inspired), live SQL pushdown `explain` viewer, privacy-redacted `profile()` sparklines, persisted cell history/snapshots in MoDB, and 1-click export to clean `.dana` + `test` suites. |
| **`DanaFlow`** | Incremental pipeline runner & lineage console | Dana + MoDB + `keel-stack` + Arvo | Stores incremental watermarks (`after_txid`, SQLite/Postgres cursors), run receipts, `dry-run` write diffs, `datakeel` contract verdicts, and `driftkeel` alerts in MoDB, with an Arvo ops dashboard. |
| **`dana lsp` + Mosh Dana Uniform** | Editor & AI agent intelligence | Zero-crate Rust (`dana`) + Mosh | Hover types + live `[pii]`/`[ferpa]` provenance, inline SQL pushdown badges, quick fixes, and compiler-exact Recon indexing inside Mosh. |
| **Hash-Pinned `vendor/` Connector Packs** | Audit-friendly domain connectors | Pure `.dana` + `dana.policy` + `vendor.lock` | Ready-to-pin modules (`dana vendor verify`) for **MoDB**, **Populi**, **Canvas DAP**, **Stripe**, **GitHub**, **QuickBooks**, and **PostHog**. |
| **Flagship Proof-Point Apps** | Real production dogfooding | Choose 1 flagship domain | e.g., **WTS Institutional Analytics Dashboard** (retention, course demand, yield built on Arvo + MoDB + Dana + Keel, complementing `wts-data-lake-v2`), or **Mosh/MoDB Ops Telemetry Dashboard**, or **`DanaBook`** itself. |

---

## 5. Brainstorming Decision Log

| Question | Topic | Decision | Status |
| --- | --- | --- | --- |
| **Q1** | First Arvo + MoDB + Dana data app / dashboard use case | Build **DanaBook** (AI-native reactive notebook + MCP) first, then reuse `dana kernel` + `arvo-dana` for the **WTS Institutional Analytics App** | **Approved** |
| **Q2** | Top 1–2 Dana ecosystem projects to build alongside Mo's stack | **`arvo-dana`** (reusable Mo bridge package) + **DanaBook** (`/home/exedev/code/danabook`) with Streamable HTTP `POST /mcp`, live SSE UI sync, MoDB Speculative `World` AI branches, & thin `danabook mcp` stdio bridge | **Approved** |
| **Q3** | Arvo ↔ Dana execution model (subprocess vs. warm UDS worker vs. hybrid) | Warm **`dana kernel`** (loopback HTTP/JSON with in-memory `Arc<VmTable>` cell cache + reactive DAG) inside `/home/exedev/code/dana` + optional standalone `dana run --json` | **Approved** |
| **Q4** | Execution order (`v0.7.3` polish first vs. bridge/app prototype first) | Bundle `v0.7.3` DX & testability fixes (assert line/diffs, `Console.fake` `crosstab`, `Files.fake_writer`/`DB.fake_write_table`, guide docs) right into Phase 1 alongside `dana kernel` (see [danabook-plan.md](danabook-plan.md)) | **Approved** |
| **Q5** | Full `v0.7.3` GOAT gap audit, breakthroughs & cross-ecosystem "rising tide" plan | Capture full audit + 8 breakthroughs + 4-wave roadmap in [goat-audit-and-vision.md](goat-audit-and-vision.md), plan all Dana waves via `/plan`, then expand shared contracts & upgrades across Keel Stack, DanaBook, and Mo/MoDB/Arvo/Mosh/MoBrowse | **Captured (Ready for `/plan`)** |
