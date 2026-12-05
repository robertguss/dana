# Dana v2 — First-Principles Design Blueprint & Reset Plan

> **Status:** Approved Direction (`2026-12-05`) — Ready for Phase 0 Implementation
> **Context:** Follow-up to [2026-12-05-v07-feature-map-and-audit.md](2026-12-05-v07-feature-map-and-audit.md).

---

## 1. Locked First Principles (The 6 Non-Negotiables)

1. **AI-Authored, Human-Auditable, Leak-Proof ETL:** AI agents are the primary authors and operators of Dana. Preventing sensitive records (`[pii]`, `[ferpa]`, `[health]`, `[financial]`, `[secret]`, custom tags) from leaking into the agent's context (stdout, errors, profiles, diffs, MCP) or unauthorized sinks is paramount. Humans audit the trust boundaries (`schema`, `source`, `sink`, `dana.policy`, `explain`, `dry-run`) in seconds.
2. **Pure Declarative DAG — Zero Mo Inheritance, Zero Imperative Loops:** Completely severed from Mo. No `fn main`, `module ... end`, `var`, `while`, `for`, `break`, `continue`, `struct`/`enum`, Ruby `?`/`!` suffixes, or 6-way overloaded `:`. Only declarative dataflow and pure expressions.
3. **Zero Third-Party Supply Chain:** `Cargo.toml` stays strictly at **0 external Rust crates** (`#![forbid(unsafe_code)]` outside minimal audited C FFI shims: vendored SHA-256-verified SQLite 3.54.1, system OpenSSL 3, `zlib`, `zstd`), and Dana has **0 external package registry**.
4. **One Single Core IR:** Eliminate the v0.7 split-brain (`ExecProgram` vs. `core::Program`). One small typed IR feeds the checker, Lean 4 model, naive reference oracle, optimizer, SQL pushdown, and columnar VM. What is verified **is** what executes.
5. **Small, Honest Lean 4 Formal Core (AWS Cedar Pattern):** Keep Lean 4 compact (~3k–6k LOC, not 49k) over the pure declarative core, proving:
   - Schema & type soundness,
   - Confidentiality non-interference (sensitivity lattice),
   - Integrity non-interference (`[untrusted]` separated cleanly from confidentiality — never hacked into `publicObserver`),
   - **Real semantic grain soundness** (connected to `Eval.lean` row multiplicities, not a syntactic tautology).
   - **Honest trust boundary:** File codecs, wire protocols, and OS I/O are explicitly verified by `#![forbid(unsafe_code)]` + differential testing + fuzzing (+ optional Kani), never misrepresented as Lean-proved.
6. **Ruthless Scope Budget (KISS / YAGNI):** Every format/protocol in zero-crate Rust costs thousands of lines of parser code we own forever. Ship only what serves end-to-end regulated ETL; defer everything else until a real workload demands it.

---

## 2. The Dana v2 Language at a Glance

### 2.1 Declarative Building Blocks (Plus Pure Scalar Helpers)

Every `.dana` file is an explicit, auditable DAG with brace-delimited `{ ... }` blocks:

| Construct | Role | Can Touch External I/O? |
| --- | --- | --- |
| `tag name` | Declares a custom confidentiality tag | No |
| `schema Name { ... }` | Column types (`Int`, `Decimal`, `Float`, `Bool`, `Text`, `Bytes`, `Date`, `Timestamp`, `Duration`, `T?`), `from "Raw Header"`, `[tags]`, `where` constraints, `key(...)` | No |
| `source name = ...` | Declares an input (`db`, `file`, or declarative paginated `https`) typed as a `schema`; fallible sources expose `.ok` and `.bad` (quarantine) tables | **Yes (Read-only, policy-checked)** |
| `pipeline name = ...` | 100% pure relational `\|>` transform (or parameterized reusable `pipeline name(a: Table(...)) = ...`) | **No (Strictly pure)** |
| `fn name(...) -> T { ... }` | Pure, terminating, loop-free scalar helper expression (inlined into VM bytecode and SQL pushdown) | **No (Strictly pure)** |
| `sink name = ...` | Declares an output (`file`, `db_upsert`, or `stdout`) with explicit `allows: [...]` checked against `dana.policy` | **Yes (Write, policy & `--allow-export` gated)** |
| `test "name" { ... }` | Offline deterministic test with Markdown `table { ... }` literals and fake sources/sinks | **No (In-memory fakes only)** |

### 2.2 Concrete End-to-End Example (Sensitive API Ingestion + DB Sync + Safe Export)

```text
schema ApiStudent {
  external_id: Int [pii]
  email: Text [pii] where .contains("@")
  program: Text where not .empty
  gpa: Decimal? [ferpa] where . >= 0.00 and . <= 4.00
  active: Bool
  key(.external_id)
}

schema DbStudent {
  student_id: Int [pii]
  email: Text [pii]
  program: Text
  gpa: Decimal? [ferpa]
  active: Bool
  key(.student_id)
}

source incoming = https(
  host: "api.populiweb.com",
  path: "/v2/students",
  auth: bearer(secret("populi_api_token")),
  paginate: page_number(param: "page", per_page: 200, items: "items", has_more: "has_more", max_pages: 500),
  allows: [pii]
) as ApiStudent

source existing = db(Seminary, "students") as DbStudent

pipeline normalized = incoming.ok
  |> rename(student_id: .external_id)
  |> derive(email: .email.trim.lower, program: .program.trim)

pipeline to_upsert = existing
  |> where(.active)
  |> anti_join(normalized, on: .student_id)
  |> derive(active: false)
  |> union(normalized)

pipeline program_summary = to_upsert
  |> where(.active)
  |> group_by(.program)
  |> summarize(students: count_distinct(.student_id), avg_gpa: mean(.gpa))
  |> suppress_small_groups(min: 5, distinct_by: .student_id)
  |> sort(desc(.students), asc(.program))

sink sync_students = db_upsert(
  Seminary,
  "students",
  key: .student_id,
  allows: [pii, ferpa]
) from to_upsert

sink export_summary = file("exports/program_summary.parquet") from program_summary

sink quarantine_log = stdout from incoming.bad
  |> select(.line, .column, .error_kind)
```

### 2.3 Core Relational & Privacy Primitives (v1 Budget)

- **Relational (~18 verbs):** `where`, `select`, `drop`, `rename`, `derive`, `sort`, `limit`, `distinct`, `dedupe_by`, checked joins (`join_one`, `join_many_to_one`, `join_many`, `left_join_one`, `left_join_many_to_one`, `left_join_many`, `semi_join`, `anti_join`), `union`, `group_by` + `summarize` (`count`, `count_distinct`, `count_if`, `sum`, `mean`, `stddev`, `variance`, `min`, `max`, `median`, `percentile`), `window` (`lag`, `lead`, `row_number`, `rank`, `running_sum`, `rolling_mean`), `pivot_wider` (compile-time columns) / `pivot_longer`.
- **Two Separate Static Lattices:**
  - **Confidentiality (`TagSet`):** `[pii]`, `[ferpa]`, `[health]`, `[financial]`, `[secret]` + custom `tag`s. Propagated through `col_tags`, `row_tags`, `order_tags`. Cleared *only* by audited primitives: `redact`, keyed versioned HMAC-SHA256 `pseudonymize`, `bucket`/`coarsen`/`.round_to` + `suppress_small_groups` (`drop`/`mask` complementary) or `suppress_small_cells` + `shuffle` (and optional policy-gated `declassify`).
  - **Integrity (`Trust`):** `Trusted` vs `Untrusted` (`[untrusted]`) tracked independently from confidentiality. Untrusted text is blocked from interpreting sinks (paths, URLs, headers, unsanitized CSV cells, raw SQL) until validated/parsed, and rendered as opaque `[UNTRUSTED_TEXT:sha256:...:len=N]` handles in `dana mcp`.
- **Semantic Grain Types:** Tracks table keys and column additivity (`Current`, `FannedOut`, `NonAdditive`) across joins, aggregations, and key declarations — turning silent fan-out double counting into a compile error with a fix-it.
- **Human-Owned `dana.policy`:** Enforces upper bounds (`min_group_size`, `forbid manual_declassify`, `allow export`, `allow https`, `allow write`). Owned by the human/host outside an AI agent's write permissions.

---

## 3. Clean Single-IR Architecture & File Discipline

```mermaid
flowchart TD
  SRC["Source (.dana) + dana.policy + schema.lock"] --> SYN["src/syntax/ (lexer, parser, fmt)"]
  SYN --> CHK["src/check/ (types, privacy, integrity, grain, policy)"]
  CHK --> IR["src/ir/ (ONE Single Typed Core IR)"]
  IR --> LEAN["formal/ (Tiny Lean 4 Spec & Proofs, ~3k-6k LOC)"]
  IR --> ORACLE["src/oracle/ (Naive Row Reference Evaluator)"]
  IR --> OPT["src/opt/ + src/sql/ (Optimizer & SQL Pushdown)"]
  OPT --> VM["src/vm/ (Pipelined Streaming Columnar VM)"]
  VM --> IO["src/io/ + src/ffi/ (Audited Zero-Crate Leaf Drivers)"]
  IO --> CLI["src/cli/ + src/mcp/ (CLI & Agent Firewall)"]
```

### Module Layout & Hard Size Discipline
Every Rust source file stays small, focused, and easy for both humans and AI agents to reason about (**target ceiling: <= 800 LOC per file**):

| Directory | Responsibility | Origin |
| --- | --- | --- |
| `src/syntax/` | Lexer, recursive-descent parser, AST, canonical formatter | **Fresh** |
| `src/ir/` | Single typed Core IR + canonical S-expression wire codec (for Lean parity) | **Fresh** |
| `src/check/` | Split into `resolve.rs`, `types.rs`, `privacy.rs`, `integrity.rs`, `grain.rs`, `policy.rs` | **Fresh** |
| `src/oracle/` | Compact naive row-by-row reference evaluator directly over `src/ir/` | **Fresh** |
| `src/opt/` & `src/sql/` | Relational optimizer, SQLite/Postgres parameterized pushdown, `explain` | **Fresh** |
| `src/vm/` | True pipelined streaming `Arc<[T]>` columnar batch engine | **Fresh** |
| `src/io/` | Leaf I/O drivers: `sqlite.rs`, `postgres.rs`, `schema_lock.rs`, `csv.rs`, `json.rs`, `parquet.rs`, `https.rs`, `time.rs`, `crypto.rs`, `fake.rs` | **Selective Salvage + Fresh Parquet** |
| `src/ffi/` | Minimal audited C shims: `sqlite.rs`, `tls.rs`, `crypto.rs`, `zlib.rs`, `zstd.rs` (`#![forbid(unsafe_code)]` everywhere else) | **Salvaged & Audited** |
| `src/cli/` & `src/mcp/` | 10 focused CLI commands (`check`, `run`, `dry-run`, `explain`, `test`, `format`, `schema-sync`, `infer-schema`, `fake`, `guide`) + privacy-firewalled `dana mcp` | **Fresh** |
| `formal/` | Lean 4 Core IR spec, Soundness, Confidentiality NI, Integrity NI, Semantic Grain Soundness, `danacore` CLI | **Fresh (~3k–6k LOC)** |

---

## 4. Salvage vs. Rebuild Manifest (From `archive/v0.7`)

### Audit & Lift (Leaf I/O Drivers Only — in Phases 3–5)
1. `third_party/sqlite/` + SHA-256 verification in `build.rs`
2. `src/ffi/sqlite.rs`, `src/ffi/tls.rs`, `src/ffi/crypto.rs` (adding `SAFETY:` documentation and `OPENSSL_cleanse` on key drop), `src/ffi/zlib.rs`, `src/ffi/zstd.rs`
3. `src/db/postgres.rs` (TLS + SCRAM-SHA-256 + binary batch decode + `COPY` upserts), `src/db/sqlite.rs` (upgraded to zero-boxing batch decode), `src/db/schema_lock.rs`
4. `src/formats/csv.rs` (fixing Unix-only `FileExt` guard), `src/formats/json.rs`, `src/formats/time.rs`, `src/formats/crypto.rs`
5. `src/net/https.rs` (upgraded with keep-alive, total wall-clock deadline, and declarative pagination)

### Rebuild Cleanly from Zero
- Syntax, grammar, parser, canonical formatter
- Single Core IR + modular checker (`types`, `privacy`, `integrity`, `grain`, `policy`)
- Tiny, honest Lean 4 formal core (~3k–6k LOC)
- Naive reference oracle, optimizer, parameterized SQL pushdown, streaming columnar VM
- Clean Parquet reader/writer (honest Zstd/Gzip/Uncompressed — no fake Snappy; real bit-packed RLE hybrid; real row-group stats & projection pushdown)
- Lean 10-command CLI + `dana mcp` privacy firewall + clean `dana fake` (no hardcoded seminary strings)

### Explicitly Left Behind on `archive/v0.7` (Deferred Until Real Need)
- `src/kernel/` (DanaBook 6.2k LOC), `schema-sync --modb`, `LocalHttpAllow`, `LocalSocketAllow`, `scripts/keel-qa/`, `dana index`, `dana lsp`, `editors/vscode/`, `dana repl`, `src/ffi/tty.rs`, `dana trace`, `dana replay`, `dana twin`, `src/viz/` charts & HTML reports, `xlsx` + `zip`, `arrow_ipc`, `s3`, `metric` + Ed25519 `attest`/`verify`, `Stats.*`, `dana q`/`peek`/`diff`.

---

## 5. Staged Execution Plan (Slow, Deliberate, Human-Verified)

| Phase | Goal | Hard Verification Gate |
| --- | --- | --- |
| **Phase 0: Archive & Spec Lock** | Create `archive/v0.7` branch + `v0.7-archive` tag; create clean v2 Phase 0 scaffold; write Dana v2 Charter, Language Reference (`docs/REFERENCE.md`), Privacy/Integrity/Grain spec (`docs/PRIVACY.md`), Single Core IR spec (`docs/CORE-IR.md`), tiny 0-conflict executable Bison grammar (`grammar/`), and 3 canonical example pipelines (`examples/`). | `make grammar` passes with `%expect 0` under `gcc` and `clang`; all 3 examples and all fenced `dana` snippets in docs parse cleanly; negative tests prove Mo constructs (`while`/`for`/`var`/`end`/`module`) fail to parse; adversarial review & human sign-off before any Rust/Lean code is written. |
| **Phase 1: Single IR + Tiny Lean 4 Core + Oracle** | Define the single Core IR in `src/ir/` and `formal/`; prove Soundness, Confidentiality NI, Integrity NI, and **semantic Grain Soundness** in Lean 4 (zero `sorry`, zero `.outsideBoundary` on core ops); build naive Rust `src/oracle/`. | `danacore` == Rust oracle byte-for-byte on curated + randomized pipelines; Lean proofs clean & compact. |
| **Phase 2: Frontend, Modular Checker & Offline Tests** | Build lexer, parser, formatter, modular checker (`types`/`privacy`/`integrity`/`grain`/`policy`), `table` literals, `dana check`, `dana format`, `dana test`, `dana fake`, `dana guide`. | All examples parse, check, format, and pass offline `dana test`; adversarial privacy/grain/integrity rejection suite passes. |
| **Phase 3: Leaf I/O Salvage, Streaming VM & Clean Parquet** | Lift & audit FFI + SQLite + CSV/JSON/time; build true pipelined streaming columnar VM + honest Parquet codec (real bit-packing, no fake Snappy). | `Lean == Oracle == VM` differential parity + parser fuzzing + real streaming RSS on multi-million-row CSV/Parquet. |
| **Phase 4: Postgres, SQL Pushdown, `dry-run` & `explain`** | Lift Postgres driver; build `schema.lock`, `schema-sync`, `infer-schema`, parameterized SQL pushdown (incl. real multi-row windows), redacted `dry-run`, `explain`. | `Oracle == VM == SQLite == Postgres` differential suite + redacted `dry-run` leak checks. |
| **Phase 5: Declarative `HttpsAllow`, `dana mcp` & Real Pilots** | Build declarative paginated HTTPS ingestion (`Https.fake`), privacy-firewalled `dana mcp` (redacted tables + `[untrusted]` handles), and run real end-to-end regulated ETL pilots + AI learnability eval. | Real WTS-class pipelines run end-to-end with 0 privacy leaks, 0 supply-chain crates, and high first-shot AI pass rate from `dana guide`. |

---

## 6. Guardrails So This Never Drifts Again

1. **Human & adversarial review gate after every phase:** No moving to Phase N+1 until Phase N passes adversarial review and human approval.
2. **Hard file-size discipline (~800 LOC ceiling per file):** Split cleanly by responsibility before any file turns into a monolith.
3. **Zero external-app coupling inside `dana`:** Future apps (notebooks, dashboards, reporting packages) talk to Dana over CLI or MCP from *outside* the repository.
4. **Zero fake checkboxes:** If a feature, codec, or pushdown isn't genuinely complete, fail loudly at compile time instead of stubbing it silently.
5. **Zero code comments:** No comments in code files (C, Python, Rust, Lean, Bison actions, `.dana` examples); design intent lives in `docs/`.
