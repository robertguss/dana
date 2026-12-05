# Dana — Code-Is-Truth Feature Map & Honest Audit (`v0.7.3`)

> **Snapshot:** `HEAD` (`5ceae2b`, `Cargo.toml` `0.7.3`) · **Built in 12 calendar days** (`2026-11-23` → `2026-12-05`, 121 commits)
> **Total footprint:** `178,238` LOC Rust (`src/`) · `49,174` LOC Lean 4 (`formal/`) · `72,660` LOC Rust tests (`tests/`) · `659` LOC Bison grammar (`grammar/dana.y`) · **0 external Rust crates** (`Cargo.toml`)

Every claim below was verified directly against source code, not docs. Where the docs and code disagree, **the code is reported as truth**.

---

## 1. Why the Codebase Became Hard to Hold in Mind: The 12-Day Scope Timeline

```mermaid
flowchart LR
  E1["Era 1: Nov 23-25 — Tight Charter Core (v0.1-v0.4, 11 CLI cmds)"]
  E2["Era 2: Nov 25-28 — WTS Dogfood + Ecosystem (MoDB, Keel, DanaBook)"]
  E3["Era 3: Nov 30 — GOAT Blitz Commit (Waves 0-3, 11 -> 25 CLI cmds)"]
  E4["Era 4: Dec 1-5 — Remediation + Steps 1-5 (~300k total LOC)"]
  E1 --> E2 --> E3 --> E4
```

| Era | Dates | What Happened | Net Effect on Project Clarity |
| --- | --- | --- | --- |
| **1. Charter Core** (`v0.1`–`v0.4`) | Nov 23–25 | Built a tight, coherent zero-crate data language: Lean Core IR, vectorized VM, SQLite/Postgres pushdown, PII/FERPA privacy, CSV/JSON/Parquet/XLSX, Stats/Charts, safe REPL, `vendor/` pinning. | **High clarity.** Clear mission in [CHARTER.md](../CHARTER.md) (explicitly rejected web notebooks and registries). |
| **2. Dogfood & Ecosystem Pivot** (`v0.5`–`v0.7.3`) | Nov 25–28 | Real WTS/Populi workloads drove great core hardening (`v0.5`–`v0.6`). Then [ecosystem-vision.md](../design/ecosystem-vision.md) & [danabook-plan.md](../design/danabook-plan.md) pulled **MoDB**, **Keel**, **Mosh**, and a 6.2K-LOC **DanaBook** HTTP+SSE kernel into `dana`. | **Scope cracked open.** Core compiler binary started absorbing app backends. |
| **3. The "GOAT" Blitz** (`Waves 0–3`) | Nov 30 | Single commit `c14462b` landed **13 new CLI commands** (`q`, `peek`, `diff`, `twin`, `trace`, `verify`, `lsp`, `mcp`, `lineage`, `index`, `replay`, `schema-sync --modb`) and rewrote `CHARTER.md` to bless web notebooks. | **Severe whiplash.** 5 Wave 3 modules shipped completely unwired; instant mode bypassed the VM (5.8 GB RSS on 95 MB CSV); 0/13 examples verified in Lean. |
| **4. Remediation & Wave 5** (`Wave 4` + `Steps 1–5`) | Dec 1–5 | Purged dead Wave 3 stubs, fixed P0 soundness bugs, vendored SQLite 3.54.1, wired Core IR v1.0, rebuilt S3/spill/Parquet v2/Arrow IPC, added lambdas/row-poly/stdlib, grain types (`E0205`), `[untrusted]` firewall, and versioned `metric`s. | **Much cleaner than Nov 30, but 178K LOC of Rust and 25 subcommands** carry dual-IR debt, half-built facades, and 4 external-app integrations. |

---

## 2. How Dana v0.7 Actually Executes (vs. How the Docs Describe It)

```mermaid
flowchart TD
  SRC["Source (.dana)"] --> PARSE["parser.rs (1.9k LOC) — mirrors grammar/dana.y"]
  PARSE --> CHECK["check/types.rs (22.5k LOC) — emits ExecProgram"]
  CHECK --> LOWER["runtime/lower_core.rs (5.5k LOC) — translates to core::Program"]
  LOWER --> CORECHK["core/check.rs (11.4k LOC) + core/grain.rs — Lean Core 1.0 check"]
  CORECHK -. "DISCARDED before dana run" .-> TRASH["Not executed"]
  CHECK --> OPT["plan/opt.rs (4.1k LOC) — optimizes ExecProgram"]
  OPT --> EXEC["runtime/exec.rs (10.1k LOC) — tree-walk outer interpreter"]
  EXEC --> SPLIT["plan/pushdown.rs (9.6k LOC) — SQLite / Postgres pushdown"]
  EXEC --> VM["vm/ (13.5k LOC) — 2,048-row columnar batches"]
```

**The Single Biggest Architectural Liability:** `dana` compiles surface code to `ExecProgram`, lowers it to `core::Program`, checks `core::Program`, and then **throws `core::Program` away** and executes `ExecProgram` (`src/lower/mod.rs`, `src/cli/mod.rs:1603-1615`). Maintaining two full IRs, two typecheckers, two optimizers, two pushdown paths, and two evaluators costs ~77,000 LOC and has already caused **12+ verified semantic drift bugs**.

---

## 3. Complete Feature Map (Honest Depth & Maturity Audit)

**Legend:**
- **Deep / Solid** — Well-engineered, tested, core to a data language.
- **Works w/ Caveats** — Real feature, but carries notable bugs, limits, or performance cliffs.
- **Shallow / Facade** — Checkbox surface; incomplete, stubbed, or misleading under scrutiny.
- **External-App Coupling** — Built primarily for WTS, Mo/MoDB, Keel, DanaBook, or Mosh.
- **Orphaned** — Dead or disconnected in production code.

### 3.1 Language & Type System

| Feature | Status | Code-Verified Reality | Key Files |
| --- | --- | --- | --- |
| **Syntax & 0-conflict grammar** | **Deep / Solid** | 36 keywords, line-oriented (no semicolons), Bison IELR(1) `%expect 0`, lossless formatter (`dana format`). Minor parser/Bison drift on `schema` clauses and `as` token. | `grammar/dana.y`, `src/syntax/parser.rs`, `src/syntax/fmt.rs` |
| **Boundary `schema` + structural `Table` types** | **Deep / Solid** | Named `schema ... end` with `where` constraints, `from "Raw Header"` aliases, and `key (.a, .b)`. Inferred structural column types, nullability (`T?`), and tags flow through `\|>` pipelines. | `src/check/types.rs`, `src/formats/constraint.rs` |
| **Exact `Decimal` + `T?` + `Date`/`Timestamp`/`Duration`** | **Deep / Solid** | 127-bit fixed-point `10^-18` `Decimal`, unified `T?` missing values (`??`, `.some?`, `.none?`), proleptic Gregorian `Date`, UTC microsecond `Timestamp`, IANA TZif timezones. | `src/formats/time.rs`, `src/vm/decimal.rs` |
| **Markdown `table` literals, `examples`, `promise`, `test`** | **Deep / Solid** | Inline Markdown-pipe `table ... end` literals, executable `examples` blocks, `promise` postconditions, offline `test "..."` blocks with fake capabilities. | `src/syntax/parser.rs:1830-1864` |
| **Modules, `expose`, `use`, `vendor/` lock** | **Deep / Solid** | `use M.{a, B}` / `as Alias`, visibility enforcement, SHA-256 hash-pinned pure-by-default `vendor/vendor.lock`. | `src/check/resolve.rs`, `src/check/vendor.rs` |
| **Typed lambdas (`Fn(...) -> Ret`)** | **Works w/ Caveats** | Bidirectional inference + closure capture tag tracking; rejects capturing mutable `var`. **Quirk:** untyped lambda param with no expected `Fn` type silently defaults to `Int` instead of erroring. | `src/check/types.rs:4813-4941` |
| **Open row polymorphism (`Table(col: Ty, ..R)`)** | **Works w/ Caveats** | Works at function boundaries via call-site monomorphization (`__row_instance_*`); keeps Core IR monomorphic; rejects polymorphic recursion. | `src/check/types.rs:2443-2567` |
| **Imperative control flow (`var`, `for`, `while`, `case`, `try`)** | **Works w/ Caveats** | Full mutable loops, guarded `break`/`continue`/`return`, exhaustive nested `case`. **Cost:** huge complexity driver in `types.rs` (64-iter loop taint fixpoints, CPS `Join`/`Jump`, state-tuple harmonization). | `src/check/types.rs:3133-4347`, `src/runtime/lower_core.rs` |
| **Compile-time grain checking (`E0205`)** | **Works w/ Caveats** | Real static analyzer catching fan-out double counting (`sum`/`mean` after `join_many`) and averaging averages. **Caveat:** Lean's `formal/DanaCore/Grain.lean:493-509` theorem is a 15-line syntactic tautology disconnected from `Eval.lean` — NOT a semantic soundness proof. | `src/core/grain.rs`, `formal/DanaCore/Grain.lean` |
| **Schema `has_many` / `belongs_to` relations** | **Shallow / Facade** | Parsed, formatted, name-checked, dumped to `lineage` JSON — then **discarded**. Never lowered to Core IR, never used by joins or grain checks, and undocumented in `dana guide`. | `src/syntax/parser.rs:553-583`, `src/check/types.rs:2176-2213` |
| **Versioned `metric` declarations** | **Works w/ Caveats** | Compiles public scalar metrics, evaluates via `dana metric eval` & MCP, emits Ed25519 receipts. **Warts:** hashes Rust's unstable `Debug` output for `metric_sha256` (`src/lower/mod.rs:66-68`), CSV/TSV file args only, hardcodes `formal_tier` in `sign_metric_result`, brittle KPI string-matching in HTML reports. | `src/metric.rs` |

### 3.2 Privacy, Security, Capabilities & Lean 4 Formal Core

| Feature | Status | Code-Verified Reality | Key Files |
| --- | --- | --- | --- |
| **Sensitivity tag lattice + implicit flows** | **Deep / Solid** | 5 confidentiality tags (`pii`, `ferpa`, `financial`, `health`, `secret`) + custom `tag`s. Tracks `col_tags`, `row_tags`, `order_tags`, `pc`, and transitive `struct`/`enum` field tag closure (`datas_tag_bound`). | `src/core/syntax.rs`, `src/check/types.rs` |
| **Audited declassifiers** | **Deep / Solid** | `redact`, keyed versioned HMAC-SHA256 `pseudonymize` (min 16-byte key, fails closed on missing env), `bucket`, `coarsen`, `.round_to`, `suppress_small_groups` (`:drop`/`:mask` complementary, blending vs non-blending aggs), `suppress_small_cells` + `shuffle`, manual `Declassify.approve`. | `docs/design/privacy.md`, `src/formats/crypto.rs` |
| **Capabilities (15 variants) & `dana.policy`** | **Deep / Solid** | Zero ambient authority: `Args`, `Clock`, `Console`, `ReadFiles`, `WriteFiles`, `ReadDB`, `WriteTable`, `RawReadDB`, `HttpsAllow`, `LocalHttpAllow`, `LocalSocketAllow`, `S3Allow`, `Secret`, `Declassify` (+ internal `FakeSecret`). `dana.policy` enforces org upper bounds (8 `forbid` rules, 7 `allow` families, `trust pubkey`, `require attestation`). *Note:* `S3Allow` uniquely fails closed when no `dana.policy` exists. | `src/check/policy.rs`, `src/core/check.rs` |
| **Auto-redacted runtime diagnostics, `profile()`, `dry-run`, REPL** | **Deep / Solid** | Tagged cells render `[REDACTED:tag]` in errors, `dry-run` diffs, REPL, and `profile()` (which withholds even null/distinct counts on tagged cols). | `src/stats/profile.rs`, `src/db/mod.rs` |
| **`[untrusted]` interpreting-sink & MCP firewall** | **Works w/ Caveats** | Blocks `[untrusted]` from file paths, URLs, headers, XLSX sheet names, unsanitized CSV; wraps untrusted text in SHA-256 handles in MCP. **Architectural wart:** shoehorning an integrity tag into the confidentiality `TagSet` forced Lean to redefine `publicObserver := TagSet.singleton "untrusted"` and scatter `.remove("untrusted")` across 6+ Rust modules; integrity non-interference is NOT proved in Lean. | `formal/DanaCore/NonInterference.lean:1180-1182`, `src/mcp/mod.rs` |
| **Lean 4 Formal Core (`49,174` LOC)** | **Works w/ Caveats** | **Zero `sorry`, zero custom axioms.** Genuine Soundness & TEINI proofs for core relational/privacy calculus. **Honest caveat:** ~30+ ops (Parquet, Arrow, XLSX, JSONL, HTTPS, LocalHttp, S3, `WriteTable.upsert`, `raw_sql`, regex, TZif, Welch t-test, Spearman, Chi-Square, Outliers, `Json.encode`) return `.stopped .outsideBoundary` in `formal/DanaCore/Eval.lean:1512-2399`, satisfying Soundness/TEINI **vacuously** while `dana check` still prints `core-v1.0-lean-verified`. | `formal/DanaCore/Soundness.lean`, `formal/DanaCore/NonInterference.lean`, `formal/DanaCore/Eval.lean` |
| **Ed25519 proof-carrying receipts (`--attest` / `verify`)** | **Works w/ Caveats** | Real OpenSSL 3 Ed25519 signatures embedded in Parquet metadata, HTML drawer, & `.dana-receipt.json` sidecars with pinned pubkey verification. **Caveat:** `load_verified_artifact` `fs::read`s entire artifact into RAM; missing `formal_tier` defaults to `core-v1.0-lean-verified`; questionable pre-1.0 priority. | `src/attest/mod.rs` |

### 3.3 Relational Engine, Optimizer, SQL Pushdown & Databases

| Feature | Status | Code-Verified Reality | Key Files |
| --- | --- | --- | --- |
| **27 Relational Ops + 15 Aggs + 6 Windows** | **Works w/ Caveats** | Rich algebra: `where`, `select`, `drop`, `rename`, `derive`, `sort`, `limit`, `distinct`, `dedupe_by`, `shuffle`, 8 checked-cardinality `join_*` + `asof_join` + `semi`/`anti`, `union`, `group_by`/`summarize` (15 aggs incl. `count_if`, `string_agg`, `arg_min`/`arg_max`), `window` (6 fns), `fill_gaps`, `pivot_wider`/`longer`, `crosstab`, `unnest`. **Caveats:** `fill_gaps`/`pivot_*`/`crosstab` drop back to slow row-wise `TableVal`; `asof_join` is missing from `core::Plan`. | `src/runtime/ir.rs`, `src/vm/ops/` |
| **Vectorized 2,048-row Columnar VM** | **Works w/ Caveats** | Zero-copy `Arc<[T]>` slices, bit-packed null bitmaps, unboxed arithmetic/comparisons/i128 Decimal, pure-UDF bytecode inliner, 8-thread parallel scan/filter/derive/join-probe/radix-agg. **Cliffs:** UDFs with `case`/tuples fall off the inliner into boxed calls; `Math`/`List`/`Map`/`ScalarStdlibOp` box per row; `Map` is O(N) `Vec`; 10M-row W5a/W5b materialize ~1.7 GiB RAM (6–24× slower than DuckDB/Polars). | `src/vm/batch.rs`, `src/vm/expr.rs`, `benchmarks/RESULTS.md` |
| **Vendored SQLite 3.54.1** | **Deep / Solid** | Static C amalgamation, SHA-256 verified in `build.rs`, multi-schema `--attach`, C read-only authorizers, chunked transactional upserts (single key col only). *Nit:* `query_batches` still boxes cells into `Val`. | `src/db/sqlite.rs`, `src/ffi/sqlite.rs`, `build.rs` |
| **Custom PostgreSQL v3.0 Wire Client** | **Deep / Solid** | TLS 1.2+, SCRAM-SHA-256, zero-boxing binary batch decode (incl. base-10000 `NUMERIC`), multi-schema introspection, `REPEATABLE READ` + `COPY FROM STDIN` staged upserts (single key col only; no user-facing transactions; 2 RTTs per query). | `src/db/postgres.rs`, `src/db/schema_lock.rs` |
| **Parameterized SQL Pushdown** | **Deep / Solid** (w/ window caveat) | 100% parameterized SQLite & Postgres SQL with `AS MATERIALIZED` CTE guards, static `int_bounds` overflow proofs, canonical `GROUP BY ... ORDER BY ... LIMIT`, hidden `__dana_gm_*` counts for `suppress_small_groups`, beats warm DuckDB/Polars on W3 (91.8 ms / 18.1 MiB). **Caveat:** `RunningSum` & `RollingMean` SQL pushdown only fire on **1-row singleton partitions** (effectively dead for real windows). | `src/plan/pushdown.rs`, `src/plan/opt.rs` |
| **Morsel Streaming & Encrypted Spill** | **Shallow / Facade** | Crypto in `spill.rs` is solid (AES-256-CTR + HMAC-SHA256, `0600`). **Reality:** `MorselPool` only streams **COUNT-only CSV** (triggered in `dana run` by a fragile hardcoded AST pattern match `try_csv_count_sink`); spill only covers `Sort` and count-only CSV (no `HashJoin` or general `HashAggregate` spill), and `PartitionedCounts::finish` reloads all 16 spilled partitions into RAM at once. | `src/vm/morsel.rs`, `src/vm/spill.rs`, `src/runtime/exec.rs:4833-4995` |
| **Dual-IR Semantic Drift (12+ Verified Bugs)** | **Technical Debt** | Empty `Sum(Decimal/Float)` returns `Val::Int(0)`; inverted `Rename` tuple order `(new,old)` vs `(old,new)`; 3-way `lower`/`upper` Unicode vs ASCII drift; `First`/`Last` null drift; `Mean(Decimal)` rounding drift; `Join` duplicate-key check drift; `JsonEncode` drops struct layouts in VM row exprs; `ffi/tty.rs:32` non-variadic `ioctl` (ABI UB on Apple Silicon); `csv.rs` unconditional Unix `FileExt`. | `src/vm/ops/agg.rs:598-622`, `src/ffi/tty.rs:32`, `src/formats/csv.rs:2082` |

### 3.4 File Formats, Networking, Stats, Viz & Synthetic Data

| Feature | Status | Code-Verified Reality | Key Files |
| --- | --- | --- | --- |
| **CSV/TSV + Gzip/Zstd + Quarantine** | **Deep / Solid** | RFC 4180 streaming batch parser, direct columnar `VmTable` path, quarantine `(valid, bad_rows)`, formula sanitization, `coerce_integral_floats`. | `src/formats/csv.rs`, `src/formats/compress.rs` |
| **JSON / JSONL** | **Deep / Solid** | Strict iterative O(1)-stack parser preserving exact Decimal lexemes; JSONL columnar reader absent (loads row-wise `TableVal`), `Object(Vec)` is O(N) lookup. | `src/formats/json.rs` |
| **Parquet v1/v2 (`5,564` LOC zero-crate)** | **Works w/ Caveats** | Reads `Read + Seek` projected chunks, v1/v2 pages, Zstd/Gzip/Snappy/LZ4_RAW. **Serious defects:** `Snappy` writer writes **uncompressed literals** while labeling `CODEC_SNAPPY`; RLE hybrid encoder **never bit-packs**; "parallel" column decode is sequential; v2 encodings fall back to slow boxed `Vec<Val>`; pruning & stats only work on `Int`; no nested types. | `src/formats/parquet.rs:288` |
| **Arrow IPC (`1,866` LOC zero-crate)** | **Works w/ Caveats** | Custom FlatBuffers + LZ4 frame + xxHash32. Flat schemas only, 32-bit string offsets (<2 GiB), ignores timestamp TZ; **production callers hardcode `File` + `Uncompressed`** (custom LZ4/Zstd/Stream writers are unused in prod). | `src/formats/arrow_ipc.rs` |
| **Excel `.xlsx` + PKZIP (`2,367` LOC)** | **Works w/ Caveats** | Strong XXE/DTD/zip-bomb guards; multi-sheet read/write. **Limits:** 64 MiB eager RAM cap, no ZIP64, missing OOXML `t="d"` ISO date cells, unchecked XML close tags, bloated `inlineStr`-only writer, Excel truncates `Decimal` >15 digits. | `src/formats/xlsx.rs`, `src/formats/zip.rs` |
| **Custom Regex NFA & JSONPath** | **Works w/ Caveats** | ReDoS-proof linear Thompson NFA. **Missing:** lazy quantifiers (`*?`), flags (`(?i)`), `\b`, Unicode classes, and `$1` backreferences in `replace_all`. `json_get_path` claims RFC 9535 but only does `$.a.b[0]`. | `src/formats/regex.rs` |
| **Glob & Hive Partitions** | **Works w/ Caveats** | Supports `*`, `?`, `**`, `key=val` Hive columns. **Perf bugs:** exponential backtracking matcher; walks entire recursive directory tree even for `dir/*.csv`. | `src/formats/glob.rs` |
| **`HttpsAllow` (OpenSSL 3 TLS)** | **Deep / Solid** | Exact host pin, TLS 1.2+, no redirects, strict header checks. *Limits:* no keep-alive, no retries, no HTTP/2, no proxy, stale `User-Agent: dana/0.2`. | `src/net/https.rs`, `src/ffi/tls.rs` |
| **`S3Allow` (SigV4 + Range Parquet)** | **Works w/ Caveats** | Real AWS SigV4 + `ListObjectsV2` + `Range:` reads + `S3.fake`. **Limits:** read-only, env-var creds only, opens a **brand-new TCP + TLS handshake on every `read()`**, duplicate XML parser drops `+` spaces. | `src/net/s3.rs` |
| **`LocalHttpAllow` & `LocalSocketAllow`** | **External-App Coupling** (solid impl) | Clean loopback anti-SSRF HTTP/1.1 & non-symlink UDS client, **built for `mo serve --ready-file` / MoDB / local sidecars**. | `src/net/local_http.rs` |
| **Stats (`Stats.*`) & `profile()`** | **Works w/ Caveats** | `profile()` is great (redacted + sparklines, though spawns 1 OS thread/col unbounded). `Stats` has Pearson/Spearman, univariate OLS only (no SE/p-val), Welch t-test, chi-square, z-score/IQR outliers. KS/PSI drift was split off into `cli/diff.rs` for Keel. | `src/stats/mod.rs`, `src/stats/profile.rs` |
| **Charts (SVG/Terminal) & HTML Reports** | **Shallow / Facade** | 5 chart types + HTML/MD reports. **Shallow spots:** `ReportBlock::Markdown` **does not parse Markdown** (wraps raw text in `<p>`); terminal line chart draws scatter dots; terminal bar hides negative sign; SVG Bar/Scatter legend toggles & hover tooltips are broken; hardcoded white SVG clashes with dark mode. | `src/viz/svg.rs`, `src/viz/terminal.rs`, `src/viz/report.rs` |
| **PII Scanner & `dana fake`** | **Works w/ Caveats** | 10 content detectors (SSN, Luhn CC, IBAN, JWT, PEM, API keys, ICD-10, NPI). **Pilot bleed:** `fake.rs:411` hardcodes `["theology", "history", "counseling", "library", "admissions"]`; `pii_scan.rs` hardcodes `"student_person_id"`, `"pell_grant"`. | `src/formats/pii_scan.rs`, `src/formats/fake.rs:411` |
| **`dana twin` (`2,969` LOC)** | **Works w/ Caveats** (bloated) | Multi-table Cholesky Gaussian-copula synthesizer. Computes `mean`/`stddev`/`min`/`max`/`weekday_weights`/`avg_len` and **ignores them** during synthesis; silently rounds `Decimal` to 2 decimal places; explicitly disclaims *"not a differential-privacy guarantee"*. | `src/formats/twin.rs` |

### 3.5 CLI, Instant Mode & Tooling Servers (All 25 Subcommands)

| Group | Subcommands | Status | Code-Verified Reality |
| --- | --- | --- | --- |
| **Core Compiler & Runner** | `check`, `run`, `dry-run`, `test`, `format`, `guide`, `explain`, `schema-sync`, `vendor`, `infer-schema`, `fake` | **Deep / Solid** | The original Charter core. *Except* undocumented `schema-sync --modb` (bolted into `lineage/mod.rs`, hardcoding `SqlDialect::Sqlite` for an HTTP `/describe` JSON endpoint!). |
| **Instant Mode & Graduation** | `q`, `peek` (+ bare `dana FILE`), `diff` (+ `--git`), `repl` | **Deep / Solid** | After Wave 4, `q`, `peek`, `diff`, and `--graduate` run on columnar readers with auto-PII redaction. `repl` (3,983 LOC) has raw-mode editing, Tab completion, `:undo`, and cached bindings. |
| **Lineage & MCP** | `lineage`, `mcp` | **Deep / Solid** | `lineage/walk.rs` (1,975 LOC) is a real checked-IR column & sensitivity flow analyzer (Mermaid/HTML/JSON/OpenLineage). `mcp` (1,278 LOC) is a clean 9-tool privacy-firewall stdio server. |
| **Trust / Metrics / Debug** | `verify`, `metric`, `trace`, `twin` | **Works w/ Caveats** | Real code, mixed value pre-1.0. `trace` only works on inline `\|>` pipelines, NOT multi-function `.dana` files. |
| **Mosh Indexer** | `index` | **External-App Coupling** | Thin JSON symbol dump built specifically for Mosh's Recon graph. |
| **DanaBook Notebook Server** | `kernel` (`6,181` LOC!) | **External-App Coupling** | Custom HTTP/1.1 + SSE notebook server embedded in the compiler binary for `/home/exedev/code/danabook`; duplicates large parts of `repl/`; hardcodes `"DanaBook Report"` & `"modb"` comment stubs. |
| **Language Server** | `lsp` (`1,192` LOC) | **Shallow / Facade** | Real inlay hints & `.col` completions, **but** hover is AST-only (no pipeline types or function param types), only 1 quickfix (`E0202`), CodeLens commands have **no editor client** (`editors/vscode/` is a 28-line TextMate grammar only), zero goto-def/refs/format/rename. |
| **Quarantine Replay** | `replay` | **Orphaned** | `write_quarantine_jsonl` has **ZERO callers anywhere in `src/`** (only tests). Dana never produces the `.quarantine.jsonl` sidecars `dana replay` expects. |

---

## 4. External-App Coupling Archaeology

| External Project | What Got Pulled Into Dana | Verdict |
| --- | --- | --- |
| **WTS** *(Seminary Data Lake)* | Multi-schema Postgres, `suppress_small_cells`, `coarsen`, `shuffle`, `0700`/`0600` exports, CSV formula sanitization, `dedupe_by`, CTE pushdown; plus hardcoded `"theology"` / `"pell_grant"` strings in `fake.rs` / `pii_scan.rs`. | **Keep the features, scrub the hardcoded pilot strings.** Real dogfooding made Dana genuinely better. |
| **DanaBook** *(Arvo + React Notebook)* | **6,181 LOC** of `src/kernel/*` (custom HTTP/1.1 + SSE server, reactive DAG, pagination, `"DanaBook"` exporter); reversed Charter's non-goal against web notebooks. | **Cut from core binary.** Classic premature app backend baked into a compiler. |
| **MoDB & Mo** *(Sibling DB/Lang)* | `LocalHttpAllow` (`ready:FILE`), `LocalSocketAllow`, `dana schema-sync --modb` (stuffed inside `lineage/mod.rs`), `kernel` `kind: "modb"`, `MoShop` hardcoded in compiler errors, `examples/modb-catalog-sync.dana`. | **Cut `--modb`, `kernel` `"modb"`, and Mo couplings.** |
| **Keel Stack** *(7 External CLIs)* | `scripts/keel-qa/` (requires 7 CLIs on PATH), KS/PSI drift split out into `cli/diff.rs` (Shared Contract #3), awkward `write_private(..., format: :arrow)`. | **Decouple.** Keep Keel QA out of core Dana. |
| **Mosh** *(AI Coding Agent)* | `dana index --json` symbol dumper. | **Defer / cut.** |

---

## 5. The "Based on Mo" Autopsy

### What Came from Mo That Worked
- Zero-ambient-authority capabilities + offline fake test doubles (`DB.in_memory`, `Files.in_memory`, `Console.fake`)
- Inline `table` literals, offline `test` blocks, embedded `dana guide`, `dana.policy`, zero third-party packages

### What Came from Mo That Actively Hurt Dana
1. **Full imperative scripting inside a formal privacy + relational core:** Carrying Mo's mutable `var`, `for`, `while`, `break`, `continue`, guarded `return`, and flat `case` blocks alongside flow-sensitive `pc` privacy tracking is the #1 reason `src/check/types.rs` ballooned to **22,537 lines** (64-iteration loop taint fixpoints, mutable state-tuple harmonization, CPS `Join`/`Jump` lowering) and forced a **5,524-line** second lowerer (`src/runtime/lower_core.rs`).
2. **Host-expression vs. Row-expression split (`check_expr` vs `check_row_expr`):** Inheriting Mo's general expression + `.method()` grammar meant every scalar op had to be typechecked and dispatched twice and created a confusing boundary between `.method()` and `|>` verbs.
3. **6-way overloaded `:` + Bison `%expect 0` contortions:** Mo's `:` meant type annotation, named arg, map entry, inline `if`, `case` arm, and `:atom` — forcing parser lookahead hacks and lexer workarounds.
4. **Module boilerplate vs. fast data work:** Mo's mandatory `module Cap.Path`, `use ...`, and verbose `fn main(...)` signatures fought data workflows.
5. **"Sibling Ecosystem" gravity:** Positioning Dana as "Mo's data sibling" pulled MoDB, Arvo, DanaBook, `mo serve`, and Mosh straight into Dana's compiler before Dana had its own independent product focus.
