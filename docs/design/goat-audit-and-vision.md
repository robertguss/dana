# Dana GOAT Master Audit, Breakthrough Vision & Cross-Ecosystem Roadmap

> **Status:** Living Master Audit & Vision Capture (Post-`v0.7.3`, Pre-`v1.0` GA)
> **Parent Context:** [Design Charter v1](../CHARTER.md), [Dana + Mo Ecosystem Vision](ecosystem-vision.md), [Roadmap](../ROADMAP.md)
> **Follow-Up:** [GOAT Gap Audit](goat-gap-audit.md) (post-Waves 0–3 dogfood findings, issues #2–#12, and the agreed Wave 4 / Wave 5 sequence)
> **Scope:** (1) Ruthless ground-truth codebase audit at `v0.7.3`; (2) 8 category-defining "so obvious it feels like magic" breakthroughs; (3) 4-wave Dana roadmap for `/plan`; (4) "Rising tide raises all ships" elevation plan across **DanaBook**, **Keel Data Stack**, and **Mo / MoDB / Arvo / Mosh / MoBrowse**.

---

## Baseline Strengths (Why Dana Can Win a Category)

Dana `v0.7.3` already combines a set of properties that **no other single data tool holds together**:

- **Zero-Crate Rust Stack:** `Cargo.toml` has zero external Rust dependencies (`std` only) plus 4 minimal audited C shims under `src/ffi/` (SQLite amalgamation, OpenSSL TLS, `zlib`, `zstd`), with `#![forbid(unsafe_code)]` outside `src/ffi/`.
- **Competitive Vectorized Columnar VM:** 2,048-row columnar batches with pure-UDF bytecode inlining and streaming-columnar CSV/Parquet I/O — **3.4×–5.5× faster than Pandas** across all 4 benchmarks in [`benchmarks/RESULTS.md`](../../benchmarks/RESULTS.md), and **1.83×–3.35× faster than Polars** on W2 Parquet joins, W3 SQLite pushdown, and W4 Zstd Parquet + Stats + HTML5 reports while preserving exact fixed-point `Decimal` math.
- **Compiler-Enforced Privacy Lattice & Lean 4 Formal Core:** Sensitivity tags (`[pii]`, `[ferpa]`, `[health]`, `[financial]`, `[secret]`, custom tags), implicit `row_tags`/`order_tags` propagation, audited declassifiers, capability-gated sinks, optional `dana.policy`, and Lean 4 soundness & non-interference proofs (`formal/DanaCore/`).
- **100% AI Learnability Strictly from `dana guide`:** Both blind 4-model / 2-family AI learnability gates (`v0.3`: `24/24`, `v0.7`: `16/16`, `0` privacy leaks) passed strictly from the embedded reference.

---

## Part 1 — Ground-Truth Codebase Audit (`v0.7.3` Baseline)

> All citations below were directly verified against source lines in this repository at commit `ce3d06a` (`Cargo.toml` version `0.7.3`).

### 1.1 P0 Security & Privacy Landmines

1. **CRITICAL — Silent Fail-Open Predictable Key on Missing `Secret`:**
   - **Where:** `src/runtime/exec.rs:718-729` (`resolve_secret_material`) and the oracle mirror `src/runtime/exec.rs:6431-6442` (`ExecPlan::Pseudonymize`).
   - **Bug:** When `Secret("name")` is not present in `real_secrets` or uppercase process environment variable `NAME`, Dana **silently falls back to the predictable literal `format!("env:{name}")`** instead of failing! A missing or typoed env var in cron silently emits reversible HMAC-SHA256 tokens in `pseudonymize` and sends `Authorization: Bearer env:api_token` on HTTP calls.
   - **Related gaps:** `src/cli/mod.rs` never pre-validates required `Secret` env vars before running; `Secret` lacks `--secret-file` / FD / KMS hooks, minimum length/entropy checks (accepts `""` or 1-byte keys), and memory zeroization; `hmac_sha256_pseudonym` (`src/formats/crypto.rs:276-300`) hardcodes domain `"dana.pseudonym.v1\0"` and outputs `"ps_<32-hex>"` with **no key-version prefix** (`ps_v2_...`), no rotation/re-key workflow, and no per-dataset HKDF derivation; `pseudonymize` only clears `"pii"` (`src/check/types.rs:5350`, `src/runtime/exec.rs:6447`, `src/vm/ops/mod.rs:962`) — cannot clear custom ID tags and has no guard against dictionary attacks on low-entropy domains (`age`, `zip`).

2. **`suppress_small_cells` Implicit-Flow `[pii]`/`[secret]` Bypass (Contradicts `dana guide`):**
   - **Where:** `src/check/types.rs:6820-6863`.
   - **Bug:** Checks `in_tt.cols` (`6820-6836`) for `[pii]`/`[secret]`, **never checks `in_tt.row_tags`**, and unconditionally resets `row_tags: TagSet::empty()` (`6858`). Filtering `where(.email == "...") |> drop(.email) |> suppress_small_cells(by: [.program], min: 2)` compiles cleanly and strips `[pii]` from `row_tags` — directly contradicting `docs/reference/README.md:1269-1270`. Also hardcodes `c.tags.remove("ferpa")` (`6847`), failing to clear `[health]`/`[financial]`/custom tags on QI columns while wiping all `row_tags`.

3. **`dana.policy` Public-Sink Bypass & Inconsistent Discovery:**
   - **Public-sink bypass (`src/core/check.rs:1587-1629`):** `policy_allows_export` (`1588`), `policy_allows_https` (`1596`), and `policy_allows_write` (`1625`) all begin with `allows.is_empty() || ...`. With `allows: []`, `WriteFiles("/etc/")` (even bypassing `is_safe_relative_path`!), `HttpsAllow("evil.com")`, and `WriteTable(Prod, "secret_tbl")` bypass `dana.policy` completely — unlike `policy_allows_local_http` (`1602-1611`) and `policy_allows_local_socket` (`1613-1622`).
   - **Sibling-only policy discovery (`src/cli/mod.rs:2738-2761` vs `2765-2798`):** `load_policy_for` (`check`, `run`, `dry-run`, `test`, `explain`, `fake`) checks only the script's immediate parent directory, whereas `repl`/`kernel` (`load_policy_from_dir_or_ancestors`) and `schema.lock` (`2690-2735`) walk ancestors up to `.git`. Repo-root `dana.policy` is silently ignored for scripts in subdirectories.
   - **`WriteTable.upsert` ignores `row_tags` vs `schema.lock` (`src/check/types.rs:10595-10641`):** Checks `src_col.tags ⊆ dest_col.tags` per column but omits Core IR's `eff_row_tags ⊆ dest_row_tags ∪ dest_col.tags` check (`src/core/check.rs:1712-1715`), allowing a `row_tags=[pii]` table to write a public column into an untagged destination column in `schema.lock`.
   - **Missing `dana.policy` directives (`src/check/policy.rs`):** No `forbid raw_sql`, `forbid https`, `forbid write_files`, or `forbid secret`.

4. **`RawReadDB.raw_sql` Not Read-Only, Bypasses `dry-run` & `schema.lock`:**
   - **Where:** `src/check/types.rs:10677-10792`, `src/runtime/exec.rs:3381-3421`, `src/db/sqlite.rs:44-48`.
   - **Bug:** Checker ensures only that the SQL argument is a literal string with scalar `params: [...]` and `as: Schema`. Execution runs `conn.query_rows` with **no `SET TRANSACTION READ ONLY`**, opens SQLite as `ReadWriteCreate` unless `?mode=ro` is passed, **bypasses `dry-run`**, **bypasses `schema.lock`** (allowing tag laundering if `RawReadDB` is granted), and materializes row-oriented `TableVal`.

5. **REPL, Kernel, Diagnostics & File-Permission Privacy Leaks:**
   - **`untyped` PII strip (`src/formats/infer.rs:146-161`):** `InferredSchema::to_public_table_ty()` deliberately clears all tags (`tags: TagSet::empty()`) even when `pii_hint == true`, so REPL and Kernel `untyped.read_*` expose detected PII columns completely untagged.
   - **`dana kernel` policy bypasses:** `attach_source("modb")` (`src/kernel/dag.rs:1863-1885`) calls `local_http_get_json` without checking `forbid_local_http`/`allow_local_http`; `POST /v1/export` (`src/kernel/export.rs:75-86`) writes files under `work_dir` without checking `allow_export`.
   - **Silent arg dropping in `suppress_small_groups` (`src/check/types.rs:6433-6456`):** Malformed `distinct_by:` (non-`.col`) or unknown args are silently ignored instead of erroring; `distinct_by:` is optional.
   - **`table.profile()` cardinality leak (`src/stats/profile.rs:171-196, 482-513`):** Redacts min/max/mean/sparkline/top-3 on sensitive columns, yet still emits exact `distinct_count` and `null_count` for `[pii]`/`[ferpa]` columns.
   - **Unwired/unlogged `Declassify` (`docs/design/privacy.md:201`, `src/check/types.rs:710-712`, `src/vm/exec.rs:2795-2797`, `src/oracle/eval.rs:887-889`):** `Declassify` parses as a type but has zero wired surface methods; Core VM/Oracle `HostOp::DeclassifyApprove` literally discards the audit `reason` (`Val::Text(_)`) without logging any audit entry.
   - **Unix-only `0700`/`0600` (`src/runtime/exec.rs:8289-8384`):** `write_file_maybe_private` applies permissions strictly under `#[cfg(unix)]` (silent no-op on Windows) and only when `private: true` or `!allows.is_empty()` (`exec.rs:4419`).

---

### 1.2 Lean 4 Formal Core Drift (`verified_core = None`)

`formal/DanaCore/` (`Syntax.lean`, `Check.lean`, `Eval.lean`, `Soundness.lean`, `NonInterference.lean`, `Text.lean`, `Tests.lean`) proves schema/type soundness and termination-/error-insensitive non-interference (TEINI) strictly for **Dana Core IR v0.1**.

In `src/lower/mod.rs:29`, `ExecProgram::try_to_core_program()` (`src/runtime/ir.rs:2149-2922`) returns **`None`** — silently skipping `core::check_program` and opting the entire program out of Lean's proved theorems with zero user visibility — whenever a script uses **any** `v0.2–v0.7` feature:

- **v0.7 Capabilities & Policy (`src/runtime/ir.rs:2150-2166, 2220`):** `LocalHttpAllow`, `LocalSocketAllow`, `forbid/allow local_http|local_socket` exist in Rust `src/core/syntax.rs:454-461, 1606-1612` but are completely absent from `formal/DanaCore/Syntax.lean:537-582, 1174-1182`.
- **v0.2–v0.6 Relational & Privacy Operators (`2533-2536, 2625, 2688-2690`):** `SuppressSmallCells`, `Shuffle`, `PivotLonger`, `DedupeBy`, `CoarsenCol`, `CountIf` — **none of the v0.5–v0.7 privacy declassifiers/coarseners (`suppress_small_cells`, `shuffle`, `coarsen`, `.round_to`) are modeled or proved in Lean.**
- **~60+ `ExecPrimOp` extensions (`38-174`, rejected at `2327, 2879-2886`):** All `Float` math, `Decimal` ops, `ValToText` (any `"#{expr}"` interpolation), `RecordField` (any struct field access), `Json.encode`, `format_csv`, `Text`/`List`/`Date`/`Timestamp`/`Table` stdlib, `Stats.*` (`Stats.corr` returns `Float` in surface vs `Option(Float)` in Lean at `2884`), `ChartMakeEx`.
- **~30+ `ExecHostOp` extensions (`178-290`, rejected at `2897`):** `WritePrivate`, `ReadCsvEx`, `ReadJsonl`, `ReadXlsx`, `WriteCsv`, `WriteJsonl`, `WriteReportMarkdown`, `WriteChartSvg`, **`WriteTableUpsert`**, `RawSqlQuery`, `Https{Post,Put}Json`, `LocalHttp*`, `LocalSocket*`, `JsonResponse.*`, `ConsolePrint*`, `ArgsFirst`, and all `Fake*` doubles.
- **Control flow, tests & specs (`2806, 2918-2921`):** `ForLoop`, `WhileLoop`, `Assert`, `CheckPromise`, literal/bind/list `case` patterns.
- **Crypto divergence (`src/runtime/ir.rs:10-17`):** Lean models `pseudonymize` using FNV-1a (`CoreV01Fnv1a`), while production executes HMAC-SHA256 (`HmacSha256`).
- **Documented Lean trust boundary (`formal/README.md:49-54`, `docs/design/privacy.md:303-325`):** TEINI assumes `status = ok` on both runs, so traps (`divByZero`, overflow, explicit `.stop`) under sensitive `pc` can leak via earlier public stdout/side effects; `SourceDB` schema fidelity (`progRespectsDB`) is assumed; timing/memory channels and DP composition across runs lie outside the proof.

---

### 1.3 Query Planner, SQL Pushdown, VM & DB Scale Cliffs

1. **SQL Pushdown Silently Gives Up on Common Queries:**
   - **`Sum`, `Mean`, `Stddev`, `Variance` NEVER push to SQL (`src/plan/pushdown.rs:3022-3096`):** Only `Count`, `CountIf`, `CountDistinct`, `Min`, and `Max` push; every other aggregate hits `(other_op, _) => Err("aggregate ... requires local VM")` (`3091-3096`), pulling *every raw row* over the wire.
   - **Post-join filters NEVER push (`src/plan/opt.rs:3103-3259`):** Unlike Core IR (`787-853`), `ExecPlan`'s `push_or_fuse_exec_filter` does **not** handle `ExecPlan::Join` (falls into `other =>` at `3254`), so filters after a join never push below the join or into SQL branches.
   - **Order-sensitivity traps (`src/plan/pushdown.rs:2188-2240, 2628-2656, 7807-7819`):** Grouped `ExecPlan::Summarize` refuses pushdown unless `order_insensitive == true` (`7807-7819`); `Join` requires `order_insensitive == true` (`2651-2656`) plus `schema.lock` PK/uniqueness proof for checked-cardinality joins (`2628-2640`); `Sort` only pushes when keys cover all output columns or a proven unique key (`2188-2195`); `Limit` only pushes when `deterministic_order == true` (`2238-2240`). Cross-DB joins (`all_same_live == false`, `src/vm/exec.rs:365-384`) cannot push as one plan (`533-638`).
   - **Arithmetic, `Float`, `Window` & SQLite gaps (`src/plan/pushdown.rs:1522-1564, 4504-4523, 6842-7007, 7980-8069`):** All `Float` ops/comparisons and checked arithmetic (`+ - * / %`, unary `-`) block pushdown; on SQLite, `Decimal` & `Timestamp` ops/comparisons/joins/grouping/`AddDays`/`DaysBetween`/`DateYear`/`AtMidnightInTz`/`TryParseDecimal`/`ClampDecimal` never push; on Postgres, `MIN`/`MAX` on `Bool` fails pushdown (`3065-3068`); `Window`, `PivotWider`, `PivotLonger`, `Crosstab`, `FillGaps`, `SuppressSmallCells`, `Shuffle`, and `Pseudonymize` are hard VM barriers (`7998-8069`), and `SuppressSmallGroups` (`3116-3158, 7795-7819, 7980-7997`) only bridges `Summarize` beneath it under those same narrow rules.
   - **Optimizer gaps (`src/plan/opt.rs`):** Zero cost-based optimization / cardinality estimation / join reordering / build-probe side swap; no general projection pushdown below `Filter`, `Join`, `Sort`, `Window`, or into CSV/Parquet (dead `Derive` pruning resets `needed = None` at `Join`/`Distinct`/`GroupBy`/`Window`/`Filter`, `3429-3573`); no `Limit` pushdown or Top-N bounded heap; no filter pushdown across `Distinct`/`DedupeBy`/`GroupBy` keys; `may_stop_exec_row_expr` (`2702-2759`) marks all checked arithmetic, `DivFloat`, `AbsInt`, `Clamp*`, `Round*`, `DateTrunc*`, and `CallPure` as `may_stop = true`, blocking filter pushdown and dead-`Derive` pruning; helper inlining caps at `MAX_INLINE_DEPTH = 4` (`1124, 2223-2471`).
   - **Postgres & SQLite driver traps:** Postgres `from_source_db` wraps every `Text` column in `CAST("col" AS TEXT)` + `needs_wrap_for_filter = true` subquery (`src/plan/pushdown.rs:1770-1780, 1828`) and emits `COLLATE "C"` (`1151-1156, 2210-2213, 4401-4405`), defeating default locale Postgres B-tree indexes. `run_extended_query` (`src/db/postgres.rs:549-605`) sends unnamed `Parse`+`Bind`+`Describe`+`Execute`+`Sync` per query and requests text format (`0`, `589-590`) despite `decode_pg_binary` (`1467-1615`). SQLite (`src/ffi/sqlite.rs:185-221`, `src/db/sqlite.rs:43-58`) never sets `WAL`, `synchronous = NORMAL`, `cache_size`, or `temp_store = MEMORY`.

2. **`WriteTable.upsert` $O(N^2)$ + $2N$ Round-Trip Cliff & Missing DB Ops:**
   - **Bulk cliff (`src/runtime/exec.rs:3202-3204`, `src/db/sqlite.rs:501-585`, `src/db/postgres.rs:766-841`, `src/db/mod.rs:1025-1120`):** Converts `Val::Columnar` -> row-oriented `TableVal`, runs `compute_upsert_diff` even when `dry_run == false`, performs an **$O(N^2)$ linear scan** over `seen: Vec<(Val, Vec<Val>)>` (`db/mod.rs:1049`), fires **1 `SELECT` per row** + **1 `INSERT ... ON CONFLICT` per row** (200,000 sequential round trips for 100k Postgres rows!). Single-column key only (`src/runtime/ir.rs:244`, `db/mod.rs:723-729`); zero `COPY FROM STDIN`, zero `VALUES`/`UNNEST` batching, zero prepared statement reuse on Postgres.
   - **Operational DB gaps:** Zero user-facing transactions (`begin`/`commit`/`rollback`/isolation), zero `INSERT`/`UPDATE`/`DELETE`/`MERGE`/`TRUNCATE`/DDL, zero incremental watermarks/CDC; `DbRegistry` (`src/db/mod.rs:757-852`) holds one connection per DB name (no pooling, reconnect, or retries); Postgres `connect_timeout` only (`src/db/mod.rs:163`, `src/db/postgres.rs:856-864` — zero socket read/write timeout, `statement_timeout`, or `CancelRequest`); SQLite hardcodes `DEFAULT_BUSY_TIMEOUT_MS = 5_000` (`src/ffi/sqlite.rs:31, 219, 235`); strictly `Sqlite` and `Postgres` (`SqlDialect`, `db/mod.rs:34-37` — no DuckDB, MySQL/MariaDB, MSSQL, ClickHouse, Snowflake, BigQuery, Arrow Flight, or ADBC).
   - **`dry-run` gaps:** `UpsertDiff` lacks `Delete` diffs (`db/mod.rs:562-584`, despite `docs/CHARTER.md:144`), caps samples at `MAX_SAMPLE_DIFFS = 20` (`30`), Postgres errors on missing table (`db/postgres.rs:784-788`) while SQLite tolerates it (`exec.rs:3311-3331`, `db/sqlite.rs:524`), multi-step writes read stale pre-existing DB state, non-GET network calls return `JsonValue::Null` (`exec.rs:5011-5014, 5433-5442`), `raw_sql` skips `dry-run` (`3381-3421`), file `dry-run` prints byte/row counts without content diff (`1299, 1324, 4430-4735`), and `dry-run` skips `--allow-export` enforcement (`1275, 3002, 3232, 4408`).

3. **Out-of-Core Streaming Doesn't Exist Yet (Contradicts Charter & Architecture):**
   - `docs/design/architecture.md:79` and `docs/CHARTER.md:155-156` describe out-of-core batch streaming, **but** `VmTable` (`src/vm/ops/mod.rs:66-69`) holds full `batches: Vec<Batch>` in RAM and `BatchStream` (`201-231`) wraps `Vec::into_iter` (used only in `op_limit` `792-823`). Zero external disk spill exists anywhere.
   - `op_select` / `op_drop` (`src/vm/ops/mod.rs:281-360`) deep-copy every column via `b.cols[ci].clone()` (`306, 349`) because `Column` is not `Arc`-wrapped (`src/vm/batch.rs:95-100`); `eval_exec_plan_to_table` (`src/vm/exec.rs:482-492`) clones full `VmTable` from `env`; `rows_to_batches` (`src/vm/batch.rs:1025-1030`) double-clones `Vec<TableRow>`.
   - **8 VM operators de-vectorize full tables into boxed row-wise `TableVal`s:** `op_window` (`src/vm/ops/sort_win.rs:347`), `op_fill_gaps` (`738`), `op_pivot_wider` (`867`), `op_pivot_longer` (`990`), `op_crosstab` (`1059`), `op_shuffle` (`1214`), `op_suppress_small_groups` (`src/vm/ops/agg.rs:1749`), and `op_suppress_small_cells` (`agg.rs:1997`). `op_sort` (`sort_win.rs:66-107`) allocates `coords` + full `out_rows` + `rows_to_batches` (3–5× RAM); `op_hash_aggregate` (`agg.rs:1123-1298`) retains all evaluated batches + `part_rows` + `CollectVals(Vec<Val>)`; `op_hash_join` (`join.rs:122-193, 654, 887`) always indexes the right input without swapping the smaller side.
   - **Quadratic VM traps & parallel limits:** `WindowFn::Rank` (`sort_win.rs:448-455`) scans `ridxs[..pos]` per row (**$O(N^2)$** per partition, contradicting its doc comment); `CoreV01` `WindowFn::RunningSum` (`537-544, 658-660`) clones & re-sorts prefix per row ($O(N^2 \log N)$); `src/vm/parallel.rs:18, 82-88, 140-142` caps threads at `clamp(1, 8)` and silently swallows worker panics on `h.join()`.
   - **Scalar vectorization fallbacks (`src/vm/expr.rs:1149-1166, 1525-2214`):** `ConcatText`, `TrimText`, `ContainsText`, `SliceText`, `TryParse*`, `Date`/`Timestamp` ops, `RoundDecimal`, nullable math/cmp, and `CallPureFallback` box per-lane values into `RegVal::Generic(Vec<Val>)` (`2202-2213`).
   - **Whole-file RAM I/O:** `eval_read_parquet` (`src/runtime/exec.rs:4717, 4762-4766`) and `infer_parquet_schema_from_file` (`src/formats/parquet.rs:2501-2507`) call `fs::read()` to slurp the whole file; Parquet writer (`parquet.rs:4586-4775`) constructs the entire output in `Vec<u8>`; hard caps reject row groups `> 16,777,216` rows, pages `> 64 MiB`, and footers `> 32 MiB` (`parquet.rs:31-33, 290, 3959, 4006`); XLSX (`exec.rs:4834`, `zip.rs:25-30`) slurps the full ZIP under a 64 MiB cap.

---

### 1.4 Language, Type-Checker, Stdlib, Formats, Networking, Stats & Viz Gaps

- **Language & Type-Checker (`src/syntax/ast.rs`, `src/check/types.rs`, `src/check/resolve.rs`, `src/core/syntax.rs`):**
  - Zero generics, row polymorphism, macros, or custom `|>` verbs (`ast.rs:115-204`, `types.rs:4711-5435`).
  - Broken lambdas (`ExprKind::Lambda` hardcodes every parameter to `LTy::public(Ty::Int)` at `types.rs:3280`; untyped `LambdaParam` at `ast.rs:516-519`; no `Fn(...)` type syntax in `resolve_named_type` `types.rs:443-729`).
  - Flat table columns only (`Ty::to_scalar_ty` at `core/syntax.rs:937-962` rejects `List`, `Map`, `Tuple`, `Table`, `Result`; `types.rs:777, 1256, 4954`); no first-class `Json` type or `Json.decode`; `ScalarTy::Data(Name)` blocked in `schema.lock`, REPL, and kernel (`repl/mod.rs:2453`, `kernel/dag.rs:2527`).
  - Empty stdlib shell namespaces (`resolve.rs:33-36`): `use Math`, `use Text`, `use Date`, `use Timestamp` resolve, yet **zero** functions exist under them in `check_namespace_call` (`types.rs:8842-9772`).
  - Collection/scalar gaps: `List` rejects `xs[i]` (`8046-8053`) and lacks `.last`/`.map`/`.filter`/`.fold`/`.sort`/`.reverse`/`.slice`/`.concat`/`.contains?` (`8149-8187, 11357-11429`); `Map` lacks `.size`/`.empty?`/`.keys`/`.values`/`.has?`/`.set`/`.remove`/`for` iteration/`m[k] = v` (`2636, 2666-2691, 8036-8045`); `Text` lacks `.split`/`.replace`/`.index_of`/`.trim_start`/`.trim_end`/`.pad_*`/`.chars` (`11106-11196, 15959-15976`); `Date` only has `.year` (`15952-15957`), `Timestamp` has no component accessors or `.epoch_seconds`, `in_list_base_ty` (`16025-16035`) omits `Timestamp`/`Duration`; zero **regex** anywhere.
  - Broken `case` pattern matching (`types.rs:12387-12663`): no exhaustiveness check (`12526`), missing cross-arm unification when `state_vars.is_empty()` (`12485-12524`), silent `_ => ExecPattern::Wildcard` (`12661`) breaking tuples/negative ints/`Decimal`/atoms/nested patterns, unvalidated constructor names/arities (`12564-12606`), list literal wildcards (`12639-12643`), no guards/or-patterns/struct destructuring.
  - Unchecked operators & row exprs: `BinOp::Is` compiles to `PrimOp::Eq` (`4021-4027`); `BinOp::Mod` (`4014-4020`) and `< <= > >=` (`3896-3910`) skip operand type checks; `check_row_expr` skips operand type checks on `+ - * / %` (`13665-13713`), skips pure UDF arg count & type checks (`13964-13998`), rejects `case`, block `if`, `Map` indexing, struct fields, enum constructors, and `Json.encode` (`14068`).
  - `Result`/`try` (`3513-3585`): `try` ignores `Option`, lacks `map_err`, turns `Error(e)` into fatal `ExecExpr::Fail` in non-`Result` functions (`3549-3563`); no `.map`/`.and_then`/`.ok?`/`.error?`.
  - Flat global module namespace (`types.rs:247-291, 1454`): duplicate names across files silently clobber; `expose` is bypassed on unqualified calls (`8644-8709` vs `9681`) and types/schemas/structs/enums/consts; `UseDecl.items` (`ast.rs:72`) ignored; `ExposeItem::Type` vs `TypeAll` erased (`resolve.rs:509`); resolution checks `root_dir` only (`166, 353`).
  - Ghost capabilities: `Clock` (`types.rs:463, 1627`) and `Declassify` (`710`) resolve as types with zero surface methods.
  - Relational gaps: missing `right_join`, `full_join`, `left_join_many`, `cross_join`, inequality/range joins, `asof_join`, fuzzy joins, `lateral`/`unnest`; missing windows (`dense_rank`, `ntile`, `cume_dist`, `percent_rank`, `first_value`/`last_value`, `ROWS`/`RANGE` frames, time-based rolling, `lag`/`lead` defaults, expression args); missing aggs (`string_agg`, `array_agg`, `arg_min`/`arg_max`, `sum_if`/`mean_if`, `bool_and`/`bool_or`, grouped `corr`/`covar`, `ROLLUP`/`CUBE`, HLL/t-digest sketches); missing math (`sqrt`, `pow`, `exp`, `ln`, `log10`, trig, bitwise) & pipeline JSON path extraction (`json_extract`).

- **Formats, Ingestion, `dana fake` & `dana infer-schema`:**
  - **Parquet (`src/formats/parquet.rs`):** skips field 12 `statistics` (min/max/null_count, `734-745, 1094`), bloom filters, and page indexes; zero row-group predicate pruning or downstream projection pushdown; lacks `DELTA_BINARY_PACKED`, `DELTA_LENGTH_BYTE_ARRAY`, `DELTA_BYTE_ARRAY`, `BYTE_STREAM_SPLIT`, boolean `RLE`, `INT96`, `LZO`/`BROTLI`/`LZ4`, nested `REP_REPEATED`/`LIST`/`MAP`/`Struct` (`1802-1814, 2384-2396`), `Snappy` write (`89-105`), `DataPage` v2 / dictionary write (`2118-2151`), and `on_bad_rows: :quarantine` (`2346-2352, 4086-4092`).
  - **CSV/JSON/XLSX:** No `files.read_json` / `files.write_json` (despite `format_json_array_table` at `json.rs:1020-1053`); no JSONL columnar `VmTable` path (`exec.rs:4301-4365`) or `fields:` path mapping (`json.rs:820`); 16 MiB JSONL line limit (`json.rs:24, 664-672`); no multi-file globs or Hive partitions (`check/types.rs:9841, 10067`, `exec.rs:4184-4189`); no `read_text`/`read_bytes`/`list_files`; CSV lacks `delimiter:`/`skip_rows`/`has_header`/custom nulls/custom date formats (`time.rs:97-240`)/non-UTF8 (`csv.rs:244-249`), unterminated quotes hard-abort (`218-223`), `sanitize_formulas` defaults `false` (`check/types.rs:10312-10314`); XLSX ignores uncalculated `<f>` formulas (`xlsx.rs:601-679`), lacks `skip_rows`/`header_row`/`range:`, ignores merge cells/hidden rows, uses bloated `<c t="inlineStr">` writer (`1492-1748`), rejects `sanitize_formulas:` (`check/types.rs:10196-10204`), rejects ZIP64/encrypted ZIPs (`zip.rs:185-187, 245-247`); no direct SQLite file open without `--db`; no Arrow IPC/Feather/Avro/Iceberg/Delta/DuckDB/`s3://`.
  - **`dana fake` (`src/formats/fake.rs`):** Single flat table only (zero foreign keys / cross-table integrity); naive uniform sampling (`293-385`, 10% nulls `261`); no skewed/copula synthetic-twin mode; weak `where` solver (`106-165` ignores `or`, `.in?`, `Date`/`Timestamp` bounds `197-247`, `unique`); hardcoded seminary string list (`392-422`); CSV/TSV/JSONL only (`22-26`).
  - **`dana infer-schema` (`src/formats/infer.rs`):** 19-substring column-name check only (`looks_like_pii_column`, `298-321`) — zero cell-value inspection, misses `sid`/`student_person_id`/value patterns, emits `[pii]` only (`137`, never `[ferpa]`/`[health]`/`[financial]`/`[secret]`), no `where`/enum/`unique` inference, no `--sheet` (`cli/mod.rs:2416, 2421`), Parquet inference fakes `non_null_count` (`parquet.rs:2458-2507`).

- **Networking (`src/net/https.rs`, `src/net/local_http.rs`, `src/ffi/tls.rs`):**
  - `HttpsAllow` lacks `delete_json`/`patch_json`/`head`/`get_text`/`get_bytes`/`download_file` (`types.rs:10793-10799`); sends `User-Agent: dana/0.2` and `Connection: close` (`https.rs:279-284`, no keep-alive pooling); discards HTTP status and headers (`629-643`, no `Link`/`Retry-After`); `JsonResponse` lacks `float_at`/`decimal_at`/`array_len`/`headers`/`status` (`735-932`); zero retries/backoff, discards error response bodies, and mislabels non-GET errors `"HTTPS GET failed..."` (`316-353, 410-414`); missing TCP connect timeout (`334`); hardcoded 30s / 32 MiB (`26, 30`); 3xx redirects hard-fail (`405-409`); no OAuth2/Basic Auth/SigV4/mTLS/multipart/GraphQL/proxies/HTTP2/SSE; `tls.rs` omits `SSL_CTX_set_min_proto_version`.

- **Stats & Visualization (`src/stats/`, `src/viz/`):**
  - `Stats` has only 5 functions (`src/stats/mod.rs:308-813`) — missing CIs, correlation matrices/p-values, paired/1-sample t-tests, effect sizes, Fisher's exact, ANOVA, Mann-Whitney/Wilcoxon/Kruskal-Wallis/KS/Shapiro-Wilk, multiple/logistic regression, A/B sample-size & power, Bonferroni/BH FDR, bootstrapping, STL/EWMA/ARIMA, cohort/funnel helpers, public CDF/PDF/PPF; `profile()` (`stats/profile.rs`) lacks skewness/kurtosis/p01/p05/p95/p99/duplicates/string lengths.
  - Charts (`src/viz/svg.rs`) limited to 5 static light-only SVG types (`800×480` `15-16`, truncated x-labels `293, 446, 979` & legend `90-92`, unsorted `Line` `451-470`, no scatter downsampling/hexbinning, no hover crosshairs/facets/log scales/CI bands/PNG export).
  - Reports (`src/viz/report.rs`, `src/oracle/value.rs:102-107`) use 4 rigid Vec buckets that lose insertion order (`62-95`), have zero JS interactivity (no table search/sort/pagination/CSV download), no row cap, no dark mode/print CSS, and no dataset/report diffing.

---

### 1.5 CLI, REPL, Kernel & Documentation Staleness

- **CLI (`src/cli/mod.rs`, `src/base/diag.rs`):**
  - `dana check --db` / `--attach` are silent no-ops (`424-473`); `expand_dana_paths` (`2800-2820`) is non-recursive (`dana test` skips `examples/wts/*.dana`); inconsistent `--flag=val` across `test`/`infer-schema`/`fake` (`571-620, 2334-2395, 2453-2532`); `--json` absent on `test`/`explain`/`schema-sync`/`vendor`/`infer-schema`/`format --check`, while `run --json` (`1083-1141`) omits structured tables/profiles/charts & drops warnings (`990-994`), and `render_diagnostics_json` (`base/diag.rs:306-359`) omits `secondary` labels & `primary.message`.
  - `dana test` lacks `--schema-lock` (`673`), `--json`/JUnit, and aborts on the first compile error (`661, 670, 679, 689`); `dana format` lacks `--stdin`/`--stdout`; `dana guide` (`145-166`) stops at the first `## ` match; `dana vendor` lacks `add`/`update`/`list`/`audit`/`status`; missing `lsp`, `index`, `watch`, `init`, `diff`, `lineage`, `audit`, `certify`, `doc`, `mcp`, `peek`, `q`, `twin`, `trace`, `schema-sync --modb`.
- **REPL (`src/repl/mod.rs`):** Raw `BufRead` (`4-5, 1439-1518` — no arrow keys, history, Tab completion, or Ctrl-C); **$O(N^2)$ session re-execution on every turn** (`581-648, 1146-1159`); fragile multiline (`203-283, 488-492`); no `:save`/`:load`/`:undo`/`:time`; hardcoded `MAX_TABLE_PREVIEW_ROWS = 50` (`54`); stale `"Dana v0.6 Safe REPL"` banner (`1450`).
- **Kernel (`src/kernel/`):** Single global `Arc<Mutex<KernelEngine>>` (`mod.rs:285`, `server.rs:272, 300`); no interrupt/cancellation/timeout; unbounded `thread::spawn`, `Connection: close`, rejects `chunked`, no CORS, no SSE/WebSocket (`server.rs:40-60, 133, 201-208`); single session / no `.danabook` persistence; no content-hash dirty tracking (`dag.rs:489-506`); batch upsert re-runs downstream cells (`server.rs:385-396`); full-module recompile per cell (`dag.rs:643-781`); replay fallback re-runs I/O (`747-760`); naive `split_use_lines` (`2184-2203`); SQLite-only non-DAG SQL cells (`348, 978-1153, 2703-2740`); hardcoded `dry_run: true` (`1193`) & missing HTTP/UDS/Write/Secret caps (`664-678`); broken MoDB snippet (`2946`); export bugs (`export.rs:75-86, 116, 135-141, 233, 296`); non-crypto xorshift64 token fallback (`mod.rs:174-191`).
- **Repo Version Drift & Direct Reference Contradictions:**
  - Version drift: `Cargo.toml:3` is `0.7.3`; `AGENTS.md:10-28, 43, 49, 56-57` cites `v0.5`, `10` examples, `12-parser` fuzzer; `README.md:10, 129, 133, 173, 210` cites `v0.7.2` and mixed `12`/`13`-parser; `docs/ROADMAP.md:22, 28, 30, 73, 78` cites `v0.7.0`, `10` scripts, `v0.1` reference, and marks `v0.7.3` DX as "Upcoming"; `Makefile:5, 93-99` lacks `check-v07`, `test-kernel`, `test-v073`; `src/repl/mod.rs:1450` prints `v0.6`; `src/syntax/ast.rs:1` & `parser.rs:1, 4, 12` cite `v0.1` and `1,024` vs `128`; `src/cli/mod.rs:1008` cites `Core IR v0.1`; `examples/README.md:1, 6-7` cites `Phase 0`; `docs/CHARTER.md:26` forbids web notebooks while `danabook-plan.md` builds DanaBook; `docs/design/architecture.md:10-12, 99-100` cites `v0.1 Draft`, nonexistent `src/base/{prims,hostops}.rs`, and a `~300-line` oracle.
  - Direct `docs/reference/README.md` vs code contradictions:
    1. `Decimal` interpolation: `docs/reference/README.md:1205-1206` claims `12.50` -> `"12.50"`, contradicting `src/oracle/value.rs:1206-1208` (strips trailing zeros -> `"12.5"`) and `docs/reference/README.md:969` (`16.50` -> `"16.5"`).
    2. `suppress_small_cells` & `row_tags`: `docs/reference/README.md:1269-1270` vs `src/check/types.rs:6820-6863`.
    3. `case` tuple patterns: `docs/reference/README.md:316` vs `src/check/types.rs:12661`.
    4. `is` operator: `docs/reference/README.md:301` vs `src/check/types.rs:4021`.
    5. `.in?(list)` types: `docs/reference/README.md:187` (`Timestamp`, `Duration`) vs `src/check/types.rs:16032`.
    6. `dana check --db/--attach`: `docs/reference/README.md:1185` vs `src/cli/mod.rs:424-473`.

---

## Part 2 — The 8 Category-Defining "So Obvious It Feels Like Magic" Breakthroughs

Why do developers fall irrationally in love with tools like DuckDB, uv, Ripgrep, VisiData, Marimo, and Typst — and what can **only** Dana pull off because it unites a privacy-typed compiler, Lean 4 formal proofs, a Polars-beating zero-crate VM, and SQL pushdown in one binary?

### Breakthrough 1 — Zero-Boilerplate Instant Mode + "The Eject Button" (`dana peek`, `dana q`, `dana diff`)

Make `dana` the first single binary developers reach for on any CSV, Parquet, Excel, JSONL, or SQLite/Postgres source — with **zero** ceremony on second 1, and **1-keystroke graduation** into production code on minute 5:

```sh
# 1. Zero-crate interactive TUI explorer with inline sparklines, null bars & auto-PII redaction
dana peek sales.parquet
dana peek "logs/2026-*.jsonl.zst"
dana peek seminary.db::enrollments

# 2. Instant CLI pipeline queries over files, globs, stdin, SQLite, or Postgres
dana q "sales_*.parquet |> where(.amount > 100) |> group_by(.region) |> summarize(rev: sum(.amount)) |> sort_desc(.rev)"
cat messy.csv | dana q "|> profile()"
dana q "sem.db::enrollments |> join_many_to_one('students.parquet', on: .student_id) |> limit(20)"

# 3. Git-diff for data: schema, row-count, key-matched value diffs, KS/histogram drift, AND privacy regression diff
dana diff prod_v1.parquet prod_v2.parquet --key .order_id
dana diff --git HEAD~1 HEAD -- enrollment_report.dana --db Seminary=sqlite://...
```

- **Auto-PII protection even without a `schema`:** Content + header classification automatically masks `[pii]`/`[ferpa]` columns in `dana peek` unless cleared by `dana.policy` + `--show-sensitive`.
- **The Eject Button (`e` in `dana peek`, `--graduate` in `dana q`, `:graduate` in `dana repl`):** Freezes the inferred schema, detected sensitivity tags, and every `|>` step interactively explored into a clean, canonically formatted `.dana` module whose pipeline function carries an `examples` block of synthetic rows, so `dana test` passes on the script as written. Exploration never gets stranded in a throwaway shell command or messy notebook.
- **`dana diff` privacy regression check:** Flags not only schema/value/statistical drift, but policy-level regressions (e.g., *"PR exposed `[ferpa]` column `.raw_gpa` to public output or lowered `min_group_size` from 10 to 5"*) as terminal diffs, GitHub PR Markdown, or standalone HTML.

### Breakthrough 2 — `dana twin` (Mathematically Private Synthetic Twins)

Solve the #1 bottleneck in AI-assisted engineering on regulated data: letting developers and coding agents build, debug, and benchmark pipelines against realistic multi-table schemas without ever exposing a single real PII/FERPA/HIPAA record:

```sh
dana twin --db Prod=postgres://... --schema-lock schema.lock --policy dana.policy \
          --rows 50000 --out ./dev-twin.sqlite
```

1. **Aggregate-only statistical extraction:** Reads the source DB/Parquet strictly through privacy-safe aggregates respecting `dana.policy`'s `min_group_size` (plus optional differential-privacy noise): marginal distributions, Zipf skew, null rates, string format shapes, **foreign-key overlap & fan-out cardinality distributions**, temporal seasonality, **cross-column correlations (Gaussian copula)**, and *shapes* of malformed records — **never copying a single real sensitive record**.
2. **Multi-table referentially coherent synthesis:** Emits a local SQLite DB (or Parquet bundle) honoring every schema `where` constraint, join key relationship, skew, and edge case, with realistic format-faithful fake entities (`elena.park@example.invalid`) and a signed attestation proving zero real records entered the twin.
3. **Instant safe agent loop:** Humans and AI agents run `dana run --db Prod=sqlite://./dev-twin.sqlite pipeline.dana`, debug edge cases and SQL pushdown plans locally, and deploy to live Postgres cleanly.

### Breakthrough 3 — Proof-Carrying Data Exports (`dana run --attest` + `dana verify`)

Turn Dana's static privacy lattice, `dana.policy`, `schema.lock`, `vendor.lock`, and Lean Core IR into the **"HTTPS padlock" for data files and reports**:

```sh
dana run --attest --sign-key "$SIGNING_KEY" export_colab_parquet.dana
# Produces colab_training.parquet (receipt embedded in Parquet key-value footer metadata)
# + colab_training.parquet.dana-receipt.json (in-toto / Sigstore-compatible statement)

dana verify colab_training.parquet
```

```text
✓ VERIFIED  Ed25519 signature valid · SHA-256 artifact hash matches
  Source:   export_colab_parquet.dana (sha256:9f2c...) + vendor.lock ✓
  Policy:   dana.policy (min_group_size=10, forbid manual_declassify)
  Formal:   Lean Core IR v0.2 non-interference verified ✓
  Privacy:  [pii] dropped · [ferpa] k-anonymous (min=10, 2 cells / 4 rows suppressed)
  Lineage:  populi.enrollments@2026-11-30 (48,210 in -> 47,980 out) · 0 quarantined
```

- Embeds natively in Parquet footer metadata, inside HTML5 reports as a clickable **"Verified by Dana" padlock drawer**, and as sidecar `.dana-receipt.json`.
- Enforceable both via `dana.policy` (`require attestation`) and downstream ingest (`require_verified: true`), turning weeks of manual compliance audits into a 10ms check.

### Breakthrough 4 — Pipeline X-Ray & Row-Level Blame (`dana trace` + `--why-dropped` + `--watch`)

Eliminate "comment out stages 6–12 and print `.head()`" debugging forever:

```sh
dana trace enrollment_report.dana --db Seminary=sqlite://...
```

```text
Stage  Operator                          Rows        Δ Rows    Time     Engine  Privacy State
──────────────────────────────────────────────────────────────────────────────────────────────────
  0    SourceDB(Student)                 48,210                 11ms    SQL     cols:[pii]
  1    where(.active?)                   31,402     -16,808     pushed  SQL     cols:[pii]
  2    join_many(enrollments)           142,890    +111,488     17ms    SQL     row:[pii] cols:[ferpa]
  3    group_by(.program, .term)             46    -142,844      8ms    VM      row:[pii,ferpa]
  4    suppress_small_groups(min: 5)         39          -7      1ms    VM      PUBLIC ✓ (cleared [pii,ferpa])
  5    window(headcount_change)              39           0      1ms    VM      PUBLIC ✓
```

- **Row-level blame (`--why-dropped`, `--blame-null`):** Pinpoint the exact stage and predicate/key/suppression rule where a matching row vanished or a column first turned `none` (redacted safely for sensitive columns).
- **Content-hashed incremental hot-reload (`dana trace --watch`):** Pure pipeline stages cache `Arc<VmTable>` outputs by AST/input hash; saving a downstream edit re-runs only modified downstream stages in milliseconds and displays live before/after stage deltas.

### Breakthrough 5 — Built-In Privacy-Firewall MCP Server (`dana mcp`)

Give every MCP-compatible coding agent (Claude Code, Codex, Cursor, T3 Code, Mosh) a zero-config, single-binary **privacy-guarded data harness**:

```sh
dana mcp --db Prod=postgres://... --schema-lock schema.lock --policy dana.policy --dir ./data
```

- **Compiler-enforced context firewall:** Agents inspect schemas, redacted `profile()` sparklines, lineage graphs, and run Dana queries — while `[pii]`/`[ferpa]`/`[health]` values and implicit filter/order side channels are mathematically prevented from escaping into LLM prompts/transcripts.
- **Zero schema hallucination & loud join safety:** `schema.lock` + `join_one`/`join_many_to_one` catch wrong columns and fan-out bugs at check/run time instead of silently returning bogus numbers.
- **Built-in `dry-run` + Graduation:** Agents prototype safely against redacted real data or a `dana twin`, inspect write diffs, and materialize clean, formatted, tested `.dana` scripts into the repo.

### Breakthrough 6 — Zero-Crate `dana lsp` + Inline Pushdown & Privacy Badges + `dana lineage`

Expose Dana's compiler and optimizer intelligence directly inside VS Code, Zed, Neovim, Helix, and CI:

- **Zero-crate JSON-RPC `dana lsp`:**
  - Hover any `|>` stage to see the exact inferred structural table schema `(col: Ty [tags])` at that stage.
  - Inline inlay badges on every `|>` line: **`⚡ SQL (Postgres)`** vs **`⚙ VM (reason)`**, and live privacy state **`[pii, ferpa]` → `✓ PUBLIC`**.
  - Autocomplete `.column` names from `schema.lock`, quick-fixes (`E0201`/`E0202`, `?? 0.0`, `suppress_small_groups`), and CodeLens **"Run `examples` / `test`"**.
- **`dana lineage` + Semantic Schema Annotations:**
  - Export compiler-exact multi-file **column-level lineage and sensitivity-flow graphs** (`--format mermaid|html|json|openlineage`) plus `dana index --json` for zero-LLM agent codebase navigation.
  - Optional Malloy-style `@key`, `has_many`, `belongs_to` relationships on `schema` declarations (automatically giving `join_one`/`join_many_to_one` and SQL pushdown compile-time PK proofs without hunting through `schema.lock`).

### Breakthrough 7 — Zero-Crate Cloud Parquet (`S3Allow`), Self-Healing Quarantine & True Out-of-Core Engine

Remove every scale, ingestion, and database wall:

1. **Zero-Crate `S3Allow("bucket/prefix/")` + HTTP `Range:` Parquet:** Reuse Dana's existing SHA-256 + HMAC-SHA256 (`src/formats/crypto.rs`) and OpenSSL TLS (`src/ffi/tls.rs`) to implement AWS SigV4 + HTTP `Range:` Parquet reads — fetching only the footer, pruning row groups via min/max `Statistics`, and downloading only projected columns under `S3Allow` + `dana.policy`.
2. **Multi-File Globs, Hive Partitioning & Direct SQLite:** `read_parquet("data/year=*/part-*.parquet", hive_partitioning: true, union_by_name: true)` and `files.open_sqlite("local.db")` without CLI ceremony.
3. **Self-Healing Quarantine Workbench:** Uniform `(rows, bad)` quarantine across CSV, JSON, JSONL, XLSX, Parquet, and HTTP; `bad.summary()` auto-clusters thousands of bad rows into redacted root-cause buckets, and `bad.to_triage_html()` generates a shareable partner remediation report.
4. **True Streaming, Bulk Postgres `COPY` & Full SQL Pushdown:** Fix `Sum`/`Mean`/`Stddev`/`Variance` pushdown, post-join filter pushdown, `Window` pushdown, `Float` pushdown, and Postgres index-preserving queries (`CAST`/`COLLATE` only when needed); replace the $O(N^2)$ + $2N$-round-trip upsert cliff with Postgres `COPY FROM STDIN` staging + composite keys + `db.transaction`; stream Parquet row-groups with 8-byte footer seek, `Arc`-share columns across `select`/`drop`, add Top-N bounded heaps, fix $O(N^2)$ `Rank`, and add disk spill for >RAM sorts/joins/aggs.

### Breakthrough 8 — Zero-Server Interactive HTML5 Data Apps, Composable Differential Privacy & Iron-Clad Language Core

1. **Zero-CDN Interactive HTML5 Data Apps (`Report`):** Preserve exact builder call order (`add_heading`, `add_markdown`, `add_kpi_row`, `add_tabs`, `add_chart`, `add_table`, `add_profile`, `add_callout`) and embed ~6 KB of zero-dependency inline CSS/JS for client-side table search, sorting, pagination, CSV export, interactive SVG crosshairs/series toggles, dark/light theme + `@media print`, and the clickable **Verified by Dana** privacy padlock drawer.
2. **First Language with Native Composable Differential Privacy + `l`-Diversity:** Add optional `l_diversity:` on `suppress_small_cells` and zero-crate **`dp_summarize(epsilon:, delta:, bounds: ...)`** tracked against a project `privacy.ledger` budget — closing differencing and homogeneity attacks cleanly in the type system without Python/Spark DP frameworks.
3. **Lean Core IR v0.2 + Complete Language & Interactive REPL:**
   - Extend `formal/DanaCore/` (Lean Core IR v0.2) to cover `suppress_small_cells`, `coarsen`, `shuffle`, `dedupe_by`, `count_if`, `LocalHttpAllow`, `LocalSocketAllow`, `WritePrivate`, `WriteTableUpsert`, and full `dana.policy` — and surface honest formal coverage status in `dana check` & `--attest`.
   - Fill empty stdlib shells (`Math.*`, `Text.*`, `Date.*`, `Timestamp.*`, `List.*`, `Map.*`), add zero-crate linear-time NFA regex (ReDoS-proof), JSON extraction inside pipelines, `asof_join` / range joins / `left_join_many` / `full_join` / `unnest` / `string_agg` / `arg_min` / `arg_max`, row-polymorphic reusable pipeline functions, typed lambdas & real `case` exhaustiveness, Stats Phase 2 (multiple/logistic regression, CIs, ANOVA, non-parametric tests, A/B power, bootstrapping, cohort helpers), and a readline-grade `dana repl` (arrows, history, Tab `.col` completion, Ctrl-C, cached bindings instead of $O(N^2)$ replay).

---

## Part 3 — Phased Dana Implementation Waves (Input to `/plan`)

| Wave | Theme | Scope & Key Deliverables | Exit Gate / Acceptance Signal |
| --- | --- | --- | --- |
| **Wave 0** *(Immediate Trust Lock)* | **Security, Privacy, Pushdown & Doc Integrity** | Fail closed on missing `Secret` (+ minimum length & key version prefix); fix `suppress_small_cells` `row_tags` bypass & general tag clearing; close `dana.policy` public-sink bypass & enable ancestor discovery; lock down `RawReadDB` read-only + `dry-run` + `schema.lock`; stop stripping `pii_hint` in `untyped` REPL/kernel; wire `Declassify.approve` audit logs; fix `kernel` `modb`/`export` policy checks; fix `case`/`is`/`check_row_expr`/module isolation bugs; fix `ExecPlan::Join` filter pushdown, `Sum`/`Mean`/`Stddev`/`Variance` SQL pushdown, and Postgres `COPY` bulk upserts + $O(N^2)$ `seen` / `Rank`; sync `AGENTS.md`, `README.md`, `ROADMAP.md`, `Makefile`, and `docs/reference/README.md` contradictions | 0 privacy red-team regressions; new security tests for every P0 fix; 10x+ Postgres upsert speedup; `make check-all` + `make test-v07` green |
| **Wave 1** *(10-Second Viral Love)* | **Instant Delight + AI Firewall + Interactive Reports** | `dana peek` TUI explorer + auto-PII + Eject Button; `dana q` zero-boilerplate CLI pipes + multi-file globs/Hive + stdin + direct SQLite; `dana diff` (key + KS/histogram statistical + privacy regression diff); `dana mcp` built-in privacy-firewall MCP server; ordered interactive zero-CDN HTML5 `Report` apps (search, sort, dark/print mode, interactive SVG crosshairs); non-blocking interruptible `dana kernel` + SSE + dirty DAG caching; readline `dana repl` with incremental variable cache; `dana check --db` + recursive `expand_dana_paths` + `--json` parity | 10-second onboarding from fresh binary to query/TUI/graduate; blind MCP privacy-firewall red-team (`0` leaks); HTML/SVG visual QA pass |
| **Wave 2** *(Category-Defining Moats)* | **Only-Dana Magic** | `dana twin` (aggregate-only multi-table FK-coherent Gaussian-copula synthetic twins + zero-real-data receipt); `dana run --attest` + `dana verify` (Ed25519/in-toto receipts in Parquet metadata, HTML padlock, sidecars, `require attestation`); `dana trace` + `--why-dropped` + `--blame-null` + AST-hashed `--watch`; zero-crate `dana lsp` (live schema hover, SQL pushdown & `[pii]` gutter badges, quick-fixes, CodeLens) + `dana lineage` + `dana index --json` + optional `@key`/`has_many`/`belongs_to` | Verifiable round-trip attestation; `dana twin` structural/FK/distribution parity with 0 real PII records; sub-50ms `--watch` incremental re-eval & LSP latency |
| **Wave 3** *(1.0 Iron Core)* | **Scale, Complete Language & Lean Core IR v0.2** | True streaming Parquet (8-byte footer seek, min/max row-group pruning, projection pushdown, `DELTA_*`/`BYTE_STREAM_SPLIT`/nested types, quarantine) + zero-crate `S3Allow` HTTP `Range:` Parquet + Self-Healing Quarantine (`bad.summary()`, `bad.to_triage_html()`); full SQL pushdown (`Float`, checked math, `Window`, order-insensitive optimizations, Postgres binary wire decode, SQLite WAL); disk-spilling external sort/join/agg + `Arc<Column>` zero-copy; `db.transaction` + composite keys + `INSERT`/`UPDATE`/`DELETE`/`MERGE`; complete `Math`/`Text`/`Date`/`List`/`Map` stdlib + NFA regex + JSON-in-pipelines + `asof_join`/range joins/`unnest`/`string_agg`/`arg_min`/`ROLLUP` + row-polymorphic pipeline fns + Stats Phase 2; `dp_summarize` + `l_diversity` + `privacy.ledger`; **Lean Core IR v0.2** proofs | 100M-row / multi-GB out-of-core execution within bounded RAM; `make formal` proving v0.2 Core IR with 0 `sorry`; refreshed benchmarks & v1.0 AI learnability gate |

### Open Design Decisions to Confirm During `/plan`

1. **Wave 0 Breaking-Behavior Checks:** Confirm strict fail-closed error behavior for missing `Secret` env vars and ancestor `dana.policy` discovery (whether any existing examples/tests rely on implicit fallback).
2. **Crypto & Signing Dependencies vs. Zero-Crate Policy:** Confirm pure-Rust Ed25519 (Curve25519 in-tree zero-crate ~400 LOC) vs. OpenSSL EVP signing via `src/ffi/tls.rs` for `--attest` / `dana verify`.
3. **Interactive Terminal Control (`dana peek` & `dana repl`):** Decide whether minimal raw-mode `termios` handling sits cleanly isolated inside `src/ffi/` (audited shim) or alongside terminal capability detection without external crates.
4. **Row Polymorphism & Semantic Schema Syntax:** Lock exact Dana surface syntax for reusable pipeline transforms (`Table(... with col: Ty)`) and Malloy-style `@key` / `has_many` / `belongs_to` schema relationships so Bison IELR(1) stays at `%expect 0` conflicts.

---

## Part 4 — "Rising Tide Raises All Ships": Cross-Ecosystem Elevation Plan

> To be planned and executed in coordination right after Dana's `/plan` so every sibling tool rises to the same category-defining standard via shared contracts rather than isolated silos.

### Ecosystem Elevation Matrix

| Project | Current Link to Dana | "Rising Tide" GOAT Upgrades Unlocked by Dana Waves 0–3 |
| --- | --- | --- |
| **DanaBook** + **`arvo-dana`** | Built on `dana kernel` (`src/kernel/`) + Arvo + MoDB + React 19 | **Non-blocking SSE Kernel:** Drop global mutex blocking; add `POST /v1/interrupt`, AST content-hash dirty tracking, SSE stdout/progress streams, and full DAG integration for both Postgres and SQLite SQL cells.<br>**Pipeline X-Ray & Blame UI:** Render `dana trace` stage-by-stage waterfalls (`Δ Rows`, `⚡ SQL` vs `⚙ VM`, `[pii]` -> `✓ PUBLIC`) and clickable `--why-dropped` / `--blame-null` inspector drawers right inside notebooks.<br>**`dana diff` over MoDB Speculative `World`s:** When an AI agent mutates data or code in a Speculative `World`, `WorldDiffDrawer` displays key-matched value diffs, KS/histogram drift, and privacy-regression warnings side-by-side.<br>**1-Click "Fork Safe Twin" (`dana twin`):** Share a realistic, privacy-clean `.danabook` + local twin DB bundle with a teammate or coding agent.<br>**Verified Padlock + Unified MCP:** Exported notebooks/reports embed `--attest` cryptographic badges; `danabook mcp` and `dana mcp` share identical privacy-firewall tool contracts. |
| **Keel Data Stack** (`maskkeel`, `datakeel`, `driftkeel`, LightGBM/TreeSHAP) | Paired via `scripts/keel-qa/` (`make keel-qa`) for contracts, drift, PII scan & ML scoring | **Shared Content-Based PII Taxonomy (`maskkeel` ↔ `dana`):** Unify regex/checksum/entropy rules (SSN, Luhn CC, emails, phones, MRNs, student IDs) so `dana infer-schema`, `dana peek`, `dana scan-pii`, and `maskkeel` agree 100% on content classification.<br>**Bidirectional ODCS Contracts (`datakeel` ↔ Dana `schema`):** Compile ODCS data contracts straight into typed Dana `schema` + `dana.policy` ceilings (and emit ODCS YAML from Dana schemas + `@key`/`has_many`), enforcing contracts at compile time and ingestion.<br>**Shared Drift & Diff Engine (`driftkeel` ↔ `dana diff`):** Share KS, PSI, Chi-square, and histogram drift math/JSON outputs so PR data diffs (`dana diff`) and production lake monitoring (`driftkeel`) share one source of truth.<br>**Attested ML Scoring & Safe Twins:** Dana exports carry `--attest` receipts consumed by Keel LightGBM/TreeSHAP pipelines; `dana twin` generates synthetic feature sets so ML calibration and Shapley checks run safely offline. |
| **Mo**, **MoDB**, **Arvo**, **Mosh** & **MoBrowse** | Core runtime, CoW B+Tree + `_modb_audit` ledger, web stack, AI coding agent & visual QA | **MoDB Native HTAP & Audit Bridge:** `dana schema-sync --modb` preserves MoDB sensitivity tags; `dana run --attest` logs verifiable execution/declassification receipts straight into MoDB's unbroken `_modb_audit` hash chain; `dana` natively writes speculative `World` outputs and reads incremental `feeds.mo` watermarks.<br>**Mosh Compiler-Exact Data Intelligence:** `dana lsp` + `dana index --json` feed Mosh's Recon graph and Adaptive Language Uniform with zero-LLM table schemas, `[pii]`/`[ferpa]` tag flow, SQL pushdown boundaries, and `dana twin` safe local test fixtures.<br>**Arvo RBAC → `dana.policy` + Interactive UI:** Arvo user clearances compile directly to `dana.policy` + `--allow-export` ceilings; Dana emits declarative JSON specs or zero-CDN interactive HTML5 widgets seamlessly.<br>**MoBrowse Visual Verification (`Mobrowse.Arvo`):** Automatically visual-diff Dana's upgraded interactive HTML5 reports, SVG charts, and DanaBook X-Ray/World-diff drawers in `mo test` across desktop/mobile viewports and light/dark themes. |

### 5 Shared Cross-Ecosystem Contracts to Lock Before Building

1. **Unified Sensitivity & Policy Contract (`dana.policy` v2 ↔ MoDB ↔ Arvo RBAC ↔ Keel):** Standard tag vocabulary (`[pii]`, `[ferpa]`, `[health]`, `[financial]`, `[secret]`, custom tags), `min_group_size`, `forbid raw_sql|local_http|local_socket|manual_declassify`, and `require attestation` enforced identically at CLI, `dana kernel`, `dana mcp`, and Arvo routes.
2. **Cryptographic Receipt Contract (`.dana-receipt.json` ↔ Parquet metadata ↔ `_modb_audit`):** Versioned Ed25519-signed / in-toto-compatible JSON envelope binding artifact SHA-256, source & `vendor.lock` hashes, `dana.policy` hash, Lean formal coverage tier, declassification summary, and input lineage snapshots.
3. **Synthetic Twin Manifest Contract (`dana twin` ↔ DanaBook ↔ Mosh ↔ Keel):** Standard SQLite/Parquet twin bundle + privacy-budget & copula-fidelity report proving zero raw sensitive records entered the fixture.
4. **Content-Based PII Classifier Contract (`maskkeel` ↔ `dana`):** Deterministic rule + confidence spec for header & value scanning so `dana infer-schema`, `dana peek`, `untyped.*`, and `maskkeel` emit consistent `[pii]`/`[ferpa]`/`[health]`/`[financial]` classifications.
5. **Privacy-Firewall MCP Tool Contract (`dana mcp` ↔ `danabook mcp` ↔ `mosh`):** Shared tool names, capability redaction guarantees, bounded slice pagination, `explain`/`trace`, and `dry-run` response schemas across CLI and studio MCP servers.
