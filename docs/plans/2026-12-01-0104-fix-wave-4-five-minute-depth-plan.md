---
title: Wave 4 Five-Minute Depth - Plan
type: fix
date: 2026-12-01
artifact_contract: ce-unified-plan/v1
product_contract_source: ce-plan-bootstrap
execution: code
---

# Wave 4 Five-Minute Depth - Plan

## Goal Capsule

- **Objective:** A person or agent who points Dana at a real file gets correct, fast answers in the first five minutes. The commands they try first finish on a 1 GB CSV, a small program with tagged columns runs, a mistake produces an error that points at their own text, and no command returns a wrong answer with exit code 0.
- **Means:** Fix the fifteen filed defects (#2–#12, #14–#17). Two root causes cover most of them: move instant mode onto the columnar readers (KTD6–KTD11), and make the surface checker and the Core verifier agree or say plainly that they do not (KTD1–KTD5). The rest are separate fixes: output formatting and first-touch arguments (KTD12, KTD13), graduated scripts (KTD14), the twin (KTD15–KTD17, KTD19) and the exit code of `main` (KTD18).
- **Authority:** `AGENTS.md` non-negotiable rules, then `docs/CHARTER.md`, `docs/reference/README.md`, `docs/design/privacy.md`, `docs/design/core-ir.md`, then this plan. Issue bodies are the source for repro cases.
- **Stop and report when:**
  - a fix needs a change under `formal/` or to a Lean theorem statement;
  - a fix needs an external crate, or `unsafe` outside `src/ffi/`;
  - the columnar loader cannot match the v0.7.3 loader on a class of files (R10), or a privacy probe that must fail starts passing;
  - a Success Criteria threshold is missed after the planned work. Report the measured numbers; do not loosen the threshold.
- **Execution profile:** one pull request from a new branch off `main`, one commit per unit, 22 units in dependency order. Each commit leaves `make oracle` green.
- **Who finishes:** the implementing agent builds and verifies every unit and opens the pull request. Robert reviews and merges. The `v1.0` hold is unchanged.

---

## Product Contract

### Summary

Wave 4 adds no headline feature. It fixes the defects a new user hits in the first five minutes, found by using the v0.7.3 release binary on ordinary files. The only new surface is what those defects ask for: tier reporting (R1), table methods at the end of an instant pipeline (R14) and a second source for `dana q` (R15). Instant mode (`peek`, `q`, `diff`, `trace`, `twin`, MCP) moves onto the columnar readers the typed path already uses. The checker rejects mismatched comparisons that today return wrong rows. A basic program with a `[pii]` column runs, and `dana check` says whether a program is inside the Lean-verified subset. The wave exits on a fresh-user script that runs against a generated 1 GB CSV.

### Problem Frame

Dogfooding v0.7.3 on 2026-12-01 produced eleven filed defects (`docs/design/goat-gap-audit.md`, Part 1). Planning research found four more (#14–#17). Most of them come from two root causes.

**Instant mode does not use the engine.** `load_instant_source` in `src/formats/glob.rs` infers types from every row, keeps every cell as a `String`, parses every cell again into a boxed `Val`, and `dana q` then copies the table three more times before the VM converts it to columns. On a 95 MB, 3,000,000-row CSV (8 cores, 31 GB):

| Command | Wall | Peak memory |
| --- | --- | --- |
| `dana q big.csv "rows.count()"` | 11.48 s | 5.54 GB |
| `dana peek big.csv` (load and one render) | 6.37 s | 2.42 GB |
| typed module: `files.read_csv("big.csv", as: Big)` then `rows.count()` | 0.84 s | 171 MB |
| `dana infer-schema big.csv` (10,000-row sample) | 0.02 s | 8.5 MB |

A 1 GB file would need about 25 GB for `peek` alone.

**The surface checker and the Core verifier disagree, and the user cannot see which one checked their program.** `dana run --emit-core` reports all 13 example programs as outside Core IR v0.1, so no shipped example is Lean-verified today. The Core verifier runs only on very small programs, and on those it rejects things the surface checker accepts:

- A CSV read of a schema with one `[pii]` column, followed by a public aggregate, fails with `E0301 ... jump to '__cont_6' from pc exceeding joinPc` (#3). The Core `case` rule taints everything after the branch with the tags of the payload's columns. The surface rule, `docs/design/privacy.md`, and the Lean world model all use the value's own label. Adding one string interpolation moves the program outside Core and it runs.
- `where(.placed_at > "2026-06-01")` on a `Timestamp` column fails with `E0301` inside the subset. Outside the subset it runs and keeps a January row (#5). `where(.id == "1")` on an `Int` column silently matches nothing.
- `group_by` leaves key columns unmarked, so a grouped table fails Core validation whenever it crosses a function boundary. `dana trace` puts every stage in its own function (#4).

Three defects return a wrong result with no error: the mismatched comparison (#5), a `main` that returns `Error(...)` and exits 0 (#14), and `dana q --format csv` writing `date(20090)` and `float64(4654311885213007872)` into exported files (#15).

### Key Decisions

- KD1. **Fix first, features second.** (session-settled: user-approved — chosen over starting grain types and receipts for numbers first: first-use defects would undercut any headline feature.) Governs R1–R26.
- KD2. **The wave exits on a fresh-user script against a 1 GB CSV.** (session-settled: user-approved — chosen over closing issues on unit tests alone: the defects were found by using the tool, so the gate uses the tool the same way.) Governs R26.

### Requirements

**Checker and verifier agree**

- R1. `dana check`, `dana explain`, `dana run --json` and attestation receipts state whether a program is inside the Lean-verified Core subset, and name the first construct that puts it outside.
- R2. A program that reads a schema with tagged columns through `try` or `case` and writes only untagged output compiles and runs on the VM and the oracle (#3).
- R3. A flow through a tagged discriminant stays rejected: branching on a value whose own label is tagged, or on a count, emptiness test or lookup derived from tagged rows, cannot reach an unauthorised sink.
- R4. Comparison, equality and boolean operators reject mismatched operand types at check time, with a span and a hint that names the correct literal form (#5).
- R5. A grouped table is valid as a function result, and `dana trace` reports the same rows per stage as `dana q` on `group_by |> summarize` (#4).
- R6. An internal Core IR error (`E0301`) names the function, points at its source span, and says it is a compiler defect.
- R7. Unknown column, grouping column and verb errors suggest the nearest valid name; a single-quoted string gets a hint; the join key-collision error names the colliding key and the fix (#8, #12).
- R8. Diagnostics from `dana q`, `dana trace` and MCP queries point at the user's pipeline text, never at generated wrapper lines (#8).

**Instant mode runs on the columnar engine**

- R9. Instant mode loads single-file CSV, TSV and Parquet sources, including stdin and compressed files, through the columnar readers (#2).
- R10. The columnar load returns the same column names, types, nullability, sensitivity tags and cell values as the v0.7.3 loader for every file in the parity corpus.
- R11. No instant command builds a row-oriented copy of a loaded source: `q`, `peek`, `diff`, `trace`, `twin`, and the MCP tools.
- R12. A pipeline whose first row-changing stage is `limit(n)` reads only the rows it needs from a CSV or Parquet source.

**First touch**

- R13. `dana q FILE` previews the file, `dana q` with no source on a terminal prints usage instead of waiting on stdin, and `dana FILE` opens `peek` (#7).
- R14. Table methods such as `count()`, `profile()` and `sum(.x)` work as the last `|>` stage of an instant pipeline (#7).
- R15. `dana q` accepts additional named sources so a pipeline can join two files (#7).
- R16. Every CLI renderer and exporter writes dates and timestamps as ISO 8601 and floats as decimal numbers (#10, #15).
- R17. `dana peek` sorting and `dana diff --key` ordering follow column types, and `diff --key` reports duplicate keys instead of merging them (#11).
- R18. A `main` that returns `Error(e)` exits non-zero and writes `e` to stderr on both engines (#14).
- R19. A graduated script reads the source by the path the user typed, prints the query's result, reports a failed read, and carries an example that runs the pipeline on synthetic rows. This holds for `dana q --graduate`, peek eject, REPL `:graduate` and MCP `graduate_script` (#9).
- R20. Graduation refuses, naming the headers, when the source has a header that had to be renamed (#16).

**Twin**

- R21. A SQLite twin reads back with the source's column types and nullability (#6).
- R22. An untagged text column whose values are all rarer than `min_group_size` keeps its format instead of collapsing to one placeholder, and a unique column stays unique at any row count (#6, #17).
- R23. A child column that a foreign key determines, and that mirrors a parent column, carries the parent's synthetic value (#6).
- R24. The twin releases no value derived from a tagged column, releases a text format only when at least `min_group_size` rows share it, and sets its manifest claim about sensitive records from a check that runs during synthesis (#17).

**Wave gate**

- R25. Each of #2–#12 and #14–#17 closes with a regression test that reproduces the filed case. Two filed cases are deferred and move to follow-up issues before their parent closes: the typed read of a header such as `Order ID` (#16), and unique integer measures becoming `1..N` (#17 item 3).
- R26. A fresh-user script runs the instant commands on a generated 1 GB CSV and meets the Success Criteria.

### Success Criteria

Measured by the gate script (U21) on the reference machine, with the release binary.

- SC1. `dana q FILE "|> group_by(.k) |> summarize(n: count())"` on the 1 GB CSV uses at most 1.5 times the wall time and 1.5 times the peak memory of the same pipeline in a typed module.
- SC2. `dana q FILE "|> limit(10)"` on the 1 GB CSV exits early: its wall time does not grow with file size.
- SC3. `dana peek`, `dana diff`, `dana trace` and `dana twin` complete on the 1 GB CSV.
- SC4. No command in the script reports `E0301`.
- SC5. `dana check` states the verification tier for each program in the script.

The numeric bounds for SC2 and SC3 are planning assumptions; see Assumptions.

### Acceptance Examples

- AE1. **Covers R2, R3.**
  - **Given** the #3 repro: schema `Orders` with `email: Text [pii]`, `(orders, _bad) = try files.read_csv(...)`, then `group_by(.region) |> summarize(rev: sum(.amount_cents))` and `console.print_table`.
  - **When** it runs on the VM and on `--oracle`.
  - **Then** both print East 150 and West 250 and exit 0, and `dana check --json` reports `surface-checked` with a reason that names the branch on a value carrying tagged columns.
  - **And** a variant that prints `hits.count()` after `where(.ssn == "...")` still fails with `E0202`.
- AE2. **Covers R4.** `where(.placed_at > "2026-06-01")` on a `Timestamp` column fails at check time with `E0201` on the operator and a hint showing `2026-06-01T00:00:00Z`, both in a module and through `dana q`.
- AE3. **Covers R10.** A CSV column that holds integers for 10,000 rows and `1.5` at row 50,000 loads as `Decimal` with every row present, as the v0.7.3 loader returns it.
- AE4. **Covers R10.** A column with no leading zero in the first 10,000 rows and `00501` at row 20,000 loads as `Text`, and row 1 holds the text `10001`, not the integer.
- AE5. **Covers R12.** `dana q FILE "|> select(.a) |> limit(5)"` returns the same cell values as the first five rows of a full load; a column that widens after the sample is shown with its sample type. `"|> where(.a > 1) |> limit(5)"` and `"|> derive(h: .a / 2) |> limit(5)"` are not capped and return what a full evaluation returns.
- AE6. **Covers R20.** `dana q hdr.csv "|> limit(1)" --graduate` on a file with header `Order ID` writes no script, exits non-zero, and names `Order ID` in the message.
- AE7. **Covers R22, R24.** A `zip` column with 769 distinct five-digit values in 800 rows yields twin values that are five digits and not constant. A format shared by three rows never appears in the twin.

### Scope Boundaries

**Not in this wave**

- Grain types, receipts for numbers and `metric` declarations (Wave 5).
- Windows builds, an editor grammar, SQL input for `dana q`.
- Cause summaries in `dana diff`.
- Any change under `formal/`.

**Considered and not built**

- Downgrading every Core rejection to `surface-checked`. It would hide real checker defects such as #5. KTD1 downgrades one recorded case only.
- A row cap on `dana peek`. A full columnar load fits the memory bound. Revisit if first-screen time on 1 GB is judged too slow.
- A notice when the loader widens a column after the sample. The result equals today's types; the notice would be noise.
- An `--inherit` flag for twin dependent columns. Detection covers the filed case.
- Noise on the "this column depends on the foreign key" fact under `--epsilon`. It is one structural bit; the contract documents it.
- A flag that makes `E0301` non-fatal.
- A second source for MCP `query_dana`. The filed defect is the CLI.
- Memory assertions inside `cargo test`. The gate script measures memory.
- Running the gate's twin step with `--rows`. A new user types the default command, so synthesis is bounded instead (KTD19).
- Early exit for `derive |> limit`. A capped read takes its types from the sample, and `derive` can compute a different number from a different type (KTD11).

### Deferred to Follow-Up Work

- Columnar loaders for globs, `--union-by-name`, Hive partitions, JSONL, XLSX and database tables. In Wave 4 these keep their row loaders and convert once at the boundary.
- A header alias for typed readers, so a typed module can read `Order ID` (#16).
- Core IR v0.2: a `case` rule on the value's own label, with an audit of every `Result` and `Option` producer, and wider operator coverage, so real programs land inside the verified subset.
- Fixing the `joinPc` proposal heuristic (`exprQuickTags`) in Lean and Rust. It changes the message only.
- Twin fan-out distributions and parent-to-child row ratios; unique integer measures becoming `1..N` (#17 item 3).
- Collapsing the remaining duplicate display formatters in `src/runtime/exec.rs`, `src/vm/ops/sort_win.rs`, `src/viz/mod.rs` and `src/kernel/protocol.rs`.

### Sources

Verified directly on 2026-12-01 with `target/release/dana` (v0.7.3):

- `dana run --emit-core` on all 13 files under `examples/` and `examples/wts/` prints `program uses Phase 2/3 runtime extensions outside Core IR v0.1`.
- `main` returning `Error("boom")` exits 0 with no output.
- `dana q fl.csv "|> limit(2)" --format csv` writes `float64(...)` and `date(...)`.
- The comparison program in the comment on #5 prints `a=2 b=0 all=2` on the VM and the oracle.
- `dana q orders_min.csv "|> group_by(.region)"` fails with `E0301`.
- A typed `read_csv` of a file with header `Order ID` fails with ``missing required CSV column `order_id` ``.
- The surface checker rejects printing `hits.count()`, and printing a literal under `if hits.count() > 0` or `if hits.empty?`, after `where` on a `[pii]` column (`E0202`).
- `build_twin_manifest_json` writes `zero_real_sensitive_records` as a literal `true`; `ColMarginal::Temporal` stores exact min and max.
- `dana twin` on a 200,000-row, five-column CSV peaks at 369 MB at its default row count and 187 MB with `--rows 1000`, about 0.9 KB for each generated row.
- `derive(h: .a / 2)` gives 2 for `a` = 5 on an `Int` column and 2.5 on a `Decimal` column.
- `|> filter(.a > 5)` reports `unknown table pipeline verb` with no hint.
- A schema with `email: Text [pii] where . != "alice@x.com"` lets a program print whether the bad-row table is empty, or whether a read with `on_bad_rows: :error` failed, on both engines (see Deferred / Open Questions).

From code reading and experiments by research agents, not re-run here:

- The Core-level experiment for #3: after correcting the `joinPc` bound by hand, `dana-oracle check` moves on to `Console.printTable unauthorized for table sensitivity tags`.
- `formal/DanaCore/Check.lean` has the same `case` rule and the same heuristic as `src/core/check.rs`. The Lean binary was not built or run.
- Load-time breakdown, the per-consumer row access listed in U9–U11, and the twin findings in #17 items 1–3.

---

## Planning Contract

### Key Technical Decisions

- KTD1. **A Core rejection downgrades to `surface-checked` only when it is a flow rejection in a function where the surface checker recorded a branch on a value whose payload tags exceed its own label.** The checker records this at `try` and `case`. A flow rejection is the jump-bound error or a sink-authorisation error. `CheckError` is a bare message today, so it gains an error kind and the function name. Every other Core rejection stays `E0301`, including a type or structural rejection in the same program and a flow rejection in a function with no recorded branch. Programs that pass Core today stay verified. The surface rule, the Core rule and the Lean theorems do not change. Rejected: changing the Lean `case` rule (needs re-proof and a producer audit; deferred), a different lowering of `try` (any `case` on the value taints its continuation), and fixing the `joinPc` heuristic alone (the program is still rejected at the print).
- KTD2. **`E0301` stays fatal and reads as a compiler defect report.** It names the function and carries the function span that Core metadata already holds.
- KTD3. **One source for the verification tier.** `LoweredProgram` carries the tier and the reason. `try_to_core_program` returns the first construct outside Core instead of `None`. `check`, `explain`, `run --json` and attestation `formal_tier` read the same field.
- KTD4. **Row expressions type-check comparison, equality and boolean operands by the rule the scalar path already applies; scalar `==` and `!=` gain the same check.** No new typing rule is invented. `Option(T)` against `T` follows the existing scalar coercion.
- KTD5. **Surface `group_by` marks key columns as group keys, matching Core's own `GroupBy` typing. `dana trace` re-applies a `group_by` stage in front of the stage that follows it.** A `group_by` stage reports its input's row count.
- KTD6. **One instant query wrapper** used by `dana q`, MCP and `dana trace`. It owns the generated module text, binds each source as `Val::Columnar`, rewrites a trailing table method, and maps diagnostic spans back to the user's text.
- KTD7. **`LoadedSource.table` is an `Arc<VmTable>` for every source kind.** Source kinds without a columnar reader convert once at the boundary.
- KTD8. **Columnar instant load = sample inference, one columnar read, at most one widen-and-reread.** Types come from the first 10,000 rows. Tags come from the first 2,048 values per column, as today. The first read checks every cell of every row and does not stop at a row's first misfit, unlike the typed reader's bad-row path. A cell that does not fit its column, or that the v0.7.3 classifier would type differently, adds its classification to that column's join; no row is copied. A column that is blank in the whole sample stays untyped until a value arrives, so a later value types it as the v0.7.3 loader would. If any column's join differs from its sample type, the first table is dropped, those columns widen, and the file is read once more. After the first such cell, the first read may stop building columns and only classify. The v0.7.3 row loader stays in the tree as the parity oracle.
- KTD9. **The CSV columnar reader maps columns by position for instant mode.** Sanitised names differ from raw headers, and raw headers can repeat.
- KTD10. **Consumers read cells through batch accessors and column iteration.** `peek`, `diff`, `trace` and `twin` do not call `to_table_val()` on a loaded source.
- KTD11. **Early exit is a row cap in the CSV and Parquet readers.** It applies when the lowered plan is source, then only `select`, `drop` or `rename`, then `limit(n)`, and the request is not a graduation. Types then come from the sample. These stages pass cells through unchanged, so the sample's types can change how a value is shown but never the value. `derive` is excluded: integer division on a column that later widens to `Decimal` gives a different number.
- KTD12. **Two formatters by purpose.** CLI display uses the REPL's `format_public_cell`. CLI exports use the typed writers' cell encoders. `render_public_val` does not change, because it mirrors `Eval.lean`.
- KTD13. **The second-source flag is `--with NAME=SOURCE`,** split at the first `=`. `--from` would clash with Hive paths such as `region=West/a.csv`.
- KTD14. **One graduate generator** replaces the three that exist. The script follows `examples/expenses.dana`: `main ... : Int`, a `case` on the read, a pure pipeline function with an `examples` block. The example is a snapshot of the pipeline run on synthetic rows at graduation time.
- KTD15. **Twin SQLite tables declare `DATE`, `TIMESTAMP`, `BOOLEAN`, `DECIMAL_TEXT` and `NOT NULL`.** Storage stays as it is. `map_sqlite_declared_type` does not change.
- KTD16. **Twin text format marginal.** For an untagged text column that would otherwise become the placeholder, the profile keeps character-class templates shared by at least `min_group_size` rows, and a literal character only where every value has it. Template weights take noise under `--epsilon`. A unique column generates distinct values.
- KTD17. **Twin foreign keys sample a parent row, not a parent value.** A child column with the same name as a parent column inherits the parent's synthetic value when the distinct `(key, column)` pairs equal the distinct keys and at least 99% of joined rows match, compared on hashes.
- KTD18. **`main` returning `Error(e)` exits with code 1 and writes `e` to stderr** through the public renderer, so a tagged value prints redacted.
- KTD19. **Twin synthesis keeps no generated table in memory.** Rows are generated in 2,048-row chunks and written as they are produced: CSV and SQLite through their writers, Parquet as columns through the columnar writer. Only parent columns that a foreign key or a dependent column reads are kept. The result reports table names and row counts, and tests read the artifact back. Rejected: running the gate's twin step with `--rows`, because the default command would still exhaust memory on a 1 GB source.

### High-Level Technical Design

How a program gets its verification tier (KTD1–KTD3):

```mermaid
flowchart TB
  S[Surface check] -->|rejects| D1[Located diagnostic]
  S -->|accepts| C{Converts to Core IR v0.1?}
  C -->|no| T1[surface-checked: first construct outside Core]
  C -->|yes| V{Core verifier}
  V -->|passes| T2[core-v0.1-lean-verified]
  V -->|rejects| F{Flow rejection in a function with a recorded tagged-payload branch?}
  F -->|yes| T3[surface-checked: Core taints code after the branch]
  F -->|no| E[E0301: compiler defect, function span]
```

How instant mode loads a source (KTD7–KTD11):

```mermaid
flowchart TB
  A[Source spec] --> K{Kind}
  K -->|CSV, TSV, Parquet, stdin| I[Infer from first 10,000 rows; tags from first 2,048 values]
  K -->|glob, Hive, JSONL, XLSX, database| R[v0.7.3 row loader] --> X[Convert once]
  I --> L{Plan starts with limit and not graduating?}
  L -->|yes| P[Columnar read with row cap]
  L -->|no| Q[Full columnar read, positional columns]
  Q --> M{Cells that did not fit?}
  M -->|no| O[LoadedSource: Arc of VmTable]
  M -->|yes| W[Widen columns by type join] --> Q2[Read once more] --> O
  P --> O
  X --> O
  O --> U[q, MCP, peek, diff, trace, twin read columns]
```

Unit order:

```mermaid
flowchart TB
  U1 --> U2
  U6 --> U7
  U7 --> U9
  U8 --> U9
  U7 --> U10
  U8 --> U10
  U4 --> U11
  U7 --> U11
  U7 --> U12
  U6 --> U14
  U14 --> U16
  U15 --> U16
  U7 --> U18
  U18 --> U22
  U22 --> U19
  U22 --> U20
  U2 --> U21
  U12 --> U21
  U16 --> U21
  U20 --> U21
```

### Assumptions

These are planning bets that the requester has not confirmed.

- The four defects found during planning (#14–#17) are in Wave 4, except the header alias in #16 and item 3 of #17.
- SC2's bound: the 1 GB run takes at most twice as long as the same command on a 10 MB file with the same columns.
- SC3's bound: each of `peek`, `diff`, `trace` and `twin` completes with peak memory at most three times that of a typed read of the same input. Wall time is recorded with no threshold, because no typed equivalent exists to compare against.
- `dana peek` loads the whole file through the columnar reader, with no row cap.
- A `limit`-headed instant query takes column types from the first 10,000 rows.
- Trailing table methods are an instant-mode convenience. Modules keep method syntax, and graduated scripts emit it.
- `dana diff --key` with duplicate keys is an error that reports the count.
- `dana check` prints one tier line per file on success in human mode.
- The version stays v0.7.3, as it did for Waves 0–3.
- The reference machine is the 8-core, 31 GB Linux host used for the measurements above.

### Deferred to Implementation

- The module that holds the shared wrapper. `src/vm/instant.rs` is the proposal, because `cli`, `mcp` and `vm::trace` can all depend on it.
- Whether the graduated pipeline function needs a declared result schema for its `examples` block.
- The exact misfit rules the columnar reader needs to match the v0.7.3 classifier. The parity corpus decides.
- Whether `render_csv_cell` already quotes commas in the twin CSV writer (U19 checks first).
- Whether a glob source can graduate to one typed read. If it cannot, graduation refuses it as it refuses stdin (U16).

### Risks and Dependencies

| Risk | Mitigation |
| --- | --- |
| Sample inference changes which columns are tagged, so a sensitive column prints unredacted. | The scan stays on the first 2,048 values. U7 compares tags from both loaders over the `tests/wave1_pii_infer.rs` fixtures. |
| The columnar reader accepts a cell the v0.7.3 loader types differently, and a value changes silently (AE4). | KTD8 misfit rule and the parity corpus in U7. |
| Tighter operand checks reject programs that compiled before. | U3 runs the 13 examples, the learnability reference solutions and the reference snippets. A program this rejects was returning wrong rows. |
| Marking group keys changes `TableTy` equality somewhere else. | `make test-diff` and `tests/examples_e2e.rs` in U4. |
| KTD1 leaves tagged-CSV programs guarded by the surface checker alone, as all 13 examples already are. The surface rule treats the outcome of a read as public (see Deferred / Open Questions). | Probes in `tests/hardening_soak_privacy.rs` (U2); the tier is visible (R1); Core v0.2 is listed as follow-up. |
| Twin profiling on 1 GB exceeds the assumed memory bound, because the correlation step keeps one number per row for each numeric column. | The gate reports the figure. If it misses, estimate the correlation from a fixed-size row sample above a row threshold, which leaves small fixtures unchanged. |
| A real file with one late odd cell takes two passes, so it loads about twice as slowly as the clean gate file. | The gate also times a file with one widening cell and reports it (U21). |
| A 1 GB CSV on stdin is held twice, as raw bytes and as columns, so that it can be read again. | No Success Criterion covers stdin. Spooling to a private temporary file is the upgrade if it matters. |
| The text format marginal releases format information derived from real values. | Untagged columns only, `min_group_size` threshold, unanimous literals, documented contract, tests in U19. |
| A `dana check` success line breaks a harness that expects silence. | U1 greps `tests/`, the learnability harness and the keel QA suite for assertions on `check` output before adding the line. |
| One large pull request. | One commit per unit, each leaving `make oracle` green. |

### System-Wide Impact

- **Shared surfaces:** MCP (`query_dana`, `graduate_script`, `inspect_schema`, `profile`), REPL (`:graduate`), attestation (`formal_tier`) and LSP diagnostics all read code this wave changes.
- **Reference:** `docs/reference/README.md` changes in U1, U3, U12–U15 and U19. It is embedded in `dana guide` and gates `make grammar` and `make learnability`.
- **Privacy:** no new sink. Every migrated consumer keeps a redaction test.
- **Engine parity:** U3 and U4 change the surface checker, so both engines see the same programs. U15 changes both runners.
- **Formal core:** untouched.

---

## Implementation Units

| U-ID | Title | Key files | Depends on |
| --- | --- | --- | --- |
| U1 | Report the verification tier | `src/runtime/ir.rs`, `src/lower/mod.rs`, `src/core/check.rs`, `src/cli/mod.rs` | — |
| U2 | Downgrade only the tagged-payload branch | `src/check/types.rs`, `src/lower/mod.rs` | U1 |
| U3 | Type-check comparison, equality and boolean operands | `src/check/types.rs` | — |
| U4 | Grouped tables across function boundaries | `src/check/types.rs`, `src/vm/trace.rs` | — |
| U5 | Suggestions and clearer messages | `src/check/types.rs`, `src/syntax/lexer.rs` | — |
| U6 | One instant query wrapper | `src/vm/instant.rs`, `src/cli/query.rs`, `src/mcp/mod.rs`, `src/vm/trace.rs` | — |
| U7 | Columnar instant loader | `src/formats/glob.rs`, `src/formats/infer.rs`, `src/formats/csv.rs`, `src/formats/parquet.rs` | U6 |
| U8 | Display and export formatting | `src/cli/query.rs`, `src/cli/peek.rs`, `src/cli/diff.rs`, `src/mcp/mod.rs`, `src/vm/trace.rs` | — |
| U9 | Row-free `peek` | `src/cli/peek.rs` | U7, U8 |
| U10 | Row-free `diff` with typed key order | `src/cli/diff.rs` | U7, U8 |
| U11 | Row-free `trace` | `src/vm/trace.rs` | U4, U6, U7 |
| U12 | Early exit for `limit` | `src/formats/csv.rs`, `src/formats/parquet.rs`, `src/cli/query.rs` | U6, U7 |
| U13 | First-touch arguments | `src/cli/query.rs`, `src/cli/mod.rs` | — |
| U14 | Table methods and a second source | `src/vm/instant.rs`, `src/cli/query.rs` | U6 |
| U15 | `main` returning `Error` fails the run | `src/runtime/exec.rs`, `src/cli/mod.rs` | — |
| U16 | Graduated scripts that run and test themselves | `src/cli/graduate.rs`, `src/formats/fake.rs` | U6, U14, U15 |
| U17 | SQLite twins keep column types | `src/formats/twin.rs` | — |
| U18 | Row-free twin profiling with exact uniqueness | `src/formats/twin.rs` | U7 |
| U22 | Twin synthesis in bounded memory | `src/formats/twin.rs`, `src/cli/twin.rs` | U18 |
| U19 | Text format marginal and the twin privacy contract | `src/formats/twin.rs`, `docs/design/privacy.md` | U22 |
| U20 | Parent values for dependent child columns | `src/formats/twin.rs` | U22 |
| U21 | Wave gate and documents | `Makefile`, `benchmarks/wave4_gate.py`, `docs/` | all |

U22 was added after review and keeps its number; it runs between U18 and U19.

### U1. Report the verification tier

- **Goal:** A user or agent can see whether a program is inside the Lean-verified subset, and why not.
- **Requirements:** R1, R6.
- **Dependencies:** none.
- **Files:** `src/runtime/ir.rs`, `src/lower/mod.rs`, `src/core/check.rs` (`CheckError`), `src/cli/mod.rs`, `src/attest/mod.rs`, `docs/reference/README.md`, `tests/wave4_checker.rs`.
- **Approach:**
  1. `try_to_core_program` returns the Core program or a short name for the first construct outside Core, such as string interpolation, a `for` loop, or `read_csv` with `on_bad_rows:`.
  2. `LoweredProgram` exposes the tier and the reason (KTD3). Attestation reads it instead of recomputing.
  3. `dana check` prints one tier line per file on success and adds `formal_tier` and `outside_core_reason` to `--json`. `dana explain` prints the tier in its header. `dana run --json` adds `formal_tier`.
  4. `CheckError` gains the name of the function it was raised in and an error kind: flow (the jump-bound error and the sink-authorisation errors) or other. `E0301` is rebuilt per KTD2 from the function name.
- **Execution note:** Before adding the success line, search `tests/`, the learnability harness and the keel QA suite for assertions that `dana check` prints nothing.
- **Patterns to follow:** `formal_tier` in `src/attest/mod.rs`; `emit_run_result_json` in `src/cli/mod.rs`.
- **Test scenarios:**
  - A program with a literal `console.print`, `where` and `select` reports `core-v0.1-lean-verified` in `check --json`.
  - The same program with one string interpolation reports `surface-checked` and a reason that mentions interpolation.
  - Each of the 13 example programs reports a tier and a non-empty reason.
  - A checked program whose lowered function signature is altered in the test so that Core rejects it yields `E0301` with the function name in the message and a span.
  - The tier in an attestation receipt equals the tier in `check --json` for the same program.
- **Verification:** `dana check --json` on any example prints a tier and a reason.

### U2. Downgrade only the tagged-payload branch

- **Goal:** The #3 program runs, and flows through a tagged discriminant stay rejected.
- **Requirements:** R2, R3.
- **Dependencies:** U1.
- **Files:** `src/check/types.rs` (the `try` and `case` rules), `src/check/mod.rs`, `src/lower/mod.rs`, `docs/design/core-ir.md`, `docs/design/privacy.md`, `tests/wave4_checker.rs`, `tests/hardening_soak_privacy.rs`.
- **Approach:**
  1. At `try` and `case`, the checker records when the scrutinee's payload tags are not a subset of its own label.
  2. `lower_program` applies KTD1: on a flow rejection raised in a function that holds such a record, it returns the program as `surface-checked` with the reason. Any other rejection stays `E0301`.
  3. The two design documents state both rules and name the gap, with the Core v0.2 follow-up. They do not call the Core rule wrong: it also covers the outcome of a read, which the surface rule treats as public (see Deferred / Open Questions).
- **Patterns to follow:** `compile_source` then both runners in `tests/v073_dx.rs`; `assert_compile_rejected` in `tests/hardening_soak_privacy.rs`.
- **Test scenarios:**
  - Covers AE1. The #3 repro compiles, lowers and runs on both engines with equal output, and reports `surface-checked` with the branch reason.
  - The same program without `[pii]` still reports `core-v0.1-lean-verified`.
  - Every existing test that asserts `verified_core.is_some()` still passes unchanged.
  - A program with a tagged `try` read whose lowered function signature is altered in the test, so that Core rejects it on a type error, still yields `E0301` and not `surface-checked`.
  - A program with no recorded branch whose lowered sink loses its authorisation in the test still yields `E0301`.
  - The explicit `case files.read_csv(...)` form from `examples/expenses.dana`, with a tagged schema and an untagged aggregate printed, runs.
  - `try secret` on `secret: Result(Int, Text) [pii]` followed by a print stays rejected with `E0202`.
  - Printing `hits.count()`, or printing a literal under `if hits.count() > 0` or `if hits.empty?`, after `where` on a tagged column stays rejected with `E0202`.
  - Printing `bad.raw_value` from the quarantine table of a tagged schema stays rejected.
- **Verification:** The #3 repro prints its table on both engines, and `make fuzz-soak` passes.

### U3. Type-check comparison, equality and boolean operands

- **Goal:** A mismatched comparison is a check-time error with the fix in the hint, not a wrong answer.
- **Requirements:** R4.
- **Dependencies:** none.
- **Files:** `src/check/types.rs` (`check_row_expr`, scalar equality, the `console.print_table` argument), `docs/reference/README.md`, `tests/wave4_checker.rs`.
- **Approach:**
  1. Apply KTD4 after the existing `Option` coercions in row expressions.
  2. Hints show types and the user's own literal, never a cell value. Text against `Timestamp` suggests `2026-06-01T00:00:00Z`. Text against `Date` suggests `2026-06-01`. `Date` against `Timestamp` suggests `.date_in_tz(tz)`. Text against `Int` suggests removing the quotes.
  3. `console.print_table` rejects an argument that is not a table.
- **Patterns to follow:** the scalar comparison check that raises "incompatible operand types for comparison" in `src/check/types.rs`; `expect_diag` in `tests/wave0_security_pushdown.rs`.
- **Test scenarios:**
  - Covers AE2. `Timestamp > Text`, `Timestamp > Date`, `Int == Text` and `.id and true` each raise `E0201` on the operator with the expected hint, in a module and through `dana q`.
  - `.placed_at > 2026-06-01T00:00:00Z` and `.placed_at.date_in_tz("UTC") > 2026-06-01` compile and return one row from the two-row fixture on both engines.
  - The program in the comment on #5, which printed `a=2 b=0`, no longer compiles.
  - Scalar `1 == "a"` raises `E0201`.
  - An `Option(Int)` column compared with an `Int` literal follows the scalar rule and never reaches `E0301`.
  - `console.print_table((a, b))` raises `E0201`.
  - The 13 examples, the learnability reference solutions and the reference snippets still check.
- **Verification:** The #5 repro reports a located error, and the corpus passes.

### U4. Grouped tables across function boundaries

- **Goal:** `group_by` works wherever a function boundary falls, including inside `dana trace`.
- **Requirements:** R5.
- **Dependencies:** none.
- **Files:** `src/check/types.rs` (`group_by` typing), `src/vm/trace.rs`, `tests/wave2_trace.rs`, `tests/wave4_checker.rs`.
- **Approach:**
  1. Apply KTD5 in the surface `group_by` rule.
  2. In the trace stage runner, a `group_by` stage reports its input's row count, and its text is placed in front of the next stage's expression.
  3. A failing stage names its stage number.
- **Patterns to follow:** Core `GroupBy` typing in `src/core/check.rs`; `trace_pipeline_with_cache` calls in `tests/wave2_trace.rs`.
- **Test scenarios:**
  - `dana q orders_min.csv "|> group_by(.region)"` runs without `E0301`.
  - A function that returns a grouped table, summarised by its caller, compiles and gives equal output on both engines.
  - `dana trace` on `group_by(.region) |> summarize(rev: sum(.amount_cents))` reports two rows at stage 2, East 150 and West 250, matching `dana q`.
  - A trace whose last stage is `group_by` completes.
  - A stage with an unknown column reports the stage number.
- **Verification:** The #4 repro prints per-stage counts, and `make test-diff` passes.

### U5. Suggestions and clearer messages

- **Goal:** A typo gets the nearest valid name, and two confusing messages say what is wrong.
- **Requirements:** R7.
- **Dependencies:** none.
- **Files:** `src/base/suggest.rs` (new, standard library only), `src/check/types.rs`, `src/syntax/lexer.rs`, `tests/wave4_checker.rs`.
- **Approach:**
  1. One edit-distance helper returns the nearest candidate within a small distance.
  2. Call it at the unknown-column sites (row expressions, verb arguments, grouping columns, join keys) and at the unknown-verb site. Candidates are column names and verb names only.
  3. The unknown-verb error points at the verb, not the whole chain, and maps common foreign verbs: `filter` to `where`, `mutate` to `derive`, `order_by` and `arrange` to `sort`, `head` and `take` to `limit`, `agg` and `aggregate` to `summarize`.
  4. The lexer's unexpected-character error for `'` adds "text literals use double quotes".
  5. When a join collision name is a key of a `left.x == right.x` pair, the message says the key is on both sides and offers `on: .x` or `suffixes:`.
- **Patterns to follow:** `.with_hint` uses in `src/check/types.rs`; the per-verb hint table at the unknown-verb site.
- **Test scenarios:**
  - `.amout` on a table with `amount` suggests `.amount`.
  - `.zzz` gets no suggestion.
  - `|> sumarize(...)` suggests `summarize`, and the caret sits under the verb only.
  - `|> filter(.a > 1)` suggests `where`.
  - `where(.region == 'East')` carries the double-quote hint.
  - `join_many(r, on: left.id == right.id)` without `suffixes:` gives the new message.
  - A suggestion for a table with a tagged column lists the column name and no cell value.
- **Verification:** The #8 and #12 repros show the new text.

### U6. One instant query wrapper

- **Goal:** `dana q`, MCP and `dana trace` build their generated module in one place, hand the VM columns, and report errors in the user's text.
- **Requirements:** R8, R11.
- **Dependencies:** none.
- **Files:** `src/vm/instant.rs` (new), `src/cli/query.rs`, `src/mcp/mod.rs`, `src/vm/trace.rs`, `tests/wave4_instant_columnar.rs`, `tests/wave1_instant_mode.rs`, `tests/wave1_mcp_privacy.rs`.
- **Approach:**
  1. Move wrapper generation into one function that returns the module text and the byte range of the user's pipeline (KTD6).
  2. Bind each source as `Val::Columnar`. Until U7 lands, the wrapper converts the row load once at this boundary.
  3. Before rendering, move each diagnostic span that falls inside the pipeline range onto a source file that holds the user's text. A span in generated lines keeps its message and drops its snippet.
  4. Delete the three copies in `query.rs`, `build_query_module` and the trace stage builder.
- **Patterns to follow:** the `untyped.read_*` binding in `src/kernel/dag.rs`.
- **Test scenarios:**
  - `dana q l.csv '|> where(.idd > 1)'` reports line 1 and a column inside the user's text, shows that text in the snippet, and mentions neither `__query_entry` nor `<dana-q>`.
  - The same error through MCP `query_dana` and through `dana trace` points at the user's text.
  - A two-line pipeline reports line 2 for an error on its second line.
  - A tagged column still prints `[REDACTED:pii]` through `dana q` and MCP.
  - Results of the existing instant-mode tests are unchanged.
- **Verification:** `make test-wave1` passes with the three copies removed.

### U7. Columnar instant loader

- **Goal:** Single-file CSV, TSV and Parquet sources load through the columnar readers with the same result as the v0.7.3 loader.
- **Requirements:** R9, R10.
- **Dependencies:** U6.
- **Files:** `src/formats/glob.rs`, `src/formats/infer.rs`, `src/formats/csv.rs`, `src/formats/parquet.rs`, call sites in `src/cli/`, `src/mcp/mod.rs`, `src/vm/trace.rs` and `src/formats/twin.rs`, `tests/wave4_instant_columnar.rs`, `tests/wave1_instant_mode.rs`, `tests/wave2_trace.rs`, `tests/wave2_twin.rs`.
- **Approach:**
  1. Change `LoadedSource.table` per KTD7. Consumers that still need rows convert at their own call site for now; U9, U10, U11 and U18 remove those conversions.
  2. Load CSV, TSV and stdin per KTD8 and KTD9. Short rows are padded with empty cells, as the row loader does. Stdin is buffered so it can be read twice. A compressed file is decoded by the existing readers and opened again for the second read.
  3. Load Parquet from the footer schema by raw column name, then rename to the sanitised names.
  4. Where the two loaders differ because the row loader is wrong, such as text stored in a typed column after a parse failure, fix the row loader and keep the test.
- **Execution note:** Write the parity corpus first, against the v0.7.3 loader alone, then make the columnar loader pass it.
- **Patterns to follow:** the typed `read_csv` call into `read_csv_stream_to_vm_table_with_options` in `src/runtime/exec.rs`; `infer_schema_from_reader` and `to_tagged_table_ty` in `src/formats/infer.rs`; `read_parquet_bytes_to_vm_table`.
- **Test scenarios:** each parity case compares names, types, nullability, tags and values from both loaders.
  - A clean file with Int, Decimal, Float, Text, Date, Timestamp and Bool columns.
  - Covers AE3. An integer column with `1.5` after the sample.
  - Covers AE4. A leading-zero value after the sample.
  - A date column with a non-date at row 12,000 becomes `Text`.
  - An empty cell first seen after row 10,000 makes the column nullable.
  - A column that is blank for the first 10,000 rows and holds integers from row 12,000 loads as nullable `Int`.
  - One row after the sample with misfits in two different columns widens both columns in a single second read.
  - A short row and a row with extra fields.
  - Duplicate headers, and headers that need renaming such as `Order ID`.
  - A quoted field with an embedded newline; a TSV file; a `.gz` file; the same bytes on stdin.
  - A decimal beyond the 128-bit range.
  - A file with fewer rows than the sample; a header-only file; an empty file gives today's error message.
  - Every fixture in `tests/wave1_pii_infer.rs` gets identical tags from both loaders.
  - An email column prints `[REDACTED:pii]` through `dana q` after the columnar load.
  - Parquet fixtures from the Phase 4 tests give equal names and types through both readers.
- **Verification:** The parity suite passes, and `dana q big.csv "rows.count()"` is within reach of the typed path on the 95 MB file. Record both numbers in the pull request.

### U8. Display and export formatting

- **Goal:** Dates, timestamps and floats read the same everywhere, and exported files hold real values.
- **Requirements:** R16.
- **Dependencies:** none.
- **Files:** `src/cli/query.rs` (`cell_to_plain_str`, `val_to_json`), `src/cli/peek.rs` (`format_cell_short`), `src/cli/diff.rs` (`cell_plain`), `src/mcp/mod.rs` (its own `val_to_json`), `src/vm/trace.rs` (`count_matching_rows`), `tests/wave4_first_touch.rs`, `tests/wave1_mcp_privacy.rs`.
- **Approach:** Apply KTD12. The three display helpers call `format_public_cell`. `--format csv`, `jsonl` and `json` use the cell encoders the typed `write_csv` and `write_jsonl` use. MCP drops its copy of `val_to_json` and uses the same JSON encoder. `dana trace --why-dropped col=value` compares the value with the display form of each cell. The source fingerprint in `src/vm/trace.rs` is a hash input, not output, and does not change.
- **Patterns to follow:** `format_public_cell` in `src/repl/mod.rs`; `render_csv_cell` in `src/formats/csv.rs`.
- **Test scenarios:**
  - `dana q fl.csv --format csv`, written to a file and passed to `dana infer-schema`, yields `p: Float` and `d: Date`.
  - `--format jsonl` writes `"d":"2025-01-02"` and a JSON number for `p`.
  - A headless `peek` render and a `diff` sample-change line show `2025-01-02`, not `date(20090)`.
  - A timestamp column renders with its zone in all three commands.
  - MCP `query_dana` returns `2025-01-02` for a date cell and a JSON number for a float cell.
  - `dana trace --why-dropped d=2025-01-02` finds the row whose date cell holds that day.
  - A tagged column still prints `[REDACTED:pii]` in every format.
  - A cell that starts with `=` is neutralised in CSV output exactly as before the change.
- **Verification:** The #10 and #15 repros show ISO dates and decimal floats.

### U9. Row-free `peek`

- **Goal:** `dana peek` opens a large file without building rows.
- **Requirements:** R11, R17.
- **Dependencies:** U7, U8.
- **Files:** `src/cli/peek.rs`, `src/vm/ops/mod.rs` (only if an accessor is missing), `tests/wave1_instant_mode.rs`, `tests/wave4_instant_columnar.rs`.
- **Approach:** Apply KTD10. Filter, sort and group views keep a list of row positions and read cells through batch accessors. The profile panel uses `profile_vm_table`. Sorting compares with `val_cmp`.
- **Execution note:** Capture the current screens for the existing keystroke scripts before changing data access, and keep them equal except for the cells U8 changes.
- **Patterns to follow:** `collect_rows_limited` in `src/vm/ops/mod.rs`; the keystroke-driven tests around `run_peek_with_io`.
- **Test scenarios:**
  - The existing keystroke scripts produce the same screens before and after.
  - Sorting an `Int` column orders 2, 10, 100; sorting a `Date` column is chronological.
  - Filter, group, jump-to-last-row and the profile panel show the same values as before on the fixtures.
  - Tagged cells stay redacted in the table, in group keys and in the filter view.
- **Verification:** `src/cli/peek.rs` no longer converts the source to rows.

### U10. Row-free `diff` with typed key order

- **Goal:** `dana diff` compares large files from columns, lists keys in type order, and refuses a key that is not unique.
- **Requirements:** R11, R17.
- **Dependencies:** U7, U8.
- **Files:** `src/cli/diff.rs`, `tests/wave1_instant_mode.rs`, `tests/wave4_instant_columnar.rs`.
- **Approach:**
  1. Distribution statistics read each column directly.
  2. The key diff maps each key to a row position, compares rows through batch accessors, and orders its output with `val_cmp` on the key cells.
  3. A duplicate key on either side is an error that reports the side and the count, with no key values.
- **Patterns to follow:** `diff_datasets` and `render_dataset_diff` calls in `tests/wave1_instant_mode.rs`.
- **Test scenarios:**
  - Keys 2, 10 and 100 are listed in numeric order.
  - `Date` keys are listed chronologically and shown as ISO dates.
  - A duplicate key in the second file gives an error with the count, a non-zero exit and no partial key diff.
  - An `Int` key on one side and a `Decimal` key on the other still match by value.
  - KS and PSI figures equal their pre-change values on the existing fixtures.
  - A tagged key column shows redacted keys.
- **Verification:** The #11 repro lists keys in numeric order.

### U11. Row-free `trace`

- **Goal:** `dana trace` keeps each stage's output as columns.
- **Requirements:** R11.
- **Dependencies:** U4, U6, U7.
- **Files:** `src/vm/trace.rs`, `src/cli/trace.rs`, `tests/wave2_trace.rs`.
- **Approach:** The stage cache holds `Arc<VmTable>`. Row counts come from `total_rows`. The dropped-row explanation runs each predicate through the VM. Null blame reads column values. The source fingerprint reads the first 64 rows with `collect_rows_limited`.
- **Patterns to follow:** existing assertions on `stages`, `why_dropped` and `null_blame` in `tests/wave2_trace.rs`.
- **Test scenarios:**
  - Existing trace assertions pass unchanged.
  - For a `where`, `derive`, `summarize` pipeline, each stage's row count equals `dana q` on the same prefix.
  - A repeated prefix still hits the stage cache.
  - No tagged value appears in `why_dropped` or `null_blame` output.
- **Verification:** `src/vm/trace.rs` no longer converts a stage table to rows.

### U12. Early exit for `limit`

- **Goal:** Looking at the first rows of a large file costs the same as looking at the first rows of a small one.
- **Requirements:** R12.
- **Dependencies:** U6, U7.
- **Files:** `src/formats/csv.rs`, `src/formats/parquet.rs`, `src/formats/glob.rs` (`InstantLoadOpts`), `src/cli/query.rs`, `src/mcp/mod.rs`, `docs/reference/README.md`, `tests/wave4_instant_columnar.rs`.
- **Approach:**
  1. Add a row cap to the CSV read loop and the Parquet row-group loop.
  2. Compile the wrapper against the sample schema and apply KTD11 to decide whether to cap.
  3. On a full load that widened a column, compile again against the final schema.
  4. The reference states where a `limit`-headed query's types come from.
- **Patterns to follow:** the `limit` fast path on a `Val::Columnar` source in `src/vm/exec.rs`.
- **Test scenarios:**
  - Covers AE5. A capped `select |> limit(5)` equals the first five rows of a full load; `where |> limit(5)` is not capped and equals full evaluation.
  - `sort(.a) |> limit(5)` is not capped.
  - `derive(h: .a / 2) |> limit(5)` on the AE3 file is not capped and returns 2.5 for `a` = 5.
  - `limit(0)` and a limit larger than the file.
  - A reader that fails when read past a fixed offset still succeeds for `limit(10)`, which shows the read stopped.
  - A file with a type change at row 50,000 returns its first ten rows with the sample's column type.
  - `--graduate` on a `limit` query emits the full-file schema.
  - A multi-row-group Parquet file returns the correct first rows under a cap.
- **Verification:** SC2 in the gate script.

### U13. First-touch arguments

- **Goal:** The three things a new user types first do something sensible.
- **Requirements:** R13.
- **Dependencies:** none.
- **Files:** `src/cli/query.rs` (`cmd_query`), `src/cli/mod.rs` (unknown-command branch), `docs/reference/README.md`, `tests/wave4_first_touch.rs`.
- **Approach:**
  1. One positional argument that is an existing path, a glob or a `path::table` spec is the source, with an empty pipeline.
  2. No source and a terminal on stdin prints usage and exits 2.
  3. An unknown command word that is an existing path, glob or `path::table` spec opens `peek`.
- **Patterns to follow:** subprocess tests in `tests/wave1_cli_parity.rs`; `is_stdin_tty` in `src/ffi/tty.rs`; `split_db_table_spec` and `has_glob_meta` in `src/formats/glob.rs`.
- **Test scenarios:**
  - `dana q orders.csv` with stdin closed prints a preview and exits 0.
  - `dana q "|> limit(1)"` with CSV piped on stdin still works.
  - The argument-mapping function, given "stdin is a terminal" and no source, returns the usage outcome.
  - `dana orders.csv` prints the peek render and exits 0.
  - `dana chekc` with no such file prints the unknown-command usage and exits 2.
  - A file named `check` in the working directory does not shadow the `check` command.
- **Verification:** The #7 repro commands return without waiting.

### U14. Table methods and a second source

- **Goal:** `|> count()` works at the end of an instant pipeline, and one command can join two files.
- **Requirements:** R14, R15.
- **Dependencies:** U6.
- **Files:** `src/vm/instant.rs`, `src/cli/query.rs`, `docs/reference/README.md`, `tests/wave4_first_touch.rs`.
- **Approach:**
  1. When the last stage is a table method or property the checker already names in its hints, the wrapper calls it on the parenthesised pipeline.
  2. `--with NAME=SOURCE` (KTD13) loads another source and adds a parameter of that name to the generated function. Schema names are made unique, and custom tag declarations are merged.
- **Patterns to follow:** `split_pipeline_stages` in `src/vm/trace.rs`; parameter binding by name in `eval_exec_entry_with_engine`.
- **Test scenarios:**
  - `dana q l.csv "|> where(.id > 1) |> count()"` prints 2.
  - `|> profile()` and `|> sum(.amount)` print their results.
  - `|> count() |> limit(1)` keeps the existing checker hint.
  - A text literal that contains `|>` is not split.
  - `dana q orders.csv --with customers=customers.csv "|> join_many_to_one(customers, on: .customer_id) |> limit(3)"` returns joined columns.
  - A `--with` name of `rows` or a keyword is an error.
  - Two sources with the same file stem get distinct schema names.
  - A tagged column from the second source prints redacted.
  - `--with x=dir/region=West/a.csv` uses everything after the first `=` as the source.
- **Verification:** The #7 method and join cases run.

### U15. `main` returning `Error` fails the run

- **Goal:** A failed pipeline cannot look like a success.
- **Requirements:** R18.
- **Dependencies:** none.
- **Files:** `src/runtime/exec.rs` (the `run_exec_program` family), `src/vm/exec.rs`, `src/cli/mod.rs`, `docs/reference/README.md`, `tests/wave4_first_touch.rs`.
- **Approach:** Apply KTD18 in the place both runners map `main`'s result to an exit code. `Ok(n)` exits with `n`. `dana run --json` reports `ok: false`.
- **Patterns to follow:** `assert_both_engines_pass` in `tests/v073_dx.rs`.
- **Test scenarios:**
  - The #14 module exits 1 and writes `boom` to stderr on both engines; `--json` reports `ok: false` and `exit_code: 1`.
  - `Ok(3)` exits 3; a `main ... : Int` module is unchanged.
  - `try files.read_csv("missing.csv", as: S)` in `main` exits 1 and names the read error.
  - An `Error` built from a tagged value is rejected at check time or printed redacted, never printed raw.
  - The 13 examples keep their exit codes.
- **Verification:** The #14 repro exits non-zero with its message.

### U16. Graduated scripts that run and test themselves

- **Goal:** Graduation produces a script a user would keep.
- **Requirements:** R19, R20.
- **Dependencies:** U6, U14, U15.
- **Files:** `src/cli/graduate.rs` (new), `src/cli/query.rs`, `src/cli/peek.rs`, `src/repl/cache.rs`, `src/mcp/mod.rs`, `src/formats/fake.rs`, `tests/wave1_instant_mode.rs`, `tests/wave4_first_touch.rs`.
- **Approach:**
  1. One generator (KTD14) takes the sources as typed, their inferred schemas and the pipeline in canonical Dana.
  2. If any header was renamed during inference, it refuses and names the original headers. It also refuses a Postgres source, because the script would hold the connection URI and a URI can hold a password; the message points to `db.table` with `--db` and shows the URI with credentials redacted. Today's generators write that URI into the script. Stdin has no path to write and is refused too.
  3. It generates five synthetic rows per source. Untagged low-cardinality text columns draw from the inferred distinct values so that filters match; tagged columns stay synthetic.
  4. It runs the pipeline on those rows and writes input and expected output as table literals in the `examples` block.
  5. Delete `generate_graduated_query_script`, `generate_ejected_script` and `render_graduated_script`.
- **Patterns to follow:** `examples/expenses.dana`; `generate_fake_table` and `write_fake_rows` in `src/formats/fake.rs`; `check_and_test_graduated_script` in `tests/wave1_instant_mode.rs`.
- **Test scenarios:**
  - Graduating `group_by(.region) |> summarize(rev: sum(.amount_cents))` on `orders.csv` gives a script that is already formatted, checks, passes `dana test` on both engines, and prints the same table as the `dana q` command.
  - The script contains no `1 + 1 == 2` and no absolute path, and contains the path as typed.
  - Run where the file is missing, the script exits non-zero and names the file.
  - No value from a tagged source column appears in the script.
  - A `where(.region == "East")` query gets a non-empty example output.
  - A pipeline that ends in `|> count()` gets a scalar example in method form.
  - Covers AE6. A renamed header refuses, exits non-zero, writes nothing and names the header.
  - A Postgres source built in the test, with no server, is refused by the generator and by MCP `graduate_script`. No script is written, and the message holds neither the password nor the full URI.
  - A two-source query graduates with two reads.
  - Peek eject, REPL `:graduate` and MCP `graduate_script` each produce a script that passes the same check-and-test helper.
- **Verification:** The #9 repro's script runs and tests itself; the three old generators are gone.

### U17. SQLite twins keep column types

- **Goal:** A pipeline that type-checks on the source type-checks on its SQLite twin.
- **Requirements:** R21.
- **Dependencies:** none.
- **Files:** `src/formats/twin.rs` (`write_twin_sqlite`), `tests/wave4_twin.rs`.
- **Approach:** Apply KTD15.
- **Patterns to follow:** `map_sqlite_declared_type` and `decode_sqlite_cell` in `src/db/sqlite.rs`, which already decode these declared types.
- **Test scenarios:**
  - A source with Date, Timestamp, Bool, Decimal, Int, Float, Text and nullable Text columns reads back from the SQLite twin with equal types and nullability.
  - `where(days_between(.signup_date, .signup_date) == 0)` runs on the source and on the twin.
  - `where(.amount_cents > 100)` runs on the twin.
- **Verification:** The #6 date and timestamp repro reads back typed values.

### U18. Row-free twin profiling with exact uniqueness

- **Goal:** `dana twin` profiles from columns, and a unique column stays unique at any size.
- **Requirements:** R11, R22.
- **Dependencies:** U7.
- **Files:** `src/formats/twin.rs` (`load_twin_sources`, `extract_table_profile`, `extract_fk_profile`), `tests/wave2_twin.rs`, `tests/wave4_twin.rs`.
- **Approach:**
  1. The profile reads one column at a time from the loaded table (KTD10).
  2. Uniqueness is an exact distinct count over value hashes for every column, and stops at the first duplicate. The 4,096-value cap is removed.
- **Execution note:** Record the profile for the existing fixture under a fixed seed before changing the loops, and keep it equal.
- **Patterns to follow:** the SHA-256 digests the profile already keeps for tagged columns.
- **Test scenarios:**
  - A 6,000-row source with a unique integer key gives a twin key with no duplicates at `--rows 1000` and at `--rows 6000`.
  - A column with 5,000 distinct values in 6,000 rows is not treated as unique.
  - A unique tagged column is detected as unique, and neither the profile nor the manifest holds a real value.
  - Null rates, quantiles and categorical weights for the existing fixture equal their pre-change values.
  - The existing correlation, foreign-key and leak assertions still pass.
- **Verification:** `src/formats/twin.rs` no longer converts a source to rows, and the #17 duplicate-key case passes.

### U22. Twin synthesis in bounded memory

- **Goal:** `dana twin` on a large source finishes at its default row count.
- **Requirements:** R26 (SC3).
- **Dependencies:** U18.
- **Files:** `src/formats/twin.rs` (`synthesize_twin`, `synthesize_single_table`, `write_twin_sqlite`, `render_table_csv_bytes`, `build_twin_manifest_json`, `TwinArtifactResult`), `src/cli/twin.rs`, `tests/wave2_twin.rs`, `tests/wave4_twin.rs`.
- **Approach:** Apply KTD19.
  1. `synthesize_single_table` produces 2,048-row chunks and draws random numbers in the order it does today.
  2. A CSV twin writes each chunk to a buffered file and feeds the same bytes to a running SHA-256. A SQLite twin inserts each chunk inside its one transaction, and the finished file is hashed in fixed-size reads. A Parquet twin appends each chunk to column builders and writes once through the columnar writer.
  3. Parent pools keep only the columns a foreign key references. Today every column of every table is copied.
  4. The manifest and `TwinArtifactResult` take table names and row counts. Tests that read generated rows read the artifact back.
- **Execution note:** Record the twin bytes of the existing fixtures under a fixed seed before changing the loop.
- **Patterns to follow:** the `Sha256` hasher in `src/formats/`; `write_parquet_vm_table_bytes` in `src/formats/parquet.rs`.
- **Test scenarios:**
  - For the existing fixtures and a fixed seed, CSV and Parquet twin bytes equal their pre-change bytes, and a SQLite twin reads back equal rows.
  - A 5,000-row twin, which spans three chunks, has the requested row count, and every child key exists in its parent.
  - The artifact hash in the manifest equals the SHA-256 of the written file, for each format.
  - The existing twin assertions pass against the artifact read back.
- **Verification:** `dana twin` on the 200,000-row file used for the 369 MB measurement peaks within 10% of the same command with `--rows 1000`. Record both numbers in the pull request.

### U19. Text format marginal and the twin privacy contract

- **Goal:** Coded text columns look like the source without releasing a real value, and the twin's privacy claims are checked and written down.
- **Requirements:** R22, R24.
- **Dependencies:** U22.
- **Files:** `src/formats/twin.rs`, `docs/reference/README.md`, `docs/design/privacy.md`, `tests/wave4_twin.rs`.
- **Approach:**
  1. Add the format marginal (KTD16) where the categorical path would emit the placeholder. With no template above the threshold, the placeholder remains.
  2. For a unique column, generated values are distinct; when a template has too few variable positions, the row number is appended.
  3. Under `--epsilon`, temporal min and max take the same noise as numeric quantiles.
  4. As each chunk is generated, compare each tagged column's synthetic values with the source's value hashes, regenerate any match, and set `zero_real_sensitive_records` from the result. The source hashes are kept as 64-bit prefixes in a sorted list, about 8 bytes for each source row; a false match only regenerates a value.
  5. Check whether the twin CSV writer quotes commas and neutralises formula cells; if not, route it through the shared CSV encoder.
  6. Document what the twin releases exactly, what `min_group_size` thresholds, and what `--epsilon` covers.
- **Patterns to follow:** the `Categorical` branch of `extract_table_profile`; `DeterministicRng` use in `synthesize_single_table`.
- **Test scenarios:**
  - Covers AE7. The `zip` column yields five-digit values that are not constant, and a CSV twin reads the column back as `Text`.
  - A unique key shaped like `C-0001` yields distinct values of the same shape, and the child table references more than one parent with full referential integrity.
  - A template shared by three rows does not appear in the twin, and no character unique to those rows appears as a literal.
  - A tagged text column keeps its existing generator, and its profile holds no template.
  - A free-text column where every value has a different shape falls back to the placeholder.
  - With `--epsilon 1.0`, the profile's temporal bounds differ from the true bounds.
  - A source whose tagged column already holds a value the generator would produce ends with no matching value in the twin, and the manifest claim is true.
  - A released value containing a comma, and one starting with `=`, are safe in a CSV twin.
  - The same seed gives identical twin bytes.
- **Verification:** The #6 `zip` repro and the #17 text-key repro pass; the reference has a twin contract section.

### U20. Parent values for dependent child columns

- **Goal:** A denormalised column agrees across tables in the twin.
- **Requirements:** R23.
- **Dependencies:** U22.
- **Files:** `src/formats/twin.rs` (`extract_fk_profile`, parent pools, child generation), `tests/wave4_twin.rs`.
- **Approach:** Apply KTD17. A parent pool holds, for each generated parent row, the key and the dependent columns, so both come from the same parent row.
- **Patterns to follow:** the foreign-key integrity assertions in `tests/wave2_twin.rs`.
- **Test scenarios:**
  - With `orders.email` determined by `customer_id` and equal to `customers.email` in the source, every twin order's email equals its parent's twin email.
  - `orders.region`, which the key does not determine, is generated independently.
  - A parent row with a null in the dependent column gives null in its children.
  - With an overlap rate below 1, rows with dangling keys get independent values.
  - A same-name column that matches the parent on fewer than 99% of joined rows is generated independently.
  - No real email appears in the output, and the same seed gives identical bytes.
- **Verification:** The #6 cross-table email repro joins on equal values.

### U21. Wave gate and documents

- **Goal:** The wave's exit is one command, and the documents say what is true.
- **Requirements:** R25, R26.
- **Dependencies:** U1–U20, U22.
- **Files:** `Makefile` (`test-wave4`, `gate-wave4`, and `test-wave4` added to `check-v10`), `benchmarks/wave4_gate.py`, `benchmarks/wave4_typed.dana`, `AGENTS.md`, `README.md`, `docs/ROADMAP.md`, `docs/design/goat-gap-audit.md`, `docs/reference/README.md`.
- **Approach:**
  1. The gate script generates the 1 GB and 10 MB CSVs, runs one command per filed issue plus the SC1–SC3 commands, measures wall time and peak memory of each child process, prints a table and exits non-zero on a miss. Every command runs as a new user would type it; the twin step uses its default row count. The script also runs the SC1 command on a copy of the 1 GB file with one widening cell after row 10,000, and reports its time and memory with no threshold.
  2. `AGENTS.md` gains the two make targets and one sentence on the verified subset's current reach.
  3. The roadmap and the gap audit record each issue's status and the measured gate numbers.
- **Patterns to follow:** `benchmarks/run_benchmarks.py`; the `test-wave3` target in the `Makefile`.
- **Test scenarios:** Test expectation: none -- the gate script is itself the check; its printed table is the evidence.
- **Verification:** `make gate-wave4` prints a pass for SC1–SC5 on the reference machine, and its output is in the pull request.

---

## Verification Contract

| Gate | Command | Applies to |
| --- | --- | --- |
| Wave tests | `make test-wave4` | every unit |
| Instant and twin regressions | `make test-wave1`, `make test-wave2` | U6–U12, U16–U20, U22 |
| Format, lints, docs, all tests | `make oracle` | every commit |
| Grammar and reference | `make grammar` | U1, U3, U12–U15, U19, U21 |
| Formal core unchanged | `make formal`, and `git diff --stat main -- formal/` is empty | the wave |
| Engine parity | `make test-diff` | U3, U4, U15 |
| Privacy red team | `make fuzz-soak` | U2, U7, U19 |
| Learnability | `make learnability` | U1, U3, U21 |
| Release gate | `make check-v10` | before merge |
| Performance gate | `make gate-wave4` | U21 |
| Coverage | `cargo llvm-cov --summary-only` on `main` and on the branch | the wave |

Where the new tests live, and what each seam catches:

| File | Seam | Catches | Misses |
| --- | --- | --- | --- |
| `tests/wave4_checker.rs` | library: parse, check, lower, run on both engines | checker and verifier disagreement, diagnostics text | CLI argument handling |
| `tests/wave4_instant_columnar.rs` | library: `load_instant_source`, the wrapper, `peek`, `diff`, `trace` entry points | loader parity, redaction, early exit | time and memory at scale |
| `tests/wave4_first_touch.rs` | subprocess: the `dana` binary | arguments, exit codes, stdout and stderr, exported bytes | terminal-only behaviour |
| `tests/wave4_twin.rs` | library plus a read-back through `load_instant_source` | type round trip, format marginal, privacy claims | statistical fidelity beyond the fixtures |
| `benchmarks/wave4_gate.py` | release binary on generated files | SC1–SC5 | correctness of individual cells |

---

## Definition of Done

- Each of #2–#12 and #14–#17 has a regression test named for its issue that fails on `main` and passes on the branch. The header alias from #16 and item 3 of #17 have their own follow-up issues.
- `make check-v10`, including `test-wave4`, passes. `make gate-wave4` passes SC1–SC5. Both outputs are in the pull request.
- `git diff --stat main -- formal/` is empty. `Cargo.toml` has no dependencies. Every module outside `src/ffi/` keeps `#![forbid(unsafe_code)]`.
- No call converts a loaded source to rows in `src/cli/`, `src/mcp/`, `src/vm/trace.rs` or `src/formats/twin.rs`.
- The three old graduate generators and the three wrapper copies are deleted, and no code from an abandoned attempt remains in the diff.
- `docs/reference/README.md`, `docs/ROADMAP.md`, `docs/design/goat-gap-audit.md`, `docs/design/privacy.md`, `docs/design/core-ir.md` and `AGENTS.md` match the code.
- Line coverage on the branch is reported next to coverage on `main`, and any drop is explained.
- Each unit's Verification line holds.

---

## Deferred / Open Questions

These are review items left for the author. They do not block implementation.

### From 2026-12-01 review

- **The outcome of a read reveals a tagged cell** — KTD1 (which Core rejections downgrade); R3 (flows through a tagged discriminant stay rejected) (P1, adversarial, confidence 75)

  A program can learn a yes-or-no fact about a tagged cell and print it. A schema constraint on a tagged column decides whether a row is quarantined, and the surface checker treats the bad-row count, and the failure of a read under `on_bad_rows: :error`, as public. On v0.7.3, a constraint `. != "alice@x.com"` on an `email [pii]` column makes a program print "alice present" or "alice absent" on both engines. `docs/design/privacy.md` section 5 lists a bad row's line, column and error kind as public, so this is the documented design, but a constraint is a predicate the author chooses. The Core verifier rejects such programs. KTD1 lets the few that are inside Core run, as every program outside Core already does. Decision needed: keep the outcome of a read public and say so in the privacy design, or give it the tags of the constrained column, which would also tag the row count of any table read through a tagged constraint. Not checked: whether a database read with tags pinned by `schema.lock` has the same channel. No issue is filed for this yet.

- **The gate holds 1.5 times the typed path for one command only** — Success Criteria (SC1, SC3) and Assumptions (P1, scope-guardian, confidence 75)

  The wave could pass its gate while `peek`, `diff`, `trace` or `twin` is still several times slower than a typed read. The approved gate said instant-mode wall time and peak memory stay within 1.5 times the typed path. The plan holds that bound for one `dana q` pipeline. For the other four commands it assumes peak memory at most three times a typed read and records wall time with no threshold, because none of them has a typed equivalent to compare against. Decision needed: accept the restated bounds, or set a bound for each of the four commands after the first measured run.

- **Four defects found during planning were added to the wave** — Assumptions; R18, R20, R22, R24 (P2, scope-guardian, confidence 75)

  The wave is larger than the scope that was agreed, which was issues #2–#12. The plan also fixes #14 (a failed `main` exits 0), #15 (raw dates and floats in exported files), the graduation refusal from #16, and the uniqueness and privacy items from #17. The twin privacy work is the largest part: format templates, noise on date bounds, and a check behind the manifest claim. If these are not wanted in this wave, U15, the refusal in U16, and steps 3 to 5 of U19 move to follow-up work.
