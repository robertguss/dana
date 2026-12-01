# Dana GOAT Gap Audit — First-Five-Minutes Depth & Tags That Carry Meaning

> **Status:** Gap audit and agreed sequencing, 2026-12-01 (post-Waves 0–3, `v0.7.3`, commit `ad30dd9`).
> **Parent context:** [GOAT Master Audit & Vision](goat-audit-and-vision.md), [Design Charter v1](../CHARTER.md), [Roadmap](../ROADMAP.md).
> **Scope:** (1) what broke when the release build was used as a first-time user; (2) the one idea that extends Dana's signature asset; (3) the full idea catalogue with evidence and prior art; (4) what not to build; (5) the sequence Robert and Claude agreed.

## Summary

The master audit named eight breakthroughs and Waves 0–3 shipped all of them. This audit used the result as a new user would and surveyed the 2025–2026 landscape. Two findings:

1. **The largest gap is depth, not a missing feature.** Several headline features fail in the first five minutes on ordinary data. Eleven defects are filed as [#2](https://github.com/robertguss/dana/issues/2)–[#12](https://github.com/robertguss/dana/issues/12).
2. **The largest opportunity is to extend the tag system from "who may see this" to "what this means".** Sensitivity is one dimension. Grain, units, trust, freshness and purpose are others, and each one turns a common silent wrong answer into a compile error.

**Decision (2026-12-01):** fix first, then ship grain types and receipts for numbers as the headline. See [Agreed sequence](#agreed-sequence).

## Part 1 — What broke in the first five minutes

Method: built `target/release/dana` from this branch, generated synthetic `orders` (5,000 rows), `items` and `customers` (800 rows) CSVs plus a 3M-row, 95 MB CSV, and ran the commands a new user would guess. Machine: x86_64 Linux, 8 cores, 31 GB. Each row below reproduces from a minimal case recorded in its issue.

| # | What was tried | What happened |
| --- | --- | --- |
| [#2](https://github.com/robertguss/dana/issues/2) | `dana q big.csv "\|> limit(1)"` on the 95 MB file | 12.9 s and 5.8 GB peak RSS. The same aggregate in a typed module runs in 1.4 s. |
| [#3](https://github.com/robertguss/dana/issues/3) | Read a CSV with a `[pii]` column via `try`, group on a public column, print the result | `error[E0301]: internal Core IR v0.1 verification failed: jump to '__cont_6' from pc exceeding joinPc`. Adding an unrelated interpolated `console.print` makes it run. |
| [#4](https://github.com/robertguss/dana/issues/4) | `dana trace` with `group_by \|> summarize` | Internal E0301 in `__trace_stage`. `dana q` runs the same pipeline. |
| [#5](https://github.com/robertguss/dana/issues/5) | `where(.placed_at > "2026-06-01")` | Internal E0301 with no location or hint. |
| [#6](https://github.com/robertguss/dana/issues/6) | `dana twin` on two related tables | Constant `synthetic_zip_value`, dates and timestamps read back as integers, per-customer values inconsistent across tables. |
| [#7](https://github.com/robertguss/dana/issues/7) | `dana q orders.csv`, `dana orders.csv`, `\|> count()`, joining a second file | Waits on stdin; unknown command plus full help; a hint `q` cannot follow; no way to name a second source. |
| [#8](https://github.com/robertguss/dana/issues/8) | Typo `.regoin`, single-quoted string | No nearest-match suggestion, no quote hint, positions refer to the generated wrapper. |
| [#9](https://github.com/robertguss/dana/issues/9) | `dana q --graduate` | Test is `assert 1 + 1 == 2`, input path is absolute, `main` prints only a row count. |
| [#10](https://github.com/robertguss/dana/issues/10) | `dana peek` on a file with dates | Shows `date(20352)` where `dana q` shows `2025-09-21`. |
| [#11](https://github.com/robertguss/dana/issues/11) | `dana diff --key .id` | Integer keys sorted as text (10, 100, 2). |
| [#12](https://github.com/robertguss/dana/issues/12) | `join_one(b, on: left.id == right.id)` | Error calls the key column "non-key". |

### Two root causes worth naming

- **The instant path does not use the engine.** `load_instant_source` ([`src/formats/glob.rs:263`](../../src/formats/glob.rs)) materialises a row-oriented `TableVal`. `peek`, `q`, `diff`, `trace`, `twin` and the MCP `query_dana` tool all read through it, so the benchmarked columnar reader is absent exactly where first impressions form. `limit(1)` reads the whole file.
- **The verified path and the unverified path disagree.** A program inside the Core IR subset is checked by the Core verifier; one outside it skips that check (`try_to_core_program` returns `None`, [`src/lower/mod.rs:29`](../../src/lower/mod.rs)). In [#3](https://github.com/robertguss/dana/issues/3) the verifier rejects a basic program and one line of string interpolation switches the check off. The master audit recorded the drift in section 1.2; this is its user-visible form.

### Two things that are gaps, not defects

- **Double counting compiles and runs.** `orders |> join_many(items, on: .order_id) |> group_by(.region) |> summarize(rev: sum(.amount_cents))` reports East as 409,874,753 against a true 162,006,936. Averaging the resulting averages is also accepted. Explicit cardinality verbs make the fan-out visible in the source; nothing stops the wrong sum.
- **`dana diff` reports rows, not causes.** After multiplying `amount_cents` by 100 on about 2% of rows, the diff lists 156 changed keys one at a time and a PSI of 0.162. It does not say "×100 on about 100 rows".

### Reach

- Release builds cover `x86_64-linux` and `aarch64-macos` only ([`.github/workflows/release.yml`](../../.github/workflows/release.yml)). There is no Windows build.
- The repository has no editor grammar or extension (no TextMate, tree-sitter or VS Code files), so `.dana` has no highlighting on GitHub or in editors despite `dana lsp`.
- The test files for the newest features are small: `wave2_trace.rs` 3.4 KB, `wave2_twin.rs` 7.4 KB, `wave3_dp.rs` 4.0 KB, `wave3_spill.rs` 4.8 KB.

Not exercised in this audit: `make check-all`, `dana lsp`, `dana kernel`, `--attest`/`dana verify`, S3, spill, and any comparison against DuckDB or Polars on this machine.

## Part 2 — Tags that carry meaning

Dana's distinguishing asset is a tag system that propagates through every expression, join and filter, with a formal core behind it. It tracks one dimension today. The same shape of check removes other leading causes of silently wrong results.

| Dimension | What becomes a compile error | Evidence |
| --- | --- | --- |
| **Grain and additivity** | Summing an order-level column after a line-item join; averaging averages | A November 2026 paper characterises fan-out as the classic text-to-SQL trap; in 14 public dbt projects the grain of 463 of 765 joins was unknown to a linter [1]. |
| **Units and currency** | Cents plus dollars, USD plus EUR, a silent ×100 | "Changes its scale from pence to pounds… every type check passes" [12]. |
| **Trust (integrity)** | Untrusted text reaching `raw_sql`, a URL, a file path, a spreadsheet formula cell, or an agent's context | Supabase MCP, ForcedLeak, EchoLeak and CellShock, all 2025 [7][8][9][10]. |
| **Freshness** | Publishing from stale or empty inputs | "Every measure we had asked 'did the job run?' None of them asked 'is the output right?'" [13]. |
| **Purpose** | Using data outside the purpose it was collected for | One multi-site study took 26 months to execute its data-use agreements [16]. |

### What this costs

- Sensitivity is a union lattice. Units need an algebra (equal on add and compare, compose on multiply and divide). Grain is a table-level key set, not a column tag. Each is new checker work.
- Integrity is the dual of confidentiality, so the non-interference argument carries over. Units and grain need their own theorems before the Lean core covers them.
- CSV formula sanitisation is already one instance of the trust dimension. Uniqueness propagation in the pushdown planner is already most of grain inference.

### Prior art

- **Grain:** GrainGuard statically lints SQL and dbt for fan-out [2]; Malloy and Looker correct it with symmetric aggregates [3]. All depend on grain being declared somewhere separate. Dana has `schema.lock` keys, cardinality verbs and `promise unique(...)` in the language.
- **Units:** F# has had units of measure since 2010 (from memory, not re-checked). FeatureQL, a feature-store language, checks units on columns at compile time [4]. No mainstream data tool does.
- **Trust:** CaMeL and FIDES apply information-flow labels to agent tool results [20][21]. Neither is a data engine.

## Part 3 — Idea catalogue

Effort is a rough guess: S is days, M is weeks, L is a wave.

### Tier A — only Dana is positioned to do these

| Idea | What it is | Why it lands | Prior art and limits | Effort |
| --- | --- | --- | --- | --- |
| **A1. Grain types** | The checker tracks the key of every intermediate table and the grain at which each measure is additive. A duplicate-sensitive aggregate over a fanned-out measure is an error with a fix-it. | Fan-out is the leading cause of confident wrong numbers from agents [1][5]. | Linters and semantic layers exist [2][3]; none is the engine's own type system. | L |
| **A2. Receipts for numbers** | `metric` declarations (named, versioned, grain-aware). `dana mcp` answers business questions only through metrics. Every number carries a receipt naming the metric hash, input snapshot and row counts, and `dana verify` can re-run it. | 74% of surveyed business users had shipped a decision on a wrong AI number [5]; agents "manufactured" definitions [6]. Builds on `--attest` and `dana mcp`. | MetricFlow, Cube, Malloy and the OSI spec define metrics; none issues a verifiable receipt. Import and export OSI for interop. | L |
| **A3. Injection-proof agent access** | An `[untrusted]` tag on external free text. It cannot reach interpreting sinks, and MCP returns it as handles or bounded types, never raw. Truncated results always state exact totals. | Four public exploit demonstrations in 2025 [7][8][9][10]. | CaMeL and FIDES in research [20][21]. | M |
| **A4. Cross-release disclosure ledger** | Record the shape of every published aggregate. Refuse an export that, combined with earlier ones, reveals a small cell. | One simulation recovered 93% of suppressed cells from other published tables [14]. `MaskComplementary` covers one table; no cross-release check exists in `src/`. | Statistical-agency tools exist; practitioners rarely use them [17]. The general case is hard; margins, single-filter differences and overlapping windows are tractable. | L |
| **A5. `dana repro`** | Shrink a failing or surprising pipeline to a minimal synthetic dataset and pipeline that still reproduces it. | "Can you share the data?" "No, it is PII." | dfshrink and dbreduce shrink real rows [22][23]; neither synthesises. | M |
| **A6. `dana test --fuzz`** | Generate schema-valid adversarial inputs (nulls, duplicate keys, empty tables, boundaries, DST) and check promises and VM-versus-oracle. Return the smallest counterexample. | Reuses `dana fake` and the differential harness. | Hypothesis-style tools exist per library; none is driven by a typed schema with constraints. | M |

### Tier B — changes daily work

| Idea | What it is | Evidence, prior art | Effort |
| --- | --- | --- | --- |
| **B1. Runs that remember** | Store aggregate-only fingerprints per stage. Each run diffs itself against the last and names the cause. Refuse to publish a table that emptied or shrank without `--accept`. | [13]; the `dana diff` gap in Part 1. | M |
| **B2. `dana plan` / `apply` / `undo`** | `plan` writes a reviewed diff; `apply` executes exactly that or aborts; `undo` restores from before-images. Agents may plan; policy decides who applies. | At least five agent-deleted production databases since July 2025 [11]. SQLMesh has plan and apply for model changes, not row-level diffs. | M |
| **B3. SQL on-ramp** | `dana check query.sql` for fan-out, leaks and null traps in any SQL using `schema.lock`. `dana q --sql` prints the Dana equivalent. A dbt importer. | Malloy and PRQL show that new syntax alone does not spread [18]. Positions Dana as the checker for AI-written SQL. | L |
| **B4. `dana build`** | Infer the DAG across scripts from their sources and sinks (`dana index` emits both). Skip what is up to date by content hash. | dbt needs `ref()`; orchestrators need a DAG file. | M |
| **B5. Derived incremental runs** | Write the batch pipeline; derive the delta run; `--verify-full` diffs it against a recompute. | dbt incremental models are hand-written. Feldera's DBSP derives them and its theory is machine-checked in Lean [24]. | L |
| **B6. Compliance commands** | `dana dsar`, `dana erase --dry-run` with a signed erasure receipt, policy presets (HIPAA Safe Harbor, FERPA directory information), `dana risk` for uniqueness on quasi-identifier combinations. | 71% of surveyed organisations use no purpose-built DSAR tool [15]. Fides drives this from YAML manifests kept apart from the code [25]. | M |
| **B7. Record linkage** | A fuzzy `match` verb, and cross-organisation linkage tokens from the HMAC already shipped. | "There actually is no good answer today" [19]. | M |

### Tier C — small, do regardless

- `dana <file>` opens peek; nearest-match suggestions; hints for SQL habits; `dana demo` with built-in sample data.
- Click any number in an HTML report to see the expression chain and its receipt.
- `dana trace --format consort` for a participant-flow diagram; `dana doc` for a data dictionary; a dataset card for EU AI Act Article 10.
- A schema-to-Excel intake template with validation that round-trips through quarantine.
- Windows builds, `uvx dana` and `npx dana` packaging, a browser playground, a tree-sitter grammar and editor extension, Arrow IPC output.
- `dana lint data.csv` with fix-its that become typed pipeline stages. The space is crowded (csvdoctor, datalint, DataWash [26]); the typed eject is the only reason to enter it.
- Privacy-typed AI functions: an `llm.classify` whose inputs cannot carry `[pii]` to a remote model and whose outputs are tagged.
- SQL Server and MySQL drivers. Many higher-education and healthcare systems of record run on SQL Server or Oracle (from memory, not re-checked).

## Part 4 — What not to build

- **No new surface until the first five minutes hold.** Tools become loved for depth there.
- **Data branching and versioning.** The demand signal is weak [27].
- **More differential-privacy knobs.** Practitioners cannot choose ε with what exists [28].
- **A data linter as a headline.** See Tier C.

## Agreed sequence

### Wave 4 — Five-Minute Depth

Scope: issues [#2](https://github.com/robertguss/dana/issues/2)–[#12](https://github.com/robertguss/dana/issues/12).

Proposed exit gate:

1. A fresh-user script runs `peek`, `q`, `diff`, `trace` and `twin` against a 1 GB CSV. Instant-mode wall time and peak RSS stay within 1.5× of the typed path on the same file, and `limit(n)` exits early.
2. No `internal Core IR` error is reachable from the script or from the minimal cases in the issues. Each issue closes with a regression test.
3. `dana check` states whether a program is inside the verified subset.

### Wave 5 — Numbers You Can Trust

Scope: A1 grain types and A2 receipts for numbers.

Open design decisions for `/plan`:

1. How grain is represented in table types, and how much is inferred from `schema.lock`, cardinality verbs and `promise unique(...)` before a declaration is required.
2. Surface syntax for `metric` that keeps the Bison grammar at `%expect 0`.
3. Whether a number's receipt reuses the `--attest` envelope or adds a lighter one.
4. Whether fan-out over a non-additive measure is an error or a warning during the transition, given existing examples.

### After Wave 5

Candidates in the order this audit would take them: A3, B1, B2, then one of B3 or A4.

## Sources

Read directly for this audit:

- **[1]** *Mind the Trap As LLMs Guess the Data Model: Grain-Aware Guards Against Fan-out in Text-to-SQL*, arXiv 2611.29009, 2026-11-21. https://arxiv.org/abs/2611.29009
- **[2]** GrainGuard. https://github.com/rohitchaurasia195-web/GRAINGUARD
- **[3]** OrionBelt comparison with Malloy symmetric aggregates. https://ralforion.com/orionbelt-semantic-layer/comparison/malloy/
- **[4]** FeatureQL units and measures. https://docs.featuremesh.com/docs/featureql/semantic_modeling/units_and_measures
- **[22]** dfshrink. https://github.com/Tomperez98/dfshrink
- **[23]** dbreduce. https://github.com/0then0/dbreduce
- **[24]** *Correctness at Feldera*, 2024-12-06. https://www.feldera.com/blog/correctness-at-feldera
- **[25]** *Privacy as code: A new taxonomy for privacy*, IAPP, 2021-11-11. https://iapp.org/news/a/privacy-as-code-a-new-taxonomy-for-privacy
- **[26]** csvdoctor, datalint, DataWash. https://pypi.org/project/csvdoctor/ · https://github.com/didrod205/datalint · https://github.com/Pranav1011/datawash

Reported by research agents and not re-opened here:

- **[5]** Databox survey, 2026-06-27. https://databox.com/research-reports/using-ai-you-dont-trust
- **[6]** *Confidently wrong*, Snowflake on Medium, 2026-10-05 (URL truncated in the agent's report).
- **[7]** Supabase MCP demonstration, July 2025. https://generalanalysis.com/blog/supabase-mcp-blog
- **[8]** ForcedLeak, September 2025. https://noma.security/blog/forcedleak-agent-risks-exposed-in-salesforce-agentforce
- **[9]** EchoLeak, CVE-2025-32711. https://arxiv.org/abs/2509.10540
- **[10]** CellShock, November 2025. https://www.promptarmor.com/resources/cellshock-claude-ai-is-excel-lent-at-stealing-data
- **[11]** Agent-deleted production databases. https://www.korvalis.app/blog/ai-agents-deleted-production-databases/
- **[12]** *Data contracts 101*, 2026-10-06. https://datasumi.com/blog/data-contracts-101
- **[13]** *Dashboard wrong for six weeks*, 2026-08-14. https://aysan.dev/blog/dashboard-wrong-six-weeks
- **[14]** Small-cell suppression simulation. https://eduplatter.com/research-11
- **[15]** DPN DSAR survey, November 2026. https://dpnetwork.org.uk/wp-content/uploads/2026/11/DPN-DSAR-Survey-Report_Nov-2026.pdf
- **[16]** Data-use agreement timelines, 2025-09-16. https://pmc.ncbi.nlm.nih.gov/articles/PMC12569463/
- **[17]** *How Researchers De-Identify Data in Practice*. https://wentaoguo.com/publications/de-id-interviews/How%20Researchers%20De-Identify%20Data%20in%20Practice.pdf
- **[18]** *SQL forever*, 2024-10-25. https://davidsj.substack.com/p/sql-forever
- **[19]** *From rows to people*, 2021. https://roundup.getdbt.com/p/from-rows-to-people
- **[20]** CaMeL. https://arxiv.org/html/2503.18813v2
- **[21]** FIDES. https://arxiv.org/html/2505.23643
- **[27]** Hacker News discussion 22731928. https://news.ycombinator.com/item?id=22731928
- **[28]** Interviews with differential-privacy practitioners. https://journalprivacyconfidentiality.org/index.php/jpc/article/view/689
