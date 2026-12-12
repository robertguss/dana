# Dana after 0.9.0-alpha

Assessment of `b91341e` on 2026-12-12. This is a proposal for discussion. It changes no language rule, guarantee, phase status or approval.

**Keep the language and the single typed IR. Make the next milestone a registrar sync that someone else can review, run and recover without the maintainer.** Use synthetic records first. I would keep unattended protected workloads and general public release out of scope until there is evidence for the complete operating procedure.

## Why Dana is worth building

My reading of the [charter](../CHARTER.md), [original redesign](2026-12-05-dana-v2-blueprint.md) and [examples](../../examples/) is that a small institutional team should be able to delegate a data job without delegating access to the people in it. The author can ask what a column means, test with invented records and revise a job. A human can see exactly what will move, why the result is meaningful, and who may receive it. An operator can account for the effects afterwards.

The [enrollment report](../../examples/enrollment_report.dana) captures why this needs language semantics. Five students earn 17 credits over six enrollments. A join legitimately repeats a student. Headcount, credits and the number of people contributing to a publishable cell now require three different decisions. A well-typed integer can still answer the wrong question. Removing names can still reveal which groups exist. A useful language makes those decisions visible and rejects the mistakes it can prove.

That suggests a product test. Give the same assignment to an agent using Dana and to one using restricted SQL with equivalent access controls. Can a reviewer catch the wrong population, wrong total or wrong destination faster with Dana? Can the agent repair the job using only allowed information? The answer determines where to invest.

## What has earned confidence

| Area | Evidence worth preserving | Limit of the claim |
|---|---|---|
| Language and execution | Static declarations, pure helpers, local imports, bound scalar parameters, typed ordered tables and offline doubles feed [Core IR 2.1](../CORE-IR.md). The [VM comparison](../../crates/dana-exec/tests/vm_differential.rs) compares Lean and Rust encodings, then exercises two batch sizes. | The oracle and Lean evaluate all closed plans. Live runs evaluate sink ancestry. Compare matching observations when testing dead or shared branches. |
| Grain and arithmetic | [Grain soundness](../../formal/DanaCore/Grain.lean) relates keys and reduction bounds to evaluated occurrences. Replacing headcount with `sum(.student_id)` in the example produced E0205, naming the expanding join and a repair. [Float cases](../../crates/dana-exec/src/vm/superacc.rs) cover cancellation, ties and subnormals. | `count()` after that join is valid and counts six rows. Only the business expectation establishes that the report needs five people. |
| Authority and observation | [Privacy rules](../PRIVACY.md) distinguish values, membership, order, failures and independent integrity. [Per-sink clearance](../../crates/dana-core/src/ir/integrity.rs) follows ancestors. Agents have seven structural or synthetic MCP tools. Humans separately opt into previews and exports. | These controls depend on how the host grants access, classifies sources, operates approvals and keeps private effects outside the authoring workspace. |
| Real adapters | CSV/TSV, staged JSON/JSONL, flat Parquet, SQLite and PostgreSQL support substantial jobs. [Database comparisons](../../crates/dana-exec/tests/db_differential.rs) assert actual pushdown. [Index tests](../../crates/dana-exec/tests/phase1_workflows/interop_pg.rs) inspect live plans. [Runtime regressions](../../crates/dana-exec/tests/remediation_r2.rs) exercise shared joins and late failures after a limit. | The Q1-style fixture uses six input rows. The Snappy/Delta workflow checks count and ID sum, so it would miss wrong department strings. Other codec tests add coverage. |
| Implementation discipline | The [source audit](../../tests/audit_sources.py) checks the two-crate boundary, native shims, SQLite hash and dependency constraints. The [formal audit](../../tests/audit_formal.py) checks named results and allowed axioms. | The current formal tree has 28,225 Lean lines. Review cost matters. Track which changes force proof churn and whether theorem premises change. A line target alone is a poor reason to rewrite working proofs. |

## Four experiments that change the priorities

### 1. A green agent evaluation can still accept wrong jobs

The [historical 12/12](../EVAL-PHASE5.md) measured first-attempt acceptance on an older guide, one model and three now-replaced HTTPS tasks. Today's [grader](../../eval/phase5_guide_eval.py) checks compilation, formatting, author-supplied tests and selected substrings in the explanation. The current self-test passed all 12 references and five negative controls.

I made one targeted change per current reference. **All 12 altered programs still passed all four gates with the original tests byte-for-byte unchanged.** These were deliberately selected counterexamples. They establish blind spots, not a model failure rate or an estimate of how often wrong programs pass.

| Task | Single change accepted by the grader | Hidden case that should distinguish it |
|---|---|---|
| T01 | Require a positive expense instead of allowing zero | Zero expense in a new category, verify both output arms |
| T02 | Include zero net pay | Exactly zero after rounding |
| T03 | Sort programs descending | Two programs in reverse input order |
| T04 | Replace `row_number()` with `rank()` | Two sales in one region on the same day |
| T05 | Check for a period in place of an at-sign | `first.last` and `a@b` |
| T06 | Lower the credit cutoff from three to two | A two-credit course |
| T07 | Sort by descending kind before deduplicating | One ID with kinds `a` then `z` |
| T08 | Count visits in place of distinct people | Five people, one returning twice |
| T09 | Trim comments at the file sink | Compare actual CSV bytes for a comment with outer spaces |
| T10 | Default missing Q1 to one | A department with Q2 only |
| T11 | Keep any nonzero quantity | A negative quantity |
| T12 | Widen age buckets from ten to twenty | Age 35 |

To reproduce, use each `task.reference_solution` in [tasks A](../../eval/phase5_tasks_a.py) and [tasks B](../../eval/phase5_tasks_b.py), apply the indicated change before the test block, and call `grade_source(Path("target/debug/dana"), task, changed_source)`. As controls, changing T01 sum to max and T10 addition to subtraction failed their original assertions. Changing the expected values to 1.25 and −10 respectively made both pass again.

**First deliverable:** run submitted programs on separate host-owned synthetic inputs and compare every required sink, quarantine row, order and write effect. Preserve author tests for repair. Grade first attempt and successful repair separately. Require the 12 references to pass and all 12 changes above plus the two self-consistent wrong answers to fail. Keep future evaluation cases held out.

### 2. A changed digest tells a reviewer too little

I changed `sum(.credits)` to `sum(.credits + 1)` in a copy of the enrollment example. The checked-in test caught **23 instead of 17**. Comparing parsed `dana explain --json` results with the example policy and lock, **only the digest differed**. The binding worked. A reviewer still needed the source diff to identify the change. A separate change from distinct students to row count changed the grain metadata and produced six instead of five.

The [renderer](../../crates/dana-exec/src/runtime/explain.rs) names aggregate outputs and summarizes sorts by length. [Column lineage](../../crates/dana-core/src/discover/lineage.rs) traces dependencies and selected transforms. Add a human review view derived from the checked IR with aggregate functions, expression structure, filters, join cardinality, tie order, changed grants, release scope and source locations. Keep value restrictions on the agent interface. Test with changes hidden inside imported helpers and parameter bindings. Measure missed changes as well as elapsed review time.

### 3. A failed run may already have published a destination

I used a fresh synthetic SQLite database with `src(id, v)` and `dst(id, v)`, integer primary keys and required integer values. The destination required `CHECK(v > 0)`. The job read `src`, wrote a CSV first, then upserted into `dst` in the same database. With input `(1, -1)`, Dana exited 1 with SQLite constraint code 19. The CSV contained the row and the database destination was empty. Changing the input to `(1, 1)` and rerunning updated both destinations.

This follows the [per-destination contract](../REFERENCE.md) and [ordered commit loop](../../crates/dana-exec/src/runtime/sinks.rs). The second run used a different input. It demonstrates why a rerun cannot by itself establish recovery of the approved snapshot.

Require a private run record before effects and durable states per destination. Exercise interruption before commit, after commit but before acknowledgement, and between destinations. Reconcile uncertain effects against destination evidence before retrying. A journal alone cannot establish that a remote commit happened exactly once. Treat a changed snapshot as a new decision.

### 4. Streaming depends on the operation and group count

The [standard benchmark](../../tests/bench_streaming.py) passed through five million rows. At that size peak RSS was 16.0 MiB for CSV and 27.4 MiB for Parquet on its filter, derive and project workloads. I then varied the work on the same three-integer CSV schema.

| Operation | 50,000 rows | 250,000 rows |
|---|---:|---:|
| Select ID and amount | 8.4 MiB | 8.3 MiB |
| Sum by 20 groups | 8.3 MiB | 8.3 MiB |
| Partitioned row number | 18.4 MiB | 59.6 MiB |
| Sum by unique ID | 69.0 MiB | 318.1 MiB |

Median peak RSS of three fresh release processes per case via GNU time `%M` divided by 1024. Rows were `(i, i % 20, i % 100)` for zero-based IDs, no declared key, CSV output. The window partitioned by group and ordered by descending ID. I checked every output row and its position against the generating formula. These are local observations, with no extrapolation to a production limit.

[Aggregation](../../crates/dana-exec/src/vm/agg.rs) retains state per group, and median and percentile retain samples. [Windows](../../crates/dana-exec/src/vm/live.rs) consume collected batches. Benchmark skew, distinct contributors, wide rows, large join build sides and deferred SQLite writes before choosing caps or spill. Start by reporting which steps buffer and testing predictable refusal within a host budget. Also correct the blanket stack-only float claim in the [IR document](../CORE-IR.md). The accumulator is 288 bytes, but aggregation and [window state](../../crates/dana-exec/src/vm/window_sum.rs) hold it in a `Box`. This distinction concerns allocation, not arithmetic accuracy.

## What to do next

The [published roadmap](../ROADMAP.md) records the completed 0.8.0 cycle. The [guarantee ledger](../GUARANTEE-LEDGER.md) describes 0.9.0-alpha after a second Phase 1. The [December 7 plan](2026-12-07-v08-audit-and-roadmap.md) supplies useful direction for later versions. The sequence below pulls independent grading and human review forward. Publish the approved sequence separately from historical milestones so passing `check-phase5` cannot be mistaken for beta readiness. Each boundary still needs adversarial review and explicit human approval.

| Proposed milestone | Work to prioritize | Evidence to exit |
|---|---|---|
| **Alpha follow-up** · Establish correctness | Start with expenses, enrollment and registrar sync. Build independent expected results, then cover all 12 tasks. Add a ten-minute synthetic quickstart and the review comparison above. | All 14 known wrong answers rejected. A second person runs the examples from a clean setup, identifies planted formula, population and destination changes, and records time and misses. |
| **0.10 A** · Operate one private job | Turn [registrar sync](../../examples/registrar_sync.dana) into the reference deployment. Separate agent, compiler worker and privileged runner. Install reviewed metadata separately. Bind the job to input versions, policy, lock, parameters and destinations. Preserve classification through write and reread. | From docs alone, another operator handles a new column, duplicate ID, bad record, changed input, interrupted commit and restart. Reconcile exact DB and quarantine results. No unresolved outcome permits automatic replay. |
| **0.10 B** · Govern related releases | Add private pre-effect receipts, per-destination recovery, key-version records and release budgets covering related jobs. Make newly discovered classifications pending human review. Test concurrent decisions. | Two workers racing for the last permitted release cannot both consume it. A changed digest cannot reset a related budget. A different key under the same version is rejected. Copied outputs retain floors. Every outcome is privately explainable. |
| **0.11** · Prove and test the compositions | Prioritize the actual suppression, shuffle and release workflow, untrusted file control, and rendered observer parity. Generate typed plans with shared branches and retain small failing cases. Add capacity checks for stateful operations. | Review exact theorem premises and successful witnesses. Compare approved projections, errors and effects on matching execution paths. Verify which engine ran. Resolve every unexplained divergence. Publish limits and tested platforms. |
| **0.12 beta** · Test the value independently | Run 20–30 held-out tasks including schema drift and recovery. Compare multiple model families, restricted SQL under the same host and the team's existing process. Shadow existing reports with independent partners. | Pre-register task and review thresholds. Use the earlier proposal of at least 85% independently correct tasks per model family as a starting target. Report first-pass and repair denominators separately, time, misses, workarounds, repeated use and operating cost. Any observed prohibited disclosure or silent mismatch blocks promotion until resolved. |
| **1.0 decision** | Stabilize compatibility, upgrades and support only after repeated use. | Retain the earlier proposal of three external teams independently operating through upgrades and recovery. Look for a second workflow adopted without maintainer intervention. |

### Where existing coverage should go deeper

- **Release composition.** The [current suppression rule](../../crates/dana-core/src/oracle/suppress.rs) hides an additional survivor when exactly one group fails. Two small groups can still leave too little uncertainty when a linked total is published. Test drop, mask and individual cells with zero, one and multiple failures, overlapping people, missing observations, ties, totals and prior releases. Require joint human review or deny release when evidence is insufficient. A residual-count threshold alone cannot certify the joint result. Changing the specified rule requires agreement first.
- **Proof scope.** [Released observer equality](../../formal/DanaCore/Confidentiality.lean) assumes two successful executions and `noShuffleOrderClear`. The [public workflow](../../crates/dana-exec/tests/phase1_workflows.rs) actually uses suppression and shuffle, with just one surviving month. Add multiple surviving groups, compare unordered results with multiplicity, and exercise explicit permutations. [Integrity](../../formal/DanaCore/Integrity.lean) gives several guarantees, but its interpreting-effect equality requires [trusted control](../../formal/DanaCore/Check.lean), including trusted file axes. Show which common untrusted-file jobs satisfy each premise. The [Lean CLI](../../formal/Main.lean) exposes format, check and evaluation. Add direct comparisons of filtered observations for synthetic cases.
- **Workflow depth.** Cross batch boundaries with skewed joins, null sort ties, repeated contributors, duplicate keys late in the file and invalid projected-away values. Include legitimate jobs that should compile, especially re-aggregation of disjoint totals. Track false rejections and workarounds. Extend [seeded parser tests](../../crates/dana-exec/tests/fuzz_parsers.rs) with structured valid and near-valid inputs. Use exact independently generated outputs for text, timestamps and decimals alongside engine agreement.
- **Adoption.** Time the entire handoff, including lock classification, explaining a denied job, correcting it with synthetic data and approving a changed version. Record any point where a reviewer needs author help or an agent needs a real record. Those are product findings even if every engine agrees.

**Defer** new connectors, arbitrary extension points, a broad editor suite and an engine rewrite. Keep ingestion staged. Add an operator when repeated real work otherwise requires preprocessing outside the checks. If reviewers and operators prefer the host controls but the language adds little over equally constrained SQL, invest in the checked IR and host as reusable components before expanding syntax.

## Verification record

Ubuntu 24.04.4 x86-64, Rust 1.100.0, Lean 4.36.0, Bison 3.8.2, GCC 13, Clang 18, PostgreSQL 16.15, DuckDB 1.5.6 and PyArrow 26.0.0. The database and interoperability tools came from an existing local tool directory. The Rust and integration gates ran with `DANA_REQUIRE_BISON=1`, `DANA_REQUIRE_POSTGRES=1` and `DANA_REQUIRE_PARQUET_INTEROP=1`.

- `make clean && make grammar CC=gcc` and `make clean && make grammar CC=clang` passed with zero conflicts.
- `make formal` passed the build, theorem audit and canonical wire check. `make frontend CC=clang` passed grammar parity and the three examples.
- `make oracle` passed with 212 workspace tests, zero failures and zero ignored. `make check-phase3`, `make check-phase4` and `make check-phase5` passed. These rerun subsets of the suite. Counts are not additive.
- `cargo clippy --workspace --locked --all-targets --all-features -- -D warnings` passed. `cargo test --workspace --locked --doc` found zero doctests.

This was a targeted source review and local synthetic evaluation. No macOS run, live model trials, timed human study, external deployment, private records, extended fuzz campaign or independent phase sign-off. The experiments above describe this checkout and do not establish production guarantees.
