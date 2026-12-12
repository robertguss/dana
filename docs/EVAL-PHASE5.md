# Dana authoring evaluation

Use the [multi-turn evaluation](EVAL-AGENTS.md) to measure autonomous authoring and repair. It reuses the independent grader below. The single-submission protocol remains available for comparison.

## Current protocol · synthetic-outputs-v1

The grader checks programs against [host-owned synthetic examples](../eval/phase5_fixtures.py) after the four original gates. The agent receives the guide, prompt, policy and lock. Only the grader has the separate inputs and expected outputs during an isolated trial. The regression fixtures are public in the repository. Use fresh held-out tasks for independent model comparisons.

Run from the repository root as an unprivileged user with Python 3.10+, PyArrow, PostgreSQL server and client tools (`initdb`, `pg_ctl`, `psql`) and the normal Dana build prerequisites. Put the PostgreSQL binaries on PATH or use the standard Ubuntu PostgreSQL layout. The existing Linux CI environment provides these tools.

```sh
cargo build --locked -p dana-exec --bin dana
python3 -B eval/phase5_guide_eval.py --dana-bin ./target/debug/dana --self-test
```

The [output check](../eval/phase5_outputs.py) runs the submitted program in a fresh temporary directory under the task's policy and lock. It passes only synthetic bindings to the run and enables export only on the private report tasks. Database tasks create disposable loopback PostgreSQL clusters with fresh passwords. The pseudonym test uses a fresh synthetic key. The self-test needs no model or production resources.

- For stdout, compare complete headers, values, order and multiplicity. Ignore sink identifiers and allow the two expenses tables in either declaration order. Check sink counts separately.
- For private files, check permissions and compare ordered Parquet rows with PyArrow, JSONL records by content, and sanitized CSV bytes with independently calculated HMAC pseudonyms.
- For roster sync, compare both quarantine records and the entire destination table. A trigger records actual insert and update events so an unnecessary write also counts as a mismatch.
- Require all 12 references and the five original negative controls to behave as expected. The [14 known wrong answers](../eval/phase5_mutations.py) must clear the original gates and fail specifically on output comparison. A separate missing insert must fail the database check. Tool errors and timeouts cannot satisfy a wrong-answer control.

The live report records `outputs_ok` per task. A null value means comparison was skipped or unavailable. The historical score below used a different protocol. The self-test measures regression coverage and says nothing about a model's current pass rate, human review time or deployment isolation.

## Historical Phase 5 guide-only evaluation

This is a historical evaluation of the pre-Phase-0 CLI and guide. The result measures authored-program acceptance and tests for the 12 locked tasks. It did not measure live execution, runtime privacy, or the staged-file replacement for HTTPS tasks T05–T07. The current CI self-test exercises the harness with known programs and does not rerun model trials.

## 1. Pre-Registered Protocol

This evaluation tests the Phase 5 exit criterion from [ROADMAP.md](ROADMAP.md): an AI agent given **only** the embedded `dana guide` output and a task specification (no repository access, no examples, no iterative error feedback) must author valid, idiomatic, tested Dana v2 programs on the first attempt.

- **Pre-registered pass threshold:** **at least `10 / 12` (`>= 83.3%`)** strict first-attempt pass rate.
- **Isolation contract:**
  - Each trial invokes `agy --model <model> --disable-slash-commands --sandbox -p=<prompt>` with `cwd` set to a fresh, completely empty temporary directory outside the repository and a minimal environment (`PATH`, `HOME`).
  - The prompt supplies **only**:
    1. Verbatim stdout of `./target/release/dana guide` (`docs/REFERENCE.md` + `docs/PRIVACY.md`).
    2. The single task prompt, exact `schema.lock`, and exact `dana.policy` for that task.
  - Zero repository files, zero `examples/*.dana`, zero tool retries, and zero manual edits.
- **Strict binary first-attempt grading (all 4 gates must pass for a `PASS`, each running in an isolated temp directory with a 60s timeout):**
  1. **Check gate:** `./target/release/dana check <file> --policy <policy> --lock <lock>` exits `0`.
  2. **Format idempotence & validity gate:** `dana format <file>` exits `0` with non-empty output, `dana format` of the formatted output is byte-identical, and `dana check` exits `0` on the formatted output.
  3. **Test gate:** `./target/release/dana test <file> --policy <policy> --lock <lock>` exits `0` with stdout matching `^ok \((\d+) passed\)$` where `N >= 1`.
  4. **Core-IR construct gate:** `./target/release/dana explain <file> --policy <policy> --lock <lock>` exits `0`, confirms every required Core-IR source, operator, release/privacy verb, and sink construct for the task, and structurally verifies required `stdout` sink count in the `sinks:` section.
- **Transparency rule:** If any genuine ambiguity in `dana guide` causes first-attempt failures, both the original pre-fix score (`K1 / 12`) and any post-doc-clarification score (`K2 / 12`, with zero language semantic changes) will be published in full.

## 2. Locked 12-Task Benchmark

| ID | Task Summary | Required Core-IR Constructs |
|---|---|---|
| `T01` | CSV expenses with raw header mapping, non-negative `Decimal` constraint, grouped sum, ascending sort, two `stdout` sinks (totals + `.bad` quarantine selecting `.line, .column, .error_kind`), offline test | `file("expenses.csv")`, `summarize(`, `by=[category]`, `sort(`, `, Bad)`, `select(`, `[line,column,error_kind]`, `>= 2` `stdout` sinks |
| `T02` | Custom `tag payroll`, pure `fn` helper using `??` and `.round_to(2)`, `derive`, `where`, private Parquet sink with custom tag, offline test | `file("pay.csv")`, `payroll`, `derive(`, `where(`, `file("reports/net.parquet", private=true` |
| `T03` | Two PostgreSQL sources (`students`, `enrollments`), `join_many`, `group_by` + `summarize` (`count_distinct`, `sum`), `sort`, private Parquet sink, offline test | `db(Campus, "students")`, `db(Campus, "enrollments")`, `join(Many`, `summarize(`, `sort(`, `file("reports/credits.parquet", private=true` |
| `T04` | JSONL sales with partitioned `window` (`row_number()`, `running_sum`), `sort`, `stdout` sink, offline test | `file("sales.jsonl")`, `window(`, `part=[region]`, `sort(`, `>= 1` `stdout` sink |
| `T05` | Paginated HTTPS (`page_number`, bearer auth), `anti_join` against DB, string normalization `derive`, `db_upsert` + private `.jsonl` quarantine sink, offline test | `https("api.registrar.example", "/v2/roster", auth=secret("reg_token"))`, `db(Campus, "roster")`, `join(Anti`, `derive(`, `, Bad)`, `db_upsert(Campus, "roster"`, `file("reports/bad_roster.jsonl", private=true` |
| `T06` | Unauthenticated paginated HTTPS (`cursor`), `where` filter, `stdout` sink, 2-page offline test | `https("api.catalog.example", "/v1/courses", auth=none)`, `where(`, `>= 1` `stdout` sink |
| `T07` | Unauthenticated paginated HTTPS (`link_header` with policy `query_keys ["cursor"]`), `dedupe_by`, `stdout` sink, 2-page offline test | `https("api.events.example", "/v1/events", auth=none)`, `dedupe_by(`, `>= 1` `stdout` sink |
| `T08` | Protected health visits: `coarsen(.day)`, `group_by` + `summarize(count_distinct)`, `suppress_small_groups(min: 5, distinct_by: .person)`, private Parquet sink, offline test | `file("visits.jsonl")`, `derive(`, `summarize(`, `suppress_small_groups(`, `min=5, distinct_by=person`, `file("reports/monthly_visits.parquet", private=true` |
| `T09` | Protected notes: `pseudonymize(.person_id, key: secret("pseudo_key"), version: 1)`, summary count, private CSV sink with `sanitize_formulas: true`, offline test with `fake_secret` | `file("notes.jsonl")`, `pseudonymize(`, `key=pseudo_key, v=1`, `summarize(`, `file("reports/notes.csv", private=true, sanitize_formulas=true` |
| `T10` | Quarterly revenue `pivot_wider` into fixed columns `[q1, q2]`, `derive` total with `??`, `stdout` sink, offline test | `file("quarters.csv")`, `pivot_wider(`, `[q1,q2]`, `derive(`, `>= 1` `stdout` sink |
| `T11` | Two CSV sources, parameterized `pipeline clean(t: Table(Item))`, `derive`, `where`, `union`, `distinct`, `sort`, `stdout` sink, offline test | `file("north.csv")`, `file("south.csv")`, `derive(`, `where(`, `union(`, `distinct(`, `sort(`, `>= 1` `stdout` sink |
| `T12` | Protected applicant records: `bucket(.age, 10)`, `validate_token(.code)`, `redact(.ssn)`, private JSONL sink, offline test | `file("applicants.jsonl")`, `derive(`, `redact(`, `[ssn]`, `file("reports/clean.jsonl", private=true` |

## 3. Execution Metadata & Published Results

*Status: Completed after pre-registration commit `3d6191c` on post-review `main` with zero modifications to `dana guide` (`docs/REFERENCE.md`, `docs/PRIVACY.md`), zero task edits, and zero retries.*

The recorded hash identifies the guide used in those trials. Subsequent edits to the embedded language reference and privacy documents change the current guide.

- **Pre-registration commit:** `3d6191c`
- **`dana guide` SHA-256:** `4695a22e98df5a35cfbc81ec0daa4dae630b3370ce62528b540970e82c377805`
- **Harness:** `python3 -B eval/phase5_guide_eval.py --dana-bin ./target/release/dana --run-live --model gemini-4-neon-high`
- **Model:** `gemini-4-neon-high` (Gemini 4 Neon High)
- **Date (UTC):** `2026-12-07T12:40:28Z`
- **Pre-registered threshold:** `>= 10 / 12` (`>= 83.3%`)
- **Published first-attempt score (numerator / denominator):** **`12 / 12` (`100.0%`)** — **MEETS THRESHOLD**

| Task | Lines | Check | Format Idempotent | Test | IR Constructs | Result | Notes |
|---|---:|---|---|---|---|---|---|
| `T01` | 42 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T02` | 43 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T03` | 47 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T04` | 39 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T05` | 50 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T06` | 29 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T07` | 29 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T08` | 33 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T09` | 29 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T10` | 29 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T11` | 48 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |
| `T12` | 31 | PASS | PASS | PASS | PASS | **PASS** | all gates passed |

The table and scores describe the original 0.8.0 evaluation. In the current self-test harness, T05–T07 read staged JSONL and use file doubles. They still cover roster upsert and quarantine, course filtering, and stable event deduplication.
