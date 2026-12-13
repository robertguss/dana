# Phase 1.5D · Can agents complete unfamiliar Dana jobs?

12–13 December 2026 · 12 unfamiliar synthetic tasks × 3 models × 3 starts

**51 of the original 108 starts verified.** A daily quota interrupted 32 starts. A separate fresh session for each interrupted position yielded eight more verified submissions. With those fresh starts in the affected positions, 59 of 108 verified. The two counts describe different availability conditions.

**Test whether a concrete stdout example prevents agents from dropping required outputs.** In the supplemented results, Nemotron recovered from 21 of 34 failed first drafts. Its largest remaining problem was a missing destination even after passing both author checks. Muse consistently verified in two turns. Flint never wrote a draft accepted by the authoring protocol.

## Study design

Commit `85bf1f6` froze the [protocol](../eval/results/2026-12-12-heldout-protocol.json), [tasks](../eval/heldout_tasks.py), [independent inputs and expected results](../eval/phase5_fixtures.py), grader, runner and adapter before sending any assignment. The compiler and guide came from `0ee78d9`. Each model received the original system prompt, complete guide, seven MCP tool definitions and the task's request, policy and lock. Grading inputs, expected results and example programs stayed outside the conversation. All data are synthetic. These assignments become public regression cases after publication. Future generalization tests need new assignments.

Three starts per task per model use separate workspaces and fresh conversations. The scheduler rotates the order of models within each task across repeats. Twelve workers share a minimum interval of 3.15 seconds between request starts. A session allows 20 responses, 40 author tool calls and 600 seconds including the local queue. The response limit is 4,096 tokens. The agent replaces the entire file and retains history. It receives no special batching or repair reminders.

The primary measure counts verified submissions by turn out of all 108 scheduled starts. A submission must check, format idempotently, pass at least one offline test, satisfy the plan requirements and produce the expected output on independent data. The grader also evaluates earlier drafts after each session. An edit is a changed draft after the initial write. A tool call counts separately even when several share a turn. A successful first draft can still require more turns to check and submit.

| Task | Job | What the independent fixture tests |
|---|---|---|
| T13 | Reorder shortages | Missing inbound units, zero shortage and tied priorities |
| T14 | Latest readings | Missing latest value, tied revisions and stable ordering |
| T15 | Unsettled charges | Reused bill numbers, repeated settlements and private decimal totals |
| T16 | Temperature pairs | Retained missing values and row order through pivot_longer |
| T17 | Prior inspections | Interleaved units, nonchronological input and stable ties |
| T18 | Pack lookup | Repeated orders, absent matches and key multiplicity |
| T19 | Late deliveries | Leap day, missing, early, on-time and one-day-late deliveries |
| T20 | Application priority | Tie at the cutoff and private JSONL output |
| T21 | Batch yield | Zero units, constraint and decode errors with line numbers |
| T22 | Course attempts | Local PostgreSQL, duplicate CSV keys, repeated attempts and private Parquet |
| T23 | Support queues | All-missing groups, skewed medians and distinct agents |
| T24 | Part codes | Missing segments, leading zeroes, negative values and valid zero |

Every reference passed. One deliberately wrong variant per task passed its example and plan checks and failed on the independent fixture. Each task has one independent dataset. Plan substring checks and examples cannot establish equivalence for arbitrary inputs. The harness does not inspect whether a model's test exercises every requested behavior.

## Availability and follow-up rule

Only free OpenRouter routes were eligible. Availability probes used a neutral request before the freeze. Muse Ember 1.1, Nemotron 3 Ultra and Flint v1.1 answered. Both Gemma routes returned HTTP 429. The selected IDs identify routes and cannot pin upstream weights or sampling.

During the first half of the schedule, the provider reported its daily free quota exhausted and a reset at 00:00 UTC on 13 December. Muse continued responding. The scheduler paused after slot 54. The other 54 slots ran after the reset with the same frozen conditions. The primary report includes every interrupted slot and all its recorded turns. No model outcome, including an incorrect result, timeout or output limit, earned another attempt.

Commit `5661b7b` specified a separate follow-up before the remaining 54 slots ran. Each `adapter_unavailable` received one fresh session with the same model, task, repeat label, budgets, guide and grader. There were 32 such interruptions and 32 HTTP 429 responses, 14 on Nemotron and 18 on Flint. The original results are preserved. The supplementary analysis uses the fresh sessions in those positions to assess authoring under better availability. Provider load and the time of day changed. The performance difference between these panels cannot be attributed to a guide or language change.

## Original starts

Cumulative verified submissions out of 36 starts per model. Median submission turn and median edits cover successes. Total turns, tool calls and edits include every recorded response, including those from interrupted sessions.

| Model | By 2 | By 3 | By 5 | By 10 | By 20 | Median turn | Median edits | Turns | Calls | Edits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Meta Muse Ember 1.1 | 36 | 36 | 36 | 36 | 36 | 2 | 0 | 72 | 72 | 0 |
| NVIDIA Nemotron 3 Ultra | 0 | 2 | 10 | 15 | 15 | 5 | 2 | 130 | 183 | 53 |
| Recursive Flint v1.1 | 0 | 0 | 0 | 0 | 0 | — | — | 138 | 147 | 0 |
| All 108 | 36 | 38 | 46 | 51 | 51 | 2 | 0 | 340 | 402 | 53 |

All 51 verified submissions passed both author tools on the final revision. Of 24 starts with a failing first draft, 13 reached a verified submission. The median repair took three further responses among those 13. Another session already had a verified draft when the route became unavailable. Counting that as a success would conflate a working draft with a completed submission.

The other outcomes were 32 unavailable routes, 11 empty responses at the output limit, five session timeouts, two exhausted turn budgets, five missing destinations, one execution failure and one incorrect result. No submission verified on turn one.

## With the 32 fresh starts

The columns have the same definitions as in the original table. Each interrupted position appears once, using the fresh session. No other position changed.

| Model | By 2 | By 3 | By 5 | By 10 | By 20 | Median turn | Median edits | Turns | Calls | Edits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Meta Muse Ember 1.1 | 36 | 36 | 36 | 36 | 36 | 2 | 0 | 72 | 72 | 0 |
| NVIDIA Nemotron 3 Ultra | 0 | 3 | 14 | 23 | 23 | 5 | 2 | 193 | 272 | 83 |
| Recursive Flint v1.1 | 0 | 0 | 0 | 0 | 0 | — | — | 226 | 204 | 0 |
| All 108 | 36 | 39 | 50 | 59 | 59 | 2 | 0 | 491 | 548 | 83 |

- Muse submitted all 36 on turn two after checking and testing the first draft. Its turnaround leaves little room for improvement without dropping verification steps.
- Nemotron submitted 23 verified jobs. Two had a working first draft. The other 21 took a median of three more responses after the first failing draft. By turn five, 21 sessions had produced a working draft and 14 had submitted one. First-draft accuracy alone would miss most of this model's successes.
- Flint made 204 tool calls and returned 95 invalid actions. No turn wrote a source file. Twenty-four starts ended with an empty response at the output limit, eight timed out and four used all 20 turns. The queue contributed to elapsed time. The result measures ability to use this authoring protocol. It provides no evidence of the correctness of a Flint-authored Dana program. Before testing syntax changes with this family, try a separate calibration task that requires a file write and an invocation of both tools.

Each family had only three starts per assignment. The earlier baseline used different jobs and a different third family. This study cannot isolate the effects of the guide edits or the compiler diagnostic.

## What failed despite successful checks

All 36 Nemotron submissions in the supplemented analysis had successful `check` and `test` calls on the final revision. The independent grader rejected 13.

- **Nine plans omitted a required stdout sink.** This happened on all three batch-yield tasks (T21), two part-code tasks (T24) and one each on T14, T17, T18 and T19. T21 requires two outputs. The trace identifies a shortfall without saying which output was missing. Removing the main sink from each of the nine stdout reference programs reproduces the gap. All nine still check and pass their own tests. A pipeline can be valid on its own while failing the requested delivery contract.
- **Two programs produced a different result for prior inspections (T17).** Run 1 of the original and run 2 in the supplement passed their tests and plan requirements, executed and failed the exact stdout comparison. The third attempt missed the destination. Local variants reproduce a mismatch by omitting the partition, presorting input or breaking day ties by score. These are possible errors. The redacted traces cannot identify the actual causes, including whether only formatting differed.
- **Two executions failed.** The latest-reading job (T14, original run 3) and unsettled charges (T15, supplementary run 2) failed at the execution stage. The reference jobs passed on the same fixtures. The traces cannot separate a source error from a runtime issue. Neither failure is counted as a returned wrong value.

The [offline controls](../eval/test_agent_heldout.py) cover these missing-output and window cases. The public archive excludes source, provider text, tool arguments, diagnostics and generated outputs. It supports checking the arithmetic and recorded outcomes. It cannot replay the model programs.

## Next experiment

Test a complete `sink out = stdout from result` example in the embedded guide. The frozen guide shows file and database sinks but describes stdout only in prose. Eight of the nine missing-output sessions had an earlier E0202, a broad destination diagnostic that also appeared in 14 successful sessions. The available evidence cannot pinpoint what the agent tried.

Pair the current guide with the one-line change on public single-output and quarantine jobs, rotate order and keep the same prompt and budgets. Measure required destinations present, verified completion by turns three and five, edits, execution failures and wrong outputs. If omissions persist, test a separate host-side comparison of declared destinations with the assignment before submission. Keep the grader's synthetic data hidden and leave policy authority with the host. Use new tasks to confirm any improvement.

For the two incorrect T17 results, first add a bounded mismatch category to future synthetic evaluations. Distinguish a header difference, a row-count difference, the same rows in another order and different row contents. Store no cell values. Recheck interleaved units with date ties before changing window semantics.

## Resource use and reproduction

| Sessions | Turns | Calls | Edits | Observed input tokens | Observed output tokens |
|---|---:|---:|---:|---:|---:|
| Original 108 | 340 | 402 | 53 | 5,218,744 | 281,127 |
| Additional 32 | 175 | 179 | 32 | 2,681,597 | 160,630 |
| All 140 | 515 | 581 | 85 | 7,900,341 | 441,757 |

The adapter capped prompt, completion and request prices at zero. All recorded responses reported US$0. The counts cover returned turns only. No usage is imputed for failed requests or timeouts. The 515 responses include 5,323.556 seconds of local queue time summed across concurrent sessions. Availability probes are outside the counts.

Recompute the two analyses from the [original sessions](../eval/results/2026-12-12-heldout.jsonl) and [additional sessions](../eval/results/2026-12-13-heldout-supplement.jsonl) without a provider. The first command reports the original starts only. The second checks the exact follow-up positions, reconstructs both panels and totals all work. The third runs the offline controls with the [grader prerequisites](EVAL-PHASE5.md) and a built debug binary.

```sh
python3 -B eval/heldout_report.py
python3 -B eval/heldout_report.py --supplement eval/results/2026-12-13-heldout-supplement.jsonl
python3 -B eval/test_agent_heldout.py
```

The [frozen runner](../eval/agent_heldout.py) checks the exact compiler binary and file hashes, then verifies the references and wrong variants before live use. Byte-identical builds are not guaranteed across machines. A rerun on the now-public tasks would measure regression behavior. Phase review and human approval remain open.
