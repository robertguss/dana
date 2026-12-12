# Phase 1.5D · Can agents complete unfamiliar Dana jobs?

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

During the first half of the schedule, the provider reported its daily free quota exhausted and a reset at 00:00 UTC on 13 December. Muse continued responding. The scheduler paused after slot 54. Resume the remaining slots with the same frozen conditions after the reset. Keep every interrupted slot and all its turns in the primary report. No model outcome, including an incorrect result, timeout or output limit, earns another attempt.

Before resuming, define a separate supplementary run with one fresh session for every slot that ends in `adapter_unavailable`. Use the identical model, task, repeat label, budgets, guide and grader. Make no further substitutions. Publish both datasets and account for work across all starts. The supplementary analysis uses these new sessions in the corresponding slots solely to assess authoring under better availability. Report its selection rule and timing alongside it. It cannot change the primary outcome.
