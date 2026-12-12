# Phase 1.5B · Live authoring baseline

12 December 2026 · 12 public tasks × 3 fresh sessions × 3 model families

**81 of 108 sessions ended in a verified submission.** Of those successes, 44 followed a failed first draft. The other 37 had a verified first draft. One unsuccessful session never produced a draft.

The last successful submission arrived on turn eight. Fourteen sessions continued past turn ten, using 125 of the 634 total turns after that point. This suggests testing earlier help for stalled agents. It does not establish that cutting the budget would preserve completion because agents see their remaining budget.

## Verified submissions

Each entry is cumulative out of 36 sessions per model. A turn is one model response, even when it requests several tools. A submission counts only if its final source passes every gate. The medians cover successful submissions and should be read alongside completion.

| Model | Turn 1 | Turn 3 | Turn 5 | Turn 10 | Turn 20 | Median submission turn | Median edits |
|---|---:|---:|---:|---:|---:|---:|---:|
| Meta Muse Ember 1.1 | 0 | 35 | 36 | 36 | 36 | 2 | 0 |
| NVIDIA Nemotron 3 Ultra | 0 | 6 | 22 | 32 | 32 | 5 | 2 |
| Google Gemma 4 26B | 0 | 1 | 8 | 13 | 13 | 5 | 2 |

## Where the turns went

- **Checking a good draft.** Muse Ember had a working program on turn one in 32 sessions. It submitted none on turn one. All 36 submitted successfully within five turns. Optimizing for immediate submission could penalize useful checking.
- **Repairing a program.** Nemotron had a verified first draft in 3 sessions and verified submissions in 32. On the second monthly visits run (T08), it repaired two compiler errors, passed its own tests, then failed during independent execution. The reference program passed on the same binary and fixture. The trace records the failing stage but cannot establish the cause. Two other sessions missed plan requirements and one reached the output token limit.
- **Repeating an error.** In 18 Gemma sessions, a tool returned the same error code it had already returned on the current source. This happened on 97 of 384 turns, including 73 with the parser code `E0002`. We counted each code once per later turn. The same code can have different causes or arguments. In the first expenses run, Gemma used all 20 turns on one unchanged draft. In the second, it tried 20 drafts. Neither finished.
- **Recovering after a bad start.** Gemma never produced a verified first draft, yet it finished 13 sessions successfully. Nine final submissions failed checking, four failed author tests, four missed plan requirements and six sessions exhausted the turn budget. On one of those six runs the agent produced no valid source action.

## Verified sessions by assignment

Each cell counts successes out of three. The low repeat count makes individual task differences useful for selecting test cases and weak evidence for ranking models.

| Assignment | Muse Ember 1.1 | Nemotron 3 Ultra | Gemma 4 26B |
|---|---:|---:|---:|
| T01 · CSV totals and quarantine | 3 | 3 | 0 |
| T02 · Custom tag, pure helper, optional default and rounding | 3 | 3 | 3 |
| T03 · PostgreSQL join_many and grain-safe summary | 3 | 3 | 0 |
| T04 · JSONL partitioned window functions | 3 | 3 | 2 |
| T05 · Roster upsert from staged JSONL | 3 | 3 | 0 |
| T06 · Filter staged courses | 3 | 2 | 1 |
| T07 · Deduplicate staged events | 3 | 3 | 0 |
| T08 · Month coarsening and small-group suppression | 3 | 2 | 2 |
| T09 · Pseudonymization and formula-sanitized private CSV sink | 3 | 3 | 2 |
| T10 · Pivot wider with optional cell default | 3 | 2 | 1 |
| T11 · Parameterized pipeline, union, distinct, and sort | 3 | 3 | 1 |
| T12 · Redaction, integer bucketing, and token validation | 3 | 2 | 1 |

## Next experiment

Change only the feedback after an unchanged draft repeats a diagnostic. Report which tool and code repeated, confirm that the file has not changed, and show how to supply replacement source in the next action. Keep the original privacy-filtered diagnostic and the same tools. Never reveal the grader's expected answer.

Start with expenses (T01) and the grain-safe join (T03), where all six Gemma runs exhausted the turn budget. Include tasks where the agent already succeeded as controls. Alternate the original and revised feedback in fresh sessions. Compare verified submissions by turn five and by turn twenty, repeated errors without edits, total turns, invalid actions and token cost. Check for regressions and repeat on held-out assignments before changing the default. If edits still reproduce the same diagnostic, investigate the specific parser failures with synthetic examples.

## What we measured

Each model received the embedded guide, one synthetic task, its public policy and schema lock, and the seven real MCP tool schemas. Each task started with empty conversation history in a fresh workspace. The agent could change one program, call several tools in a turn and decide when to submit. The grader checked each distinct draft **after** the conversation ended. The agent saw only its own synthetic checks and the MCP feedback.

A verified submission had to pass checking, formatter stability, an author test, task-specific plan checks and independent synthetic output comparison. A plan failure can mean an equivalent program was expressed differently. It does not establish a wrong business result. A draft that never reached the independent output check remains unverified.

The [session report](../eval/results/2026-12-12-agent-baseline.json) includes every scored turn, timing, diagnostic codes and usage without retaining source, tool arguments, raw replies, keys or input records. Verify coverage and recompute the summaries from the repository root.

```sh
python3 -B eval/agent_baseline.py eval/results/2026-12-12-agent-baseline.json
```

### Run conditions

- Dana 0.9.0-alpha at `c2378e1`, Linux x86-64 debug build. The report records SHA-256 digests of the pinned binary and guide. A build cache eviction interrupted a pilot. We rebuilt and copied the executable outside the cache before starting the scored sessions.
- The [evaluation protocol](EVAL-AGENTS.md) used 20 turns, 40 tool calls, 600 seconds and a requested cap of 4,096 output tokens per response. The host adapter supplied `max_tokens` and the provider defaults for sampling and reasoning. The runner now exposes the same cap through `--max-output-tokens`.
- OpenRouter model IDs were `meta/muse-ember-1.1:free`, `nvidia/nemotron-3-ultra-550b-a55b:free` and `google/gemma-4-26b-a4b-it`. Provider versions and routing can change. The workers ran independent sessions concurrently. The free routes shared a local pause of at least 3.15 seconds between request starts. Queueing counted against the time limit. Avoid comparing wall-clock speeds or treating these routes as controlled hardware.
- We selected routes for availability in a separate pilot. Google’s free route remained rate-limited. We retained 21 zero-response attempts separately under `excluded_sessions` and started all Gemma tasks afresh on the paid route. No scored task received feedback from a previous trial. A local worker stopped before saving NVIDIA T12 repeat two. We ran that cell again from scratch. Two attempts then ended with the adapter unavailable after two and four model turns respectively. We preserved both traces in `excluded_sessions` and repeated the cell with fresh history. Neither earlier attempt captured the finish reason. The scored run ended at the output limit and counts as a failure. Setup probes and pilots are outside the denominator.
- These 12 published tasks describe implementation details and include no private data. Three repeats share task wording and may share provider caches. This is a baseline for improving Dana's authoring loop. It cannot predict performance on held-out business requests, establish an absence of model training exposure or certify privacy in production.

**One trace correction.** The adapter initially classified the last NVIDIA response on T12 repeat two as unavailable because there was no usable text. A separate provider log recorded finish reasons and output tokens for that session (stop 703, stop 496, length 4096). The first two counts match the harness. We retained `original_status` and `original_turns`, added the third response from the log with `recovered_from_finish_log`, and scored it as `output_token_limit`. No time or input token count was imputed for that response. The updated adapter handles this case directly.

The paid Gemma calls used at most $0.327527 in [provider-reported usage](https://openrouter.ai/docs/guides/guides/usage-accounting) rounded up per call, including the $0.004598 pilot. The adapter used [provider price filters](https://openrouter.ai/docs/guides/routing/provider-selection) and reserved credit for outstanding requests. The other two model IDs used free routes. The report includes only scored usage in its model totals.
