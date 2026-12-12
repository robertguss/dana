# Phase 1.5C · Does fresh context help a stalled agent?

12 December 2026 · Gemma 4 26B · 24 starts across four public synthetic tasks

**Keep the full conversation by default.** Fresh context prompted more immediate edits. The edited programs usually still failed, and the agent took more turns overall. This small trial gives no reason to reset a conversation automatically.

## What changed

We started each assignment once. When an allowed tool repeated a Dana diagnostic code on unchanged source, we paused the session and continued twice in separate workspaces. One continuation preserved the full history. The other started with a fresh message containing the assignment, guide, tool schemas, policy, lock, current draft, names of the last tools and their filtered responses. The system instructions were identical. Each path inherited the same remaining time, turns and tool calls. The agent received no reminder or grader feedback.

## Results

Fifteen starts reached the trigger. Of the nine that never triggered, four submitted verified jobs and five submitted jobs that failed checking. We counted each shared history once. The 15 matched pairs used 77 turns before the split.

| Outcome across 15 paired starts | Full history | Fresh context |
|---|---:|---:|
| Edited on the next turn | 5 | 12 |
| All triggering calls passed on that edit | 1 | 0 |
| A triggering call returned a different error on that edit | 3 | 3 |
| Verified submission by turn 5 | 0 | 0 |
| Verified submission by turn 10 | 2 | 0 |
| Verified submission by turn 20 | 2 | 1 |
| Turns after the split, including failures | 174 | 199 |
| Cost after the split (USD) | 0.195099 | 0.194282 |

Both paths verified T04 repeat four. Only full history verified T04 repeat two. Neither path verified the other 13 pairs. **Only one pair differed in final success.** This is weak evidence about which approach works better. The single immediate repair that passed its triggering check later failed the agent's tests.

The clearest example came from T03, the grain-safe join. All six starts stalled on parser code `E0002`. With full history, none made another edit. With fresh context, five edited immediately. All five edits still produced `E0002`, and neither approach finished any of the six jobs. A repeated code can refer to a different error or location. We cannot infer that each edit left the original defect in place.

## Evidence and limits

- The [recovery protocol](EVAL-AGENTS.md#compare-two-ways-to-recover-from-a-stall) uses 20 model responses, 40 tools and 600 seconds per path. The provider cap was 4,096 output tokens per response. Time spent grading and running the other continuation was excluded. We alternated which continuation ran first by task and repeat.
- All 24 starts completed without unavailable infrastructure. The 106 initial responses cost $0.080881. With both continuations the study cost $0.470262, bringing the cumulative upper bound to $1.399632 of the authorized $2, rounded up per call.
- We used OpenRouter model `google/gemma-4-26b-a4b-it` with the same guide and table diagnostic as the [previous trial](AGENT-FEEDBACK.md). Six workers ran independent starts concurrently. Provider routing, sampling, caching and latency can vary. The [recorded results](../eval/results/2026-12-12-agent-recovery.json) include compiler and guide digests, trace metadata, grades and usage. Drafts, model replies, tool arguments and diagnostic text stayed out of the report.
- T01 and T03 were selected because this model had struggled on them. T02 and T04 supplied comparison tasks. Only sessions that stalled with a turn remaining qualify for the paired comparison. Six repetitions of each public assignment with one model cannot establish the effect on other workloads or model families. The fresh request also makes the latest draft explicit, so this experiment cannot isolate the effect of dropping history from that of showing the draft again.

## Next experiment

Test a smaller edit on the same stalled draft. Give one continuation the existing whole-file replacement action. Give the other an additional option to replace one exact, unique fragment of its own `job.dana`. Reject ambiguous or missing matches without writing anything. Keep the guide, history, permissions, grader and remaining budgets fixed.

On synthetic tasks, record whether the edit touched the reported location and whether the same parser expectation returned there. Retain only categories and counts. Then compare verified submissions, total turns, wrong outputs and cost. A higher edit rate alone should never qualify a change for rollout.
