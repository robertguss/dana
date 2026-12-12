# Phase 1.5C · Can a stalled agent recover?

12 December 2026 · Gemma 4 26B · 48 authoring sessions and 18 isolated repairs

**Keep the repeated reminder off by default.** It produced fewer invalid actions, yet the agent spent more turns and finished one fewer job. The compiler now shows a valid example for malformed test tables. The trials give no evidence that this example reduced turns to a verified submission.

## Authoring results

Each row covers 12 fresh sessions. Compare each change with its own control. Verification counts are cumulative. Turn totals include failed sessions.

| Trial | Verified by turn 5 | Verified by turn 20 | Total turns | Repeated diagnostics | Invalid actions | Cost (USD) |
|---|---:|---:|---:|---:|---:|---:|
| Reminder control | 2 | 5 | 155 | 40 | 19 | 0.136459 |
| Reminder enabled | 2 | 4 | 169 | 87 | 6 | 0.168068 |
| Table control | 1 | 5 | 158 | 65 | 14 | 0.146107 |
| Table example enabled | 3 | 5 | 147 | 44 | 16 | 0.136924 |

**Reminder.** Both groups used the same compiler. The experimental runner kept the original tool feedback and added a reminder showing how to replace the whole file after the same tool returned a diagnostic again on unchanged source. Nine sessions generated 85 reminders. The agent still repeated parser error `E0002` on 78 turns, up from 35 in the control.

**Table example.** Both groups ran with reminders off. The compiler change adds a static example and explains row boundaries, column counts and separators. It preserves the syntax, error codes and spans. Only three sessions triggered the example. Two T03 sessions triggered it on 19 turns each and one T04 session triggered it once. All three failed. All five successes occurred without triggering it, so the lower turn total cannot be attributed to seeing the example.

Repeated diagnostics count each Dana error code once per later turn if the same tool already returned it on the current source. Edits reset the count. The same code can describe different problems. The table excludes non-diagnostic failures such as the 13 repeated unauthorized calls in the reminder control. A hint recorded on a final tool response may never reach another model turn.

## Can the model repair the syntax in isolation?

We gave the same model a fresh conversation, the guide, a synthetic readings job with one defect, and its `check` diagnostic. The job omitted the table keyword, a column separator or the last row's closing pipe. Each defect ran three times per condition. The two diagnostics differed only by the appended hint. The model had one response to return the corrected job.

**All nine repairs per condition matched the original after formatting and passed Dana tests.** This exercise left no room to measure improvement. It shows that the model could fix these three examples in isolation. The examples were constructed separately from the stalled drafts, so this comparison cannot identify why the full sessions failed.

## Evidence and limits

- We chose T01 and T03 because all six Gemma sessions stalled in the [baseline](AGENT-BASELINE.md). T02 and T04 provided five previous successes out of six. Each condition ran three fresh sessions per task. We alternated the order within pairs and used separate controls. These are public synthetic tasks selected using earlier outcomes. One model and three repeats cannot establish general effectiveness.
- The [authoring protocol](EVAL-AGENTS.md) used OpenRouter model `google/gemma-4-26b-a4b-it`, the same guide, policies, locks and independent grading, 20 turns, 40 tool calls, 600 seconds and up to 4,096 output tokens per response. All 48 sessions are included. Control binaries came from `ba7c6c1`. The provider can vary routing and sampling.
- The [trial record](../eval/results/2026-12-12-agent-feedback.json) contains the binary and guide digests, per-turn traces, summaries, synthetic repair seed and repair outcomes. Parser labels in `expected` come from a fixed list or fall back to `other`. No model-generated source, raw replies, tool arguments or private records are retained. Repair case numbers index the zero-based `edits` list. Apply the edit once to the original seed. The fields `same` and `tested` record format equality and test success.
- Provider usage rounded up per call was $0.587558 for authoring and $0.014285 for isolated repairs. Including the baseline and its pilot, the total was at most $0.929370 of the authorized $2.

## Next experiment

At the first repeated diagnostic on unchanged source, start two continuations from that exact draft in a synthetic workspace. Give one the full conversation and the other a fresh request containing the same business task, guide, policy, lock, tools, current source and filtered diagnostic. Give both the same remaining budget. Keep independent grading hidden from both.

Measure whether the next turn changes the source and clears the diagnostic, then whether the final submission verifies within the original budget. Track new errors, wrong submissions, turns and cost. Repeat any promising change across model families and held-out assignments before changing the default.
