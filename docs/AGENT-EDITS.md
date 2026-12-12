# Phase 1.5C · Can agents fix a draft with one targeted edit?

12 December 2026 · Gemma 4 26B · 12 starts, eight stalls, five complete pairs

**Keep targeted editing experimental.** No model applied a fragment successfully in the five complete pairs. We measured what happened when the option was available. The sample cannot establish whether using it saves turns.

## What happened

| Outcome across five complete pairs | Whole file only | Fragment option available |
|---|---:|---:|
| Edited on the next turn | 2 | 3 |
| Edited at any point after the stall | 2 | 5 |
| All triggering calls passed on the next turn's edit | 0 | 0 |
| Verified submission by turn 5 | 1 | 0 |
| Verified submission by turn 20 | 1 | 1 |
| Total turns after the split | 52 | 54 |
| Cost after the split (USD) | 0.060234 | 0.063171 |

Both paths finished T04 repeat one, the partitioned window task. The two expenses pairs and two join pairs did not finish successfully. Two fragment requests in the complete pairs were rejected as invalid. The trace cannot distinguish an empty match string, an unchanged result or a result outside the source limits. All accepted revisions in those pairs were whole-file replacements.

The experimental path of T04 repeat two applied two fragments, encountered one ambiguous match and two invalid requests, then exhausted its turn budget. The control was interrupted, so neither path contributes to the table.

**Independent checks caught a wrong output before the split.** T02 repeat two submitted a payroll job on turn three. Its own tests passed, but the private Parquet report differed from the independent fixture. On the same compiler the reference solution passed, and a known mutation that admits zero net pay passed its own tests but failed the report comparison. That mutation demonstrates the grader's behavior. The submitted program was not retained, so the precise cause remains unknown. The other three starts without a stall ended in one verified submission, one check failure and one turn limit.

## How to interpret the evidence

- We ran [the edit protocol](EVAL-AGENTS.md#compare-targeted-edits-with-whole-file-replacement) with three starts each on T01–T04, the previous compiler and guide, and OpenRouter model `google/gemma-4-26b-a4b-it`. Four workers ran independent starts. After the first repeated diagnostic, both continuations received the full history, identical draft, policy, lock, tool feedback and remaining budgets. Only the experimental path received instructions for the additional edit action. We alternated order by task and repeat.
- Each path had 20 turns, 40 tool calls and 600 seconds including the shared history, with a 4,096 output token cap per response. The [trial record](../eval/results/2026-12-12-agent-edit.json) contains every start and both sides of each split. Five HTTP 402 responses interrupted T03 repeat three and T04 repeats two and three. The separate free-route availability check returned HTTP 429. The study is incomplete. Excluding interrupted pairs can favor shorter sessions.
- A regression test caught an error in the original comparison of parser messages. The tool used escaped line breaks, so the comparison included the displayed source. The runner now compares just the diagnostic header. The archive preserves the original comparison as `same_rendering`. A different error code rules out the same diagnostic, and an identical rendering confirms it. Two experimental revisions returned `E0002` with different renderings. Their original headers cannot be reconstructed, so `same_site` is null and `unknown_site` counts them. In the other experimental parser replay, the original line was unchanged and the same diagnostic returned. This correction has no effect on verification, tool success or turn counts.
- Responses with usage data cost $0.237769 rounded up per call, including partial runs. Earlier trials accounted for $1.399632. We kept a $0.032 reservation for each of the five rejected requests with no usage record. The resulting conservative upper bound is $1.797401 of the authorized $2. These reservations are not confirmed charges.

Recompute the summary offline from the repository root.

```sh
PYTHONPATH=eval python3 -B - <<'PY'
import json
from pathlib import Path
from agent_recovery import summarize

report = json.loads(Path("eval/results/2026-12-12-agent-edit.json").read_text())
assert summarize(report["starts"], "edit") == report["summary"]
PY
```

## Next experiment

The offline tests restored all 12 reference programs by reversing one known mutation per task. These tests supplied the correct fragments directly. Next, give a model short synthetic drafts with a single known defect and measure whether it can identify a unique match, issue a valid edit and pass independent verification. Record empty matches, unchanged replacements and size failures separately without retaining source. Then repeat the paired test on real stalls before deciding whether to offer edits by default.
