# Phase 1.5C · Can agents repair a known defect with a fragment?

12 December 2026 · Muse Ember 1.1 and Nemotron 3 Ultra · public synthetic jobs

**Running both checks in one turn is worth testing on complete jobs.** In the isolated trial, 33 of 36 sessions with the extra instruction submitted a verified repair within two turns, up from 14 of 36. The number with a working draft by then moved from 33 to 34. Most of the gain came from submitting a solution that already worked.

| Model and instruction | Working by turn 2 | Submitted and verified by turn 2 | By turn 3 | Total turns | Tool calls |
|---|---:|---:|---:|---:|---:|
| Muse Ember · original | 15 | 12 | 14 | 36 | 19 |
| Muse Ember · combined checks | 16 | 16 | 16 | 35 | 33 |
| Nemotron · original | 18 | 2 | 17 | 52 | 34 |
| Nemotron · combined checks | 18 | 17 | 18 | 37 | 36 |

Each row covers 18 independent starts, three per defect. Totals include unfinished sessions. All 65 verified submissions matched the reference text exactly. Both models used the fragment action successfully, including on the payroll job that passes its own tests while producing the wrong output.

**The tradeoff was more tool calls.** The new instruction used 72 model turns and 69 tool calls across both models. The original used 88 turns and 53 calls. The instruction saved one model response in many sessions by requesting checks together. Counting model turns and tool calls as the same unit would obscure the difference. The provider reported zero cost on all scored responses.

**The remaining failures were concentrated.** In the original condition each model fixed a missing table keyword on turn one in one session, then ran out of turns without submitting. The five other failures all involved Muse Ember repairing a join table separator. Three under the original instruction and two under the new one reached the output limit without a usable answer. We retained the reported usage, including four responses reporting 4,198 to 4,209 output tokens against a requested maximum of 4,096. The traces do not explain that discrepancy.

## Isolated repairs

Each start supplied an existing job with one defect. Both models had the original assignment, draft, policy, lock, guide, available tools and the initial `check` result. The host withheld the correct fragment, reference program, independent grades and hidden fixtures. The [repair runner](EVAL-AGENTS.md#isolate-the-edit-action) required fragment edits and allowed three turns. The independent grader checked each revision, including any working draft the model never submitted.

| Job | Defect | How the starting draft failed |
|---|---|---|
| Expenses | Missing `table` in a file fixture | Compiler check |
| Expenses | Misspelled amount in a sum | Compiler check |
| Payroll | Included zero net pay | Independent output comparison |
| Payroll | Wrong bonus field in a helper call | Compiler check |
| Student credits | Missing separator in a three-column table | Compiler check |
| Student credits | Counted enrollments instead of distinct students | Offline test |

The payroll filter is a known mutation of the reference solution. It tests a failure mode of the [previous study](AGENT-EDITS.md). We do not know what caused the earlier model's output mismatch.

## Conditions and limits

The original instruction showed an edit followed by `check`. An early trace showed a working edit on the first turn and no submission by the deadline. We added an example requesting `check` and `test` together, followed by submission if satisfied. The original runs began first and continued while the second condition ran. Each start had a fresh workspace and conversation. This was an exploratory intervention chosen after seeing initial failures. Timing, sampling and shared provider caches could affect the comparison.

The models were OpenRouter `meta/muse-ember-1.1:free` and `nvidia/nemotron-3-ultra-550b-a55b:free`. We limited provider prices to zero and spaced request starts at least 3.15 seconds apart across workers. Queueing counted against the time limit. Each response requested up to 4,096 output tokens. All prompts used the same compiler and guide as the preceding trial. Only public synthetic tasks were sent. These are familiar assignments selected to isolate the edit action. They do not measure generalization to new business requests.

The [trial record](../eval/results/2026-12-12-agent-fragments.json) contains all 72 sessions. We recomputed the same summaries for both conditions after adding the counts for working drafts and combined checks. Verify the coverage, starting grades, applied edits, turn budgets and summaries offline from the repository root.

```sh
PYTHONPATH=eval python3 -B - <<'PY'
import json
from pathlib import Path
from agent_fragments import verify_report

data = json.loads(Path("eval/results/2026-12-12-agent-fragments.json").read_text())
for report in data["reports"]:
    print(report["model"], report["batch_guidance"], verify_report(report))
PY
```

## Full authoring follow-up

The original Gemma free route returned HTTP 429 on two availability checks. We left the earlier interrupted pairs intact and ran a [separate Nemotron study](../eval/results/2026-12-12-agent-edits-nemotron.json) under the [optional edit protocol](EVAL-AGENTS.md#compare-targeted-edits-with-whole-file-replacement). This used the original authoring instructions without the new combined check advice. Each of T01–T04 received three fresh starts. Of 12 starts, six submitted verified jobs by turn five and nine by turn ten. All starts together used 60 turns. **None repeated a diagnostic on unchanged source before the deadline.** The optional action was never offered, so these runs give no paired estimate of its effect.

The third payroll attempt reached the output limit. Two window jobs passed their own tests and failed the independent plan check. We separately verified that the reference passes and that adding an extra stdout sink for rejected rows passes the author tests but fails the one-sink requirement. This is one possible explanation. The traces identify the stage alone, so they cannot establish which requirement the model missed.

The first four jobs ran sequentially. We dispatched the other two repetitions concurrently with the same pacing and budgets. A local worker exited with status 143 during the third repetition. We kept the completed first and second repetitions and restarted all four unfinished sessions with fresh histories. Eight provider responses from the interrupted attempts had no completed session trace and are outside the 12 scored starts.

## Next experiment

Compare the combined check instruction with the original on complete jobs from the first turn. Alternate the order and use independent starts with the same budgets. Include every start, even if no diagnostic repeats. Track submissions by turn, total tool calls, time, token use and wrong outputs. Keep the fragment action separate so the experiment changes one thing.
