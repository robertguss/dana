# Phase 1.5C · Why did payroll repairs run out of tokens?

12 December 2026 · Nemotron 3 Ultra · 6 matched repair pairs and 24 fresh payroll sessions

**Keep the revised table example and the corrected diagnostic. Keep the comparison limit at 4,096 output tokens.** The strongest lead for reducing repair work was showing a multi-column table with an optional value. With that example, all six starts verified by turn four. Two pairs verified only with the larger allowance, yet every successful response in those pairs fit under the smaller cap.

## Verified submissions

Each row covers six starts. Compare adjacent rows within one trial. The first two rows share their initial drafts. Every other start has an independent first draft. Turn numbers count from the initial request. Totals include unfinished jobs.

| Trial and condition | By turn 2 | By 3 | By 5 | By 20 | Turns | Tool calls | Drafts |
|---|---:|---:|---:|---:|---:|---:|---:|
| Repair · 4,096 tokens | 0 | 1 | 3 | 3 | 20 | 26 | 12 |
| Repair · 8,192 tokens | 0 | 3 | 4 | 5 | 23 | 34 | 15 |
| Compiler · original diagnostic | 1 | 3 | 3 | 4 | 20 | 22 | 11 |
| Compiler · corrected diagnostic | 0 | 0 | 1 | 2 | 22 | 28 | 10 |
| Guide · one column | 1 | 3 | 5 | 5 | 19 | 25 | 12 |
| Guide · two columns | 3 | 4 | 6 | 6 | 17 | 19 | 9 |

Every submitted job passed both author tools on its final revision and passed the independent grader. All 11 unfinished paths ended at the output limit. No pair was dropped.

## Response limit

All six initial drafts failed because a data row in a table literal had a different width from its header. The first diagnostic pointed to a bar five times and to a closing brace once. It did not identify which cell was wrong. In particular, the traces do not establish whether a model omitted an optional value.

**Keep the 4,096-token default for comparisons.** With a larger repair allowance, five of six starts verified, up from three. Both additional successes came in pairs where the larger limit went first. The longest responses in those two successful paths were 2,609 and 4,062 tokens. The only paths that actually used more than 4,096 tokens in a response were a pair that verified at both limits and one that verified at neither. Sampling and order could account for the difference. The larger allowance consumed more total turns, calls, time and output tokens.

## Diagnostic and guide

**Keep the corrected source location and counts for accuracy.** The compiler comparison gives no evidence of faster repair. With the same guide, four of six original starts and two of six revised starts verified. One original start already had a correct first draft. Of the starts with a row width error on the first draft, three of five original starts and two of six revised starts verified. The revised message still left agents struggling to fix the table.

**Show how to fill more than one column.** The old example showed only one field. With the compiler held fixed, four of six first drafts under that guide had a data row width error. None did under the revised guide. One revised-guide start missed the separator width and two had failing tests. All three repaired their jobs. The revised example used 9,234 output tokens across six starts, down from 22,410. The identical combination of corrected compiler and old guide verified two jobs in the compiler trial and five in the guide trial. That variation cautions against treating a small difference as an established effect.

## Usage and time

| Trial and condition | Input tokens | Output tokens | Mean seconds per start | Mean seconds excluding local wait |
|---|---:|---:|---:|---:|
| Repair · 4,096 tokens | 292,079 | 36,820 | 211.7 | 202.6 |
| Repair · 8,192 tokens | 339,999 | 44,617 | 242.3 | 231.5 |
| Compiler · original diagnostic | 289,220 | 30,078 | 139.9 | 128.3 |
| Compiler · corrected diagnostic | 328,508 | 37,825 | 135.7 | 121.7 |
| Guide · one column | 272,911 | 22,410 | 152.1 | 137.5 |
| Guide · two columns | 240,746 | 9,234 | 50.1 | 42.0 |

All 115 provider responses reported zero cost. Input totals include repeated history. Author time includes the tools and excludes independent grading. Subtracting local pacing still leaves provider load, network latency and concurrent work.

## What changed in the compiler

The [table parser](../crates/dana-core/src/frontend/parser_io.rs) used to count cells after consuming the last bar of a row and then report an error at the *next* token. That could be the opening bar of a valid row or the closing brace of the table. The separator check had the same problem.

We reproduced this by removing `none` and its following bar from the first input row of the [T02 reference](../eval/phase5_tasks_a.py). The original `check` tool pointed to line 17, the intact second row. The revised tool points to line 16, column 5 and gives this detail.

> In data row 1, expected 3 cells, found 2.

Both `check` and `test` now mark the opening bar of the offending logical row. The existing error code, headline, table example and acceptance rules are unchanged. The counts describe the agent's own literal before execution. They require no live data. The [Rust tests](../crates/dana-core/tests/frontend_grammar.rs) cover too many and too few cells, wrapped rows, separators, both fixture types and assertions. An [end-to-end evaluator test](../eval/test_agent_limits.py) checks the feedback on the synthetic example and that the trace omits its values.

## How to interpret the evidence

The three live trials used the public payroll assignment, the same guide, the same free Nemotron 3 Ultra route, the original instructions, whole-file replacement and no extra reminders. We kept the 20-turn, 40-call, 600-second session budgets. The trials overlapped. Each ran up to six pairs concurrently with a shared 3.15-second minimum interval between request starts. We alternated which condition went first. The grader checked drafts independently after each conversation. The agent never saw its results.

The [limit trial](../eval/results/2026-12-12-agent-limits.json) used the earlier binary throughout. Each initial response requested at most 4,096 output tokens. At the first eligible parser error, the evaluator resumed the original conversation twice in separate workspaces with the same draft, feedback and remaining budgets. Only the requested per-response limit changed. The model can sample different answers even with identical inputs. Each condition's totals include the shared work. The archive's overall usage counts it once.

The [diagnostic trial](../eval/results/2026-12-12-agent-width.json) used independent starts from turn one at 4,096 tokens per response with either the original or revised binary. The first drafts can differ before any diagnostic is shown. Compare results within each trial. Do not add the apparent benefits of a higher limit and a different diagnostic.

The [guide trial](../eval/results/2026-12-12-agent-table-guide.json) used the revised diagnostic in both conditions. We replaced the single-column purchase fixture in the embedded guide with a two-column fixture that includes a present value and `none` for an optional field. The example explains that neighboring cells share a delimiter. The payroll task, policy, lock, 4,096-token cap and grading rules stayed fixed. As in the diagnostic trial, each condition started with an empty workspace.

A verified submission must pass independent plan checks and synthetic output comparisons. The evidence covers a single model on a previously studied task. The older sessions lack parser categories, so we cannot infer their errors from the new runs. This does not explain the earlier silent wrong payroll result.

## Verify offline

The reports contain fixed parser labels, budgets, usage, grades and tool traces. They omit source, arguments, raw replies and diagnostics. The following commands verify the stored grades and summaries for consistency. They cannot rerun a grade on discarded source.

```sh
PYTHONPATH=eval python3 -B - <<'PY'
import json
from pathlib import Path
from agent_checks import verify_report as verify_builds
from agent_limits import verify_report as verify_limits

def load(trial):
    return json.loads(Path(f"eval/results/2026-12-12-agent-{trial}.json").read_text())

limits, width = load("limits"), load("width")
verify_limits(limits)
verify_builds(width)
guide = load("table-guide")
verify_builds(guide)
assert not guide["simulated"]
assert width["candidate_binary_sha256"] == guide["binary_sha256"]
assert not limits["simulated"] and not width["simulated"]
assert limits["guide_sha256"] == width["guide_sha256"] == width["candidate_guide_sha256"]
assert limits["binary_sha256"] == width["binary_sha256"]
assert limits["model"] == width["models"][0]["model"]
print(limits["summary"]["parser_errors"], limits["summary"]["verified_pairs"])
for trial in (width, guide):
    print(trial["models"][0]["summary"]["verified_pairs"])
PY
```
