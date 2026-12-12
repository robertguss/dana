# Phase 1.5C · Does explicit guidance save turns on complete jobs?

12 December 2026 · Muse Ember 1.1 and Nemotron 3 Ultra · 48 independent starts

**Keep the current default and repeat the payroll comparison.** Every one of the 99 drafts already requested both `check` and `test` on the turn it was written. All 45 verified submissions passed both tools on the final revision and arrived one turn after the first working draft. The opportunity here is getting to a working draft sooner.

| Model and instruction | Verified by turn 2 | By 3 | By 5 | By 10 | By 20 | Total turns | Tool calls | Drafts checked together |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Muse Ember · original | 12 | 12 | 12 | 12 | 12 | 24 | 24 | 12/12 |
| Muse Ember · combined | 11 | 12 | 12 | 12 | 12 | 25 | 24 | 12/12 |
| Nemotron · original | 0 | 0 | 5 | 8 | 9 | 62 | 92 | 39/39 |
| Nemotron · combined | 0 | 3 | 7 | 12 | 12 | 58 | 83 | 36/36 |

Each row covers 12 starts. Every submitted job passed independent grading. Three sessions ended without submission. All 24 pairs completed with available infrastructure. No starts were dropped.

**The entire difference in final completion came from Nemotron on payroll.** All six payroll starts returned parser error `E0002` on their first draft. With the original prompt, all three reached the 4,096-token response limit without producing a second draft. With explicit guidance, all three fixed the job on the second draft and submitted on turns 3, 3 and 4. Two original sessions and one guided session repeated the checks on unchanged source. Three pairs on one task warrant a repeat before changing the default. The traces do not explain why the response limit was reached.

| Model and instruction | Input tokens | Output tokens | Mean seconds per start | Mean seconds excluding local wait |
|---|---:|---:|---:|---:|
| Muse Ember · original | 308,369 | 35,985 | 29.4 | 15.3 |
| Muse Ember · combined | 323,037 | 38,328 | 30.9 | 16.2 |
| Nemotron · original | 909,754 | 46,075 | 112.4 | 81.9 |
| Nemotron · combined | 844,148 | 39,584 | 97.0 | 68.1 |

Both tables include unfinished starts. Token totals include repeated conversation history. The provider reported zero cost for all 169 responses. Author time includes the adapter and tools and excludes independent grading. We paced request starts at least 3.15 seconds apart. Removing that local wait still leaves network delay, provider load and concurrent work in the timings.

The [payroll repeat and guide trials](AGENT-GUIDE-TRIALS.md) followed up on both findings. The payroll advantage did not repeat.

## Where the turns went

Muse Ember wrote a working first draft on every start. In one join session it sent an invalid action before writing. That accounts for its one additional turn. The original example already elicited both checks on every draft from both models. In the [isolated repair study](AGENT-FRAGMENTS.md) the extra guidance also introduced a combined example. Those sessions began with a faulty file and required fragment edits. Pooling them with complete jobs would hide these differences.

For reducing revisions, focus on the join job. Of 54 failed Nemotron drafts, 29 reported `E0101`. The six join starts alone produced 15 of these. Repeated `E0101` codes on successive revisions can represent different mistakes. In a separate offline probe we changed one thing at a time in the [T03 reference](../eval/phase5_tasks_a.py). All six changes produced `E0101`.

| Synthetic change | Reported problem |
|---|---|
| Change the join key to `.studnt_id`, the group key to `.prog` or the sum input to `.hours` in separate runs | Unknown column |
| Name the second aggregate `headcount` | Duplicate aggregate name |
| Join with `registrations` | Unknown table reference |
| Pass `student` to `fake_db` | Unknown source |

These are examples of ambiguity. The live traces cannot identify which of these, if any, happened. Record a small set of fixed diagnostic categories with an unknown fallback, excluding identifiers, snippets and messages. Then repeat the join job and measure how often the same category recurs on the next revision. Use that evidence to select one guide or diagnostic change to test. Keep independent grading and count unfinished jobs.

The grader now records [fixed plan failure reasons](EVAL-AGENTS.md#compare-combined-checks-on-full-assignments). We tested a missing sink and an extra output against the synthetic references. The earlier window and payroll failures remain unexplained because those sessions lack the necessary evidence.

## What changed

The [full assignment runner](EVAL-AGENTS.md#compare-combined-checks-on-full-assignments) gives the agent the assignment, policy, lock, guide and tool schemas. Every start has a fresh conversation and workspace. The original system message already shows a write with both checks. The additional instruction asks for both on each write, submission on the following turn if the job is satisfactory and no redundant successful check. Neither condition offers fragment editing. The grader runs after the conversation and withholds its results.

We paired independent starts by model, task and repetition. Each free OpenRouter route ran both conditions three times on each of T01 expenses, T02 payroll, T03 joins and T04 windows. We alternated which condition ran first across tasks, repetitions and models. Both starts in a pair ran in sequence. Up to six pairs ran concurrently using the same Dana binary and guide. The CLI runs pairs serially. Each start allowed 20 responses, 40 tool calls and 600 seconds. We requested 4,096 output tokens per response.

The [trace archive](../eval/results/2026-12-12-agent-checks.json) records model IDs, prompt hashes, binary and guide digests, budgets, grades and tool events. It omits source, diagnostics text and model replies. These four public tasks have been used in earlier experiments. Repeated runs can vary with sampling, routing and provider load. They measure behavior on familiar evaluation tasks and cannot establish performance on unseen work.

## Verify offline

From the repository root, check the schedule, budgets, prompt hashes, revision numbers and summaries. This recomputes counts from the archived grades. The original sources were discarded, so this cannot rerun the grader on the submitted programs.

```sh
PYTHONPATH=eval python3 -B - <<'PY'
import json
from pathlib import Path
from agent_checks import verify_report

report = json.loads(Path("eval/results/2026-12-12-agent-checks.json").read_text())
verify_report(report)
for model in report["models"]:
    print(model["model"], model["summary"]["verified_pairs"])
PY
```
