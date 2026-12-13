# Phase 1.5 · Helping agents deliver the requested output

13 December 2026 · Public synthetic regression tasks · OpenRouter free routes

**Keep the stdout example in the embedded guide.** On the six jobs where Nemotron previously missed a destination, verified submissions rose from 4 to 9 in 12 starts. Total authoring turns fell from 59 to 44 and edits from 21 to 2. These jobs were selected because they were difficult in the [held-out study](AGENT-HELDOUT.md). This is a targeted retest. A new set of assignments is needed to assess generalization.

## One sentence in the guide

The [reference](REFERENCE.md) now shows `sink out = stdout from result` beside the rule for sinks. Both the CLI and MCP guide include it. The comparison runner verifies that removing this one sentence restores the previous guide exactly. It also uses the corresponding binary for each session so a later guide call returns the correct version.

Each row below covers 12 fresh sessions of Nemotron 3 Ultra. Completion counts are cumulative. Totals include failures. Calls count tools requested by the author. An edit is a changed write after the first one.

| Condition | By turn 3 | By 5 | By 20 | Turns | Calls | Edits | Missing stdout | Wrong output | Execution failure |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Original guide | 1 | 3 | 4 | 59 | 76 | 21 | 6 | 1 | 1 |
| With example | 6 | 8 | 9 | 44 | 40 | 2 | 0 | 2 | 1 |
| Example and plan inspection | 5 | 9 | 10 | 46 | 47 | 5 | 0 | 2 | 0 |

Across matching task and repeat positions, six verified only with the example, one only with the original, three with both and two with neither. Successful submissions took a median of four turns with the original and three with the example. These are independent starts with different drafts. The experiment cannot tell us that an individual failed draft would have been repaired faster.

All 36 final submissions passed both author checks. The independent grader caught six plans with too few destinations, five mismatches on prior inspections (T17), and execution failures on latest readings (T14, original) and pack lookup (T18, example). The execution failures remain unresolved. The 13 host inspections with the example found every checked revision had the required number of outputs. No reminder was delivered. The one extra verification in this condition cannot be credited to a reminder.

The six tasks are T14, T17, T18, T19, T21 and T24. For the first repeat, each task used a different permutation of the three conditions. The second reversed each order. Six workers ran blocks concurrently, with conditions sequential inside each block. Each session had 20 responses, 40 agent-requested tool calls, 600 seconds including queueing and 4,096 output tokens per response. We retained full history and whole-file replacement throughout.

## Why did prior inspections fail?

The original request asked to append “previous (optional date)” to the input columns. All five T17 jobs that reached output comparison in the first experiment had a CSV header mismatch. The other job omitted a destination. A header mismatch alone tells us nothing about the remaining rows.

For a separate follow-up, the grader recorded whether **only the last header cell differed** after parsing CSV, with all other header cells and all parsed data rows identical in order. We kept the example guide and added one sentence to the request in one condition, “The exact stdout header must be unit,day,score,previous.” Four pairs alternated which condition went first. Each start was independent. Neither condition had destination feedback.

| Request | Verified by turn 3 | By 5 | By 20 | Turns | Calls | Edits | Only last header cell differed |
|---|---:|---:|---:|---:|---:|---:|---:|
| Original | 0 | 0 | 0 | 17 | 15 | 3 | 4 |
| Explicit header | 3 | 4 | 4 | 13 | 12 | 0 | 0 |

State exact column names and order in future assignments. The evidence points to naming ambiguity in these fresh runs. No change to window semantics is warranted. We cannot retroactively classify the two mismatches in the earlier held-out study. Its archived traces lack the new categories. All experiments still require exact output bytes to pass, even if parsed text matches. No model receives a mismatch category, grading data or partial credit.

## Do reminders help when a sink is actually missing?

We followed up with 12 more pairs using the original guide in both conditions. Each task ran twice, with the order reversed the second time. The only intervention was [opt-in destination feedback](EVAL-AGENTS.md#check-requested-stdout-destinations) on one side. Compare within this trial. It ran later and had a different control result.

| Original guide | By turn 3 | By 5 | By 20 | Turns | Calls | Edits | Submitted with missing stdout |
|---|---:|---:|---:|---:|---:|---:|---:|
| Without reminder | 1 | 7 | 7 | 60 | 75 | 20 | 3 |
| With reminder | 0 | 5 | 8 | 62 | 77 | 22 | 0 |

The host inspected 17 revisions. Five lacked a required output and triggered a reminder. Three led to verified submissions, one fixed the destination but got the last column name wrong and one stopped at the output token limit with the omission unresolved. A missing sink in an unfinished draft does not count as a submitted plan failure. Two further starts with reminders enabled ended with a wrong last header cell and a check failure. The control had one execution failure on T14 and one wrong last header cell on T17 in addition to the three missing sinks.

Keep reminders optional. The host can identify this failure before submission, but five warnings give little evidence about overall completion. Three pairs succeeded only with reminders and two only without. This trial showed no reduction in total authoring turns or edits.

## Can Flint write a known-good file?

We used public task T06, a course filter. All four conditions asked Flint v1.1 to write on turn one, check and test together and submit if both passed. The copy conditions included the complete reference program. Brief conditions omitted the initial guide while retaining the guide tool. Four repeats rotated condition order. We allowed four turns per session to measure file delivery, with the same per-response, tool and time budgets as the destination trials.

| Request | Starts | Wrote a file | Verified | Empty at token limit | Turn limit | Turns | Calls |
|---|---:|---:|---:|---:|---:|---:|---:|
| Author, full guide | 4 | 0 | 0 | 4 | 0 | 4 | 0 |
| Author, brief | 4 | 0 | 0 | 2 | 2 | 12 | 6 |
| Copy, full guide | 4 | 0 | 0 | 4 | 0 | 4 | 0 |
| Copy, brief | 4 | 1 | 1 | 3 | 0 | 5 | 2 |

Thirteen starts ended after a response reported 4,096 output tokens and no usable text. This occurred even with a supplied solution. Two more used four turns without writing a file. Together those two produced four non-JSON replies and two JSON objects lacking a source field that failed action validation. One brief copy attempt wrote the exact file, ran both tools and submitted on turn two. That demonstrates the route can use the protocol. The data do not identify how the provider allocated its output tokens or establish that a shorter guide improves authoring.

Before counting this route as evidence about Dana syntax, compare response limits on the same copy task with the same short request. Keep the original cap for cross-model comparisons. For the next authoring evaluation, specify exact destination schemas and test the guide on fresh tasks.

## Verification and usage

The [guide comparison](../eval/results/2026-12-13-destinations.jsonl), [header follow-up](../eval/results/2026-12-13-columns.jsonl), [reminder comparison](../eval/results/2026-12-13-reminders.jsonl) and [Flint calibration](../eval/results/2026-12-13-calibration.jsonl) contain settings and restricted traces. Run these offline from the repository root. The tests need the debug binary and [grader prerequisites](EVAL-PHASE5.md).

```sh
python3 -B eval/destination_report.py
python3 -B eval/test_agent_destinations.py
```

The [comparison runner](../eval/agent_destinations.py) takes `--original` and `--example` binaries for the guide comparison. Add `--reminders` to use the original guide on both sides, or replace `--original PATH` with `--columns` for the header trial. The [calibration runner](../eval/agent_calibration.py) takes the example build as `--binary`. Each requires a trusted `--adapter` and fresh `--output` path. The original build came from `ea5cc33`. Both builds used the same compiler source. The runner checks the guide difference before running the guide and reminder comparisons.

The four studies recorded 84 starts, 326 responses, 350 author calls and 30 separate plan inspections. All starts are included. The shared [free adapter](../eval/heldout_free.py) paced requests at least 3.15 seconds apart and rejected nonzero prices and route changes. Four calibration workers ran concurrently with parts of the Nemotron studies. The provider reported 4,400,051 input tokens, 243,102 output tokens and US$0. No paid fallback was used. The archives omit model text, source, tool arguments and output values. They support recomputing counts and checking trace consistency without re-executing a model's original program.
