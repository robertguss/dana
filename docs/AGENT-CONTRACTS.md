# Phase 1.5 · Do structured output requirements help?

13 December 2026 · Eight unfamiliar synthetic assignments · 64 starts and eight follow-up sessions

**Give agents exact requirements. Keep the choice of prose or JSON open.** With the same names, types, destinations and order, prose verified 28 of 32 starts and structured requests verified 26 of 32. The median successful submission took three responses in both conditions. JSON used four fewer responses overall, with two fewer successes and four more edits. These small samples do not establish that either representation is better.

Both formats come from a single [host specification](../eval/output_contract.py). Use the [offline rehearsal](EVAL-AGENTS.md#rehearse-an-explicit-output-contract) to try either. The contract describes requested effects. Only policy, lock and export approvals can authorize them.

## Verified submissions

Counts are cumulative. Each model row has 16 starts. Turns, calls and edits include failures. An edit is a changed draft after the first write.

| Model and format | By turn 3 | By 5 | By 20 | Median turn on success | Turns | Calls | Edits |
|---|---:|---:|---:|---:|---:|---:|---:|
| Nemotron · prose | 4 | 10 | 14 | 4.5 | 70 | 73 | 10 |
| Nemotron · JSON | 6 | 10 | 13 | 4 | 63 | 73 | 12 |
| Muse · prose | 14 | 14 | 14 | 2 | 35 | 37 | 3 |
| Muse · JSON | 11 | 13 | 13 | 2 | 38 | 40 | 5 |
| Both · prose | 18 | 24 | 28 | 3 | 105 | 110 | 13 |
| Both · JSON | 17 | 23 | 26 | 3 | 101 | 113 | 17 |

Of 32 matched positions, 26 verified in both conditions, two only in prose and four in neither. Among the 26 dual successes, JSON took fewer turns nine times, prose five times and 12 tied. The starts were independent. A matched position shares a task, model and repeat number. It does not share a draft.

All 54 verified jobs matched their independent output fixtures. No submitted plan failed the new destination, column or type checks. Ten sessions still failed.

- **Eight plans lacked a filter.** Every T32 submission passed both author checks and met the output schema. None had the required `where` step. A plan rejection stops grading before execution, so those eight outputs are unknown.
- **One execution failed.** Nemotron's first JSON start on T25 passed both author checks. The independent run failed. The trace lacks source and stderr, so the cause remains unresolved.
- **One submission broke a working draft.** Muse's first JSON start on T28 checked and tested a verified draft on turn one, then replaced it during submission. The new table separator had the wrong width. The grader scored the submitted revision. A useful next tool trial would warn about replacing an already checked version without rechecking.

## Follow-up on which workers belong in the report

T32 said “Keep nonnegative balances.” The reference excludes workers with negative remaining days. We ran a separate [probe](../eval/contract_filter.py) on Muse with the same structured schema, changing the row instruction to “Exclude workers whose remaining days are negative. Include workers with zero remaining days.” The remaining wording was adjusted for grammar. Four pairs alternated which version went first. All eight sessions were fresh.

| Instruction | Verified by turn 2 | Missing filter | Output token limit | Turns | Calls |
|---|---:|---:|---:|---:|---:|
| Original | 1 of 4 | 2 | 1 | 8 | 7 |
| Explicit inclusion and exclusion | 4 of 4 | 0 | 0 | 8 | 8 |

For the two new submissions rejected only for missing the filter, we separately graded the same in-memory source with that single plan requirement removed. Both executions produced a private report that differed from the expected records. The secondary grades cannot change the primary score. No source or report values were retained. The traces cannot establish how the models interpreted the ambiguous phrase or what happened in the earlier eight sessions.

**Specify membership as precisely as the schema.** State who stays, who drops and what happens at a boundary such as zero. Test those instructions across more tasks before making them a default. A correct column list alone cannot establish that the right population is present.

## Frozen comparison

Eight new synthetic jobs cover ordered windows, nullable summaries, lookup multiplicity, two quarantine flows, private Parquet and JSONL, and merging catalogs. Each task has a public description of each output's purpose, destination, ordered names, Dana types including optionality, and row order. Both conditions receive the same information. One renders the descriptions in prose in the request. The other adds an `output_contract` array to the first message. Only the representation changes. Neither receives destination reminders.

Run two repeats of each condition on each task for Nemotron 3 Ultra and Muse Ember 1.1. Alternate which condition goes first by task, model and repeat. Use fresh conversations and workspaces, full history, whole-file replacement, 20 responses, 40 agent tool calls, 600 seconds and 4,096 output tokens per response. Eight concurrent workers share one paced free adapter. Keep all 64 starts, including failures, and do not retry. These tasks become regression cases after publication.

Compare verified submissions by turns three, five and twenty alongside total turns, edits and tool calls. Report incorrect submissions, resource use and unavailable sessions separately. First drafts are descriptive. Do not infer that precise requirements beat ambiguous requests from this experiment. Both variants are precise.

The [protocol](../eval/results/2026-12-13-contracts-protocol.json) records hashes for both request variants, compiler binary, system prompt, guide, grader and supporting files. The [runner](../eval/agent_contracts.py) checks those conditions and both controls for each task before sending any assignments. No hidden output rows, reference implementation or grading messages enter model feedback.


## What the grader verifies

The [eight jobs](../eval/contract_tasks.py) have independent [inputs and expected results](../eval/phase5_fixtures.py). Every reference passed. Each deliberately wrong variant passed its own example and the typed plan checks, then failed the independent output comparison. T25 and T26 exercise optional types. T27 checks repeated dispatches and a tie. T28 and T30 have separate quarantine outputs. T29 checks private ranked Parquet. T31 merges two catalogs. T32 writes a private JSONL report.

The grader compares the checked plan's destinations, multiplicity and ordered field names and types against the contract before executing the synthetic job. Sink declaration order and local binding names do not matter. Within each result, column order and optionality do. Row order is checked on independent data. This is fixture coverage, with one independent dataset per job. It does not establish semantic equivalence for arbitrary inputs. Model routes and sampling can change.

## Reproduce the counts

The [main sessions](../eval/results/2026-12-13-contracts.jsonl) recorded 206 responses, 223 author tool calls, 30 edits, 2,844,266 input tokens and 171,887 output tokens. The [follow-up](../eval/results/2026-12-13-filter.jsonl) added 16 responses, 15 calls, no edits, 208,436 input tokens and 27,704 output tokens. All 72 sessions used free routes, reported US$0 and had no service interruptions.

The first command validates the archived settings, slots and traces and recomputes both analyses. The second exercises the controls with a debug binary and the [grader prerequisites](EVAL-PHASE5.md). Neither command contacts a provider.

```sh
python3 -B eval/contract_report.py
python3 -B eval/test_agent_contracts.py
```

The reference experiment was frozen at `ced5d59` and used the saved example binary from the [destination study](AGENT-DESTINATIONS.md). The live runner requires identical binary and file hashes. Later reruns of these published assignments are regression tests.
