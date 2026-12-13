# Phase 1.5 · Do structured output requirements help?

## Frozen comparison

Eight new synthetic jobs cover ordered windows, nullable summaries, lookup multiplicity, two quarantine flows, private Parquet and JSONL, and merging catalogs. Each task has a public description of each output's purpose, destination, ordered names, Dana types including optionality, and row order. Both conditions receive the same information. One renders the descriptions in prose in the request. The other adds an `output_contract` array to the first message. Only the representation changes. Neither receives destination reminders.

Run two repeats of each condition on each task for Nemotron 3 Ultra and Muse Ember 1.1. Alternate which condition goes first by task, model and repeat. Use fresh conversations and workspaces, full history, whole-file replacement, 20 responses, 40 agent tool calls, 600 seconds and 4,096 output tokens per response. Eight concurrent workers share one paced free adapter. Keep all 64 starts, including failures, and do not retry. These tasks become regression cases after publication.

Compare verified submissions by turns three, five and twenty alongside total turns, edits and tool calls. Report incorrect submissions, resource use and unavailable sessions separately. First drafts are descriptive. Do not infer that precise requirements beat ambiguous requests from this experiment. Both variants are precise.

The [protocol](../eval/results/2026-12-13-contracts-protocol.json) records hashes for both request variants, compiler binary, system prompt, guide, grader and supporting files. The [runner](../eval/agent_contracts.py) checks those conditions and both controls for each task before sending any assignments. No hidden output rows, reference implementation or grading messages enter model feedback.
