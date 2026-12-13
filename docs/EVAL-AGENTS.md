# How many turns does an agent need to write a working Dana job?

The primary measure is **verified submissions by turn budget, out of all sessions**. A short run that ends with the wrong result is a failure. Compare time, edits and cost alongside completion. First-draft correctness is useful for diagnosing onboarding friction and has no pass threshold.

The [held-out study](AGENT-HELDOUT.md) measures completion and repair on twelve new jobs, including multi-column fixtures with optional fields. The [December 2026 baseline](AGENT-BASELINE.md) records the first live comparison and its limitations. The [feedback trials](AGENT-FEEDBACK.md) examine two ways to help a stalled agent.

## Specify what must be delivered

For each output, state the destination, exact ordered column names, types and optionality, row order and tie rule. State which rows to include or exclude and how to handle boundary values. For example, “exclude negative balances and include zero” makes the row rule explicit. Distinguish the main output from any quarantine output. Keep permissions in the host policy. A model should know the requested interface without seeing a grading row. For example, a public inventory assignment might say “Emit one stdout table with the exact header `item,available`. Sort by item ascending. Emit rejected rows separately with the exact header `line,column,error_kind` in source order.”

### Rehearse an explicit output contract

The [contract suite](AGENT-CONTRACTS.md) uses eight synthetic jobs (T25–T32). Run either representation through the same evaluator with a fresh output file. Omit `--task` to exercise all eight. These commands use a scripted author and require the same debug binary, Python and grader prerequisites as the rehearsal below.

```sh
python3 -B eval/agent_eval.py --simulate --contracts structured --task T25 --out-json build/structured.json
python3 -B eval/agent_eval.py --simulate --contracts prose --task T25 --out-json build/prose.json
```

With `--contracts structured`, the first model message has an `output_contract` array beside `request`, `policy` and `lock`. For example, an assignment for a public inventory report could specify the following output.

```json
{
  "output_contract": [
    {
      "role": "inventory",
      "destination": {"kind": "stdout"},
      "row_order": "item ascending",
      "columns": [
        {"name": "item", "type": "Text"},
        {"name": "available", "type": "Int?"}
      ]
    }
  ]
}
```

A private report uses a destination such as `{"kind":"file","path":"reports/stock.parquet","private":true}`. The contract grants no access. Policy, lock and export controls still apply. With `--contracts prose`, the same specification appears in the task text. Leaving out the option preserves the original suite. The two contract variants use a separate report protocol and never enter the original baseline.

The [contract checker](../eval/output_contract.py) compares outputs with `explain --json` after the session. It matches destinations and ordered column signatures, including optionality and duplicate sink counts. Mismatches appear as `contract_destination`, `contract_columns` or `contract_types`. These labels describe the first failing check. Role and row order are request text. Independent execution compares actual ordered results with the expected fixture. The checker never turns role or order text into executable code.

## Run the offline rehearsal

Use the [synthetic grader prerequisites](EVAL-PHASE5.md), including PostgreSQL and PyArrow. From the repository root, choose a fresh output path.

```sh
cargo build --locked -p dana-exec --bin dana
python3 -B eval/agent_eval.py --simulate --out-json build/agent-rehearsal.json
python3 -B eval/test_agent_eval.py
python3 -B eval/test_agent_limits.py
python3 -B eval/test_agent_heldout.py
python3 -B eval/test_agent_destinations.py
python3 -B eval/test_agent_contracts.py
```

The scripted agent inspects the catalog, writes an invalid program, receives E0002, substitutes the reference solution, checks and tests it, then submits. Each task should have a verified draft at turn three and a verified submission at turn four. These are test expectations. Never use scripted runs to estimate model performance. CI exercises all 12 public tasks without a model service. It also checks the 12 held-out references, deliberately incorrect alternatives and published traces offline.

## Run a model

Use only these public synthetic tasks. A live run transmits the guide, task, synthetic policy and lock, agent drafts and MCP feedback to your selected provider and may incur charges. The supplied [chat adapter](../eval/chat_adapter.py) expects a full HTTPS chat completions endpoint in `DANA_EVAL_CHAT_URL` and optionally a bearer token in `DANA_EVAL_API_KEY`. Configure those outside the repository. Use an endpoint that accepts `model` and `messages` and returns assistant text in `choices[0].message.content`. Supply the exact model ID in `MODEL`.

```sh
python3 -B eval/agent_eval.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --task T01 --max-turns 20 --max-tools 40 --seconds 600 --out-json build/agent-pilot.json
```

Start with one task to verify the provider, response format and context size. For a baseline on a shared endpoint set `MODEL_A`, `MODEL_B` and `MODEL_C` to three distinct model IDs.

```sh
python3 -B eval/agent_eval.py --adapter eval/chat_adapter.py \
  --model "$MODEL_A" --model "$MODEL_B" --model "$MODEL_C" \
  --repeats 3 --max-output-tokens 4096 --out-json build/agent-baseline.json
python3 -B eval/agent_baseline.py build/agent-baseline.json
```

For separate providers, run the same command once per model with its own configuration and output file. Preselect the models, versions, provider settings, budget and task set. Record the checkout commit and build with the report. A complete baseline contains 108 sessions, 36 per model. Each starts with a fresh conversation and workspace. The public regression tasks can be familiar to models and are unsuitable for held-out claims.

`--max-output-tokens` requests a per-response `max_tokens` limit from the adapter. Omit it to keep the provider default. Confirm support before a trial. This setting alone cannot cap total spend. Count input tokens, reasoning and repeated calls in the cost budget.

Use `--repeat-feedback` only for an experimental run. When an allowed tool repeats a Dana diagnostic code on unchanged source, the runner can add one `repair_hint` to the next turn showing how to replace the file and check it. It needs a draft and remaining turn and tool budgets. An edit clears the history. The report records the setting and marks turns that generated a reminder. The baseline checker rejects mixtures of enabled and disabled reports. Older reports default to disabled.

When the chat endpoint reports `finish_reason: length` and returns no usable text, the runner records the response as one turn and ends the session with `output_token_limit`. Keep it in the denominator. A missing provider response remains an infrastructure failure.

Pass one combined report or several report paths to the [baseline checker](../eval/agent_baseline.py). It verifies three distinct model IDs, task and repeat coverage, a common guide digest and budgets, turn and draft consistency, and recomputed summaries. It exits nonzero for incomplete evidence, including unavailable infrastructure. Check family independence and provider configuration separately. Preserve failed requests when a provider outage requires a fresh run.

## Check requested stdout destinations

Use `--stdout-feedback` for an experimental run on assignments that specify a minimum number of stdout sinks. Try it offline with a fresh output path.

```sh
python3 -B eval/agent_eval.py --simulate --task T01 --stdout-feedback --out-json build/stdout-rehearsal.json
```

After a successful `check` or `test` with a turn remaining, the host requests the current file's MCP `explain` plan once per revision. It counts sinks whose kind is stdout. When the count falls short, the next turn includes `destination_feedback` with the requested and declared counts. A direct submission bypasses the reminder. Grading still checks the final submission. This intervention cannot confirm correct rows, visibility, output shape or the purpose of each sink. It never changes permissions.

The host's inspections consume session time. The report counts them separately in `stdout_checks` as `missing` or `satisfied`. Only model-requested calls consume the author tool budget. The baseline checker rejects runs with this intervention. See the [destination and action trials](AGENT-DESTINATIONS.md) for the comparison.

For synthetic stdout mismatches, the grader can attach a fixed `stdout_difference` label to a draft. Exact output bytes still decide the grade. If one actual and one expected section remain after canceling exact matches, parse their CSV and classify the first difference as `header`, `row_count`, `order`, `cells`, `serialization` or `malformed`. A difference confined to the last header cell with all parsed data rows in order gets the more specific `last_header_only` label. The order comparison preserves duplicate counts. Equal parsed text with different bytes is a serialization difference, which can include a distinction between missing and quoted empty text. Ambiguous or unmatched sections get `sections`. These post-session labels contain no output values and never enter the model conversation. Keep them restricted to synthetic studies.

## Compare response limits after a parser error

The [response limit runner](../eval/agent_limits.py) starts with 4,096 output tokens per response. At the first `E0002` from `check` or `test` on a draft with a turn remaining, it saves the conversation in memory. Two independent workspaces then resume with the same draft, history, feedback and remaining budgets. One path requests 4,096 tokens on each subsequent response and one requests 8,192. Odd starts try the smaller limit first. No extra prompt is sent. Budget for both paths and use a stateless adapter that forwards `max_tokens`.

```sh
python3 -B eval/agent_limits.py --simulate --task T02 --out-json build/limits-rehearsal.json
python3 -B eval/agent_limits.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --task T02 --repeats 6 --out-json build/limits.json
```

In `agent-limits-v1`, `initial_statuses` includes every start. Starts without an eligible parser failure have no branches. Each limit's metrics cover complete pairs and include the common initial work, so turn numbers count from the original assignment. Only the top-level usage counts the shared responses once. An output limit is a model outcome. Unavailable infrastructure excludes both paths, stops the CLI and leaves the traces available for inspection. Check the [payroll study](AGENT-LIMITS.md) for the results and verification command.

The independent grader records `parser_error.expected` from a fixed set of messages and `found` from the reported position on an ASCII line. These are coarse labels. For example, `word` groups identifiers and keywords together. An unrecognized diagnostic or ambiguous position has a fallback of `other`. The archive omits the line, position, program and diagnostic text. The grader never adds these labels to model feedback.

## Compare two ways to recover from a stall

The [recovery runner](../eval/agent_recovery.py) uses the same adapter and public tasks. Each start can spend up to 20 turns on each of two paths. Include both in the provider budget. Use a stateless adapter and a fresh output path.

```sh
python3 -B eval/agent_recovery.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --task T01 --task T02 --task T03 --task T04 --repeats 6 \
  --out-json build/agent-recovery.json
```

When an allowed tool repeats a Dana diagnostic code on a later turn without a source change, the runner pauses once if a turn remains. It recreates two isolated workspaces with the same draft, policy, lock and remaining budgets. The full continuation keeps the conversation. The fresh continuation keeps the system instructions and supplies the original task, guide, tools, policy, lock, current source, last tool names and filtered feedback in one user message. The runner alternates which goes first by task and repeat. No reminder is enabled.

The `agent-recovery-v1` report stores the shared turns once under `initial`. Starts without a trigger end there. Each paired start also has `full` and `fresh` records containing only subsequent turns, edits, time and costs. Turn and revision numbers continue from the shared history. Add the initial and continuation turn counts to recover the total for either path. A submission without an edit inherits the grade of the shared draft. Grading and diagnostic replay run separately from model calls and their results stay hidden.

Divide `next_edits`, `cleared` and `verified` by `pairs`. For an immediate edit, the host replays the triggering calls on that revision in a separate workspace. `cleared` requires all replays to succeed. A different error on any replay counts under `changed_error`. A missing `probe` means there was no immediate edit. A null probe means replay failed. Inspect `unavailable` and confirm the planned task and repeat coverage before interpreting results. The CLI stops on unavailable infrastructure. The [first recovery study](AGENT-RECOVERY.md) includes the recorded traces and limitations.

## Compare targeted edits with whole-file replacement

Use `--candidate edit` for the [targeted edit trial](AGENT-EDITS.md). Both continuations retain full history, the same draft, feedback and remaining budgets. Only the experimental continuation gets an extra instruction describing a new JSON action after the first stall. The standard runner and the default recovery comparison keep their original action set.

```sh
python3 -B eval/agent_recovery.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --candidate edit --task T01 --task T02 --task T03 --task T04 --repeats 3 \
  --out-json build/agent-edits.json
```

The agent can still submit a complete program. To edit its latest draft it can send an action like this one.

```json
{"edit":{"old":"sum(.amunt)","new":"sum(.amount)"},"tools":[{"name":"check","arguments":{"file":"job.dana"}}]}
```

The runner applies one literal replacement only to `job.dana`. It requires one exact match, counting overlapping occurrences. An empty replacement deletes a fragment. The old string must be nonempty, the result must change and the new draft must remain nonblank and within the source limit. An action containing both `source` and `edit` is invalid. A rejected edit consumes a turn, leaves the file unchanged and runs no tools. A batch over the remaining tool budget ends the session before writing.

In `agent-edit-v1` reports, compare `full` and `edit` across `complete_pairs`. The latter measures offering the option. If infrastructure fails on either path, both traces are retained and both paths are excluded from the comparison. `used_fragment` counts continuations with at least one applied fragment. `fragment_outcomes` counts individual requests that reached matching and validation. Malformed actions are recorded separately as `invalid_action`.

If the first revision came after the next turn, its diagnostic replay is stored under `later_probe`. Only immediate revisions contribute to `cleared`. For either replay, `parser_edits` counts continuations with a located `E0002`. The runner compares the text at the original line number (`line_changed`) and checks whether the same parser message recurred at the identical line and column (`same_site`). These indicators count each continuation at most once. Inserting a line earlier can shift the location. The report keeps no line text, positions or fragments.

## Isolate the edit action

The [fragment runner](../eval/agent_fragments.py) gives the model a small existing program with one known defect, its original assignment, guide, policy, lock, tool schemas and initial `check` feedback. The model can request tools and submit as usual. Every change must use a fragment. Supplying `source` or matching the entire file is rejected. This tests the ability to use an edit after being directed to do so. The paired authoring trial measures whether agents choose it on their own.

Run the offline rehearsal first. It reverses the known mutations and exercises the same grader as a live trial. Configure a stateless adapter as above for live work. Use separate fresh paths for each model and condition.

```sh
python3 -B eval/agent_fragments.py --simulate --out-json build/fragment-rehearsal.json
python3 -B eval/agent_fragments.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --repeats 3 --out-json build/fragment-standard.json
python3 -B eval/agent_fragments.py --adapter eval/chat_adapter.py --model "$MODEL" \
  --repeats 3 --batch-guidance --out-json build/fragment-batch.json
```

Each start allows three model responses, six model-requested tool calls and 240 seconds, with a requested 4,096 output tokens per response. The initial check consumes time but no model turn or tool allowance. The second instruction adds an example that runs `check` and `test` together and asks the model to submit once satisfied. Both conditions use the same tool permissions and independent grader.

Read `agent-fragments-v1` as follows.

- The faulty draft is `seed` at turn zero. Each applied edit creates a revision. A correct draft can still miss the submission deadline. Compare `working_by_turn` with `verified_by_turn` over all starts. `exact_verified` counts verified submissions whose text also matches the reference.
- `applied` counts sessions with an edit. `edits` counts individual outcomes. Empty matches, unchanged replacements, blank results, oversized drafts, missing matches, ambiguous matches and whole-file attempts are distinct. Invalid JSON actions count separately. `checked_together` counts sessions requesting both checks on an edit turn.
- A higher submission count with fewer checks may indicate a tradeoff. Inspect the tool trace, independent outputs and any unsubmitted working drafts. A clean initial check can hide a business-rule error. The runner never feeds independent grades back to the model.
- The runner stops on infrastructure failure and retains earlier traces. Check case coverage and recompute summaries with `agent_fragments.verify_report` before drawing conclusions. See the [isolated repair study](AGENT-FRAGMENTS.md) for evidence and limitations.

## Compare combined checks on full assignments

The [comparison runner](../eval/agent_checks.py) starts every job from an empty workspace. The original instructions already show a write with both `check` and `test`. The experimental instructions explicitly ask for both on every write, submission on the next turn if the results and job are satisfactory, and no repeated successful check on unchanged code. Both versions keep full history and whole-file replacement. Neither offers fragment edits or sends extra reminders.

```sh
python3 -B eval/agent_checks.py --simulate --out-json build/checks-rehearsal.json
python3 -B eval/agent_checks.py --adapter eval/chat_adapter.py \
  --model "$MODEL_A" --model "$MODEL_B" --repeats 3 --out-json build/checks.json
```

The default tasks are T01–T04. Repeat `--task` to select others. Each model, task and repetition has two independent starts. The first condition alternates across tasks, repetitions and models. Each start has 20 turns, 40 calls and 600 seconds, with 4,096 output tokens requested per response. The runner saves progress to a fresh file and stops on infrastructure failure. Only complete pairs with available infrastructure enter the summaries. Model failures, including output limits, stay in the denominator.

In `agent-checks-v1`, compare `verified_by_turn` out of all starts per condition. The extra turn-two cutoff captures a write with both tools followed by submission. Compare total turns and calls alongside `writes_checked_together` (both tools requested on a draft turn, even if they failed) and `verified_with_both_checks` (both tools passed on the final revision, possibly on separate turns). The independent grader still decides correctness. See the [full assignment study](AGENT-CHECKS.md) for the evidence and offline verification command.

A revision's `plan_failures` lists fixed reasons from the independent grader. These can be `explain_failed`, `missing_stdout`, `extra_sink`, `missing_sink` or `requirement_N`, where N indexes that task's `required_explain_substrings` starting at one. One revision can miss multiple requirements. The summary counts reasons only for submissions rejected at the plan stage. Inspect reasons by task before interpreting the numbered labels.

## Compare changes to the embedded guide

Keep a copy of each Dana executable. Supply `--candidate-bin` to the [same runner](../eval/agent_checks.py) to use the original system instructions in both conditions. Each executable supplies its own guide, tools and independent grading. For a guide experiment, keep the compiler, fixtures and grading rules fixed and verify the only intended change is in the embedded text. For example, use the following commands with two builds and a fresh output path per command.

```sh
python3 -B eval/agent_checks.py --simulate --task T03 \
  --dana-bin "$ORIGINAL" --candidate-bin "$CANDIDATE" --out-json build/guide-rehearsal.json
python3 -B eval/agent_checks.py --adapter eval/chat_adapter.py --model "$MODEL" --task T03 \
  --dana-bin "$ORIGINAL" --candidate-bin "$CANDIDATE" --repeats 6 --out-json build/guide-trial.json
```

The `agent-binaries-v1` report records both executable and guide digests, one shared prompt digest and the order of the original and candidate starts. Check `verified_by_turn`, incorrect submissions, time, token usage and tool calls before interpreting a drop in any one diagnostic. See the [guide trials](AGENT-GUIDE-TRIALS.md) for the results and offline checks.

## Read a report

The [runner](../eval/agent_eval.py) writes `agent-iterations-v1` JSON after each session. Check the protocol, simulation flag, guide digest, budgets, task IDs, repetition numbers and expected denominators before comparing reports. A missing run is incomplete evidence. Keep infrastructure failures visible and repeat affected conditions before drawing conclusions.

- A **turn** is one returned model response, including malformed actions and submission. A turn may request several **tool calls**. A **draft** is the first source or a byte change to the current source. An **edit** is a draft after the first. Tool-only turns and identical rewrites do not count as edits. Reverting counts as an edit.
- `verified_by_turn` counts correct final submissions by turns 1, 3, 5, 10, 20 and the configured limit, up to that limit. Divide by `sessions`. Inspect `terminal_statuses` for failures, especially `output_mismatch` when the author's checks passed. Exhausting a budget without submission counts as unfinished even if an earlier draft worked.
- `first_verified_draft_by_turn` counts sessions that produced a working draft by each cutoff. A gap between this and submission can reflect useful verification, a later regression or unnecessary work. Inspect the turn trace before changing a tool. `first_draft_verified` is out of `sessions_with_drafts`.
- Medians ending in `_completed` cover successful submissions only. `author_ms` includes agent and tool time and excludes independent grading. Each trace records draft changes, tool names, errors, timing and available usage. A repeated error means the same code appeared on consecutive drafts, counted once per pair. It can have different causes.
- For `E0101`, `name_error` classifies the first independent check diagnostic by a fixed prefix. Unknown formats or messages become `other`. The grader omits identifiers, source excerpts and message text. It withholds these labels from agents. `name_errors` counts labeled drafts and `repeated_name_errors` counts matching known categories on adjacent drafts within a session. Different identifiers can have the same category. A tool-only turn creates no draft. Older reports with no labels omit these summaries.
- The baseline checker also counts `unchanged_error_turns`. A code counts once per later turn if the same tool already returned that code on the current source. An edit resets this history. Arguments can differ and the same code can describe several causes. Use these counts to find sessions worth examining.
- The report omits source, raw provider replies, arguments, diagnostic text, credentials and grader data. Token and cost totals are null when unavailable. A failed adapter or unavailable grader calls for investigation. The CLI exits nonzero on infrastructure failures and failed rehearsals. Model mistakes are measured outcomes.

For example, if several agents encounter the same diagnostic across consecutive revisions, check the guide and reproduce the issue on a synthetic task. Change one thing, repeat the trials with fixed budgets and compare verified completion, wrong submissions and costs. Confirm any improvement on fresh tasks before treating it as a general result.

## Authoring and grading boundaries

The [session loop](../eval/agent_session.py) supplies the guide and the seven real tool schemas from `dana mcp`. The agent can replace one file, `job.dana`, request read-only or synthetic tools and submit. Policy and lock files live outside the workspace. No agent action runs a live job. Tool replies pass through the existing [MCP firewall](PRIVACY.md). The host counts denied requests against the tool budget. The defaults are 20 turns, 40 tool calls and 600 seconds per session. A batch exceeding the remaining budget ends the session before any action in that batch. Source is limited to 128 KiB, reply text to 256 KiB and serialized message history to 2 MiB.

Only after the conversation ends does the [independent grader](EVAL-PHASE5.md) check each distinct draft. Its findings never go back to the agent. The final submitted source must pass checking, formatting, offline tests, plan requirements and synthetic output comparison. Results are limited to the fixtures and plan constraints. They cannot establish general semantic equivalence.

A custom adapter is trusted host code. Pass its executable path with `--adapter`. Python files run under the current interpreter with `-I`. The adapter gets one JSON object on stdin with `model` and the full `messages` array. Return one JSON object with a `text` string and optional nonnegative integers `input_tokens`, `output_tokens` and `cost_microusd` (millionths of a US dollar). An adapter that paces requests may report its local wait as integer `queue_ms` between zero and the measured invocation time. The wait counts against the deadline. The comparison reports `author_ms_without_queue` only when all turns report the wait and no session times out. Make exactly one model request per invocation. Disable independent tool use, retries and persistent memory. The driver owns the interaction loop. Each invocation starts in a temporary directory with only PATH and the two optional evaluation variables forwarded. This is not an OS sandbox. Never give the model shell access, real metadata, private data or access to the repository.
