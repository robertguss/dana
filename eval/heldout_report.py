import argparse
from collections import Counter
import json
from pathlib import Path
import re
from statistics import median

from phase5_outputs import STDOUT_DIFFERENCES
from output_contract import FAILURES as CONTRACT_FAILURES
from agent_baseline import unchanged_errors, validate_run
from agent_checks import metrics, unavailable
from agent_heldout import BUDGET, FREEZE, MODELS, digest, schedule
from agent_session import NAME_ERRORS, PARSER_ERRORS, PUNCTUATION, TOOLS, unique_fields


ARCHIVE = FREEZE.with_name("2026-12-12-heldout.jsonl")
SUPPLEMENT = FREEZE.with_name("2026-12-13-heldout-supplement.jsonl")
GRADES = {"verified", "check", "format", "test", "plan", "execution", "output_mismatch", "grader_unavailable"}
STOPS = {"time_limit", "turn_limit", "context_limit", "reply_limit", "tool_limit", "output_token_limit",
         "adapter_unavailable", "tool_unavailable"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(record, required, optional=()):
    require(set(required) <= record.keys() <= set(required).union(optional), "Unexpected trace fields")


def natural(n):
    return type(n) is int and n >= 0


def diagnostic(value):
    return value is None or re.fullmatch("E[0-9]+", value)


def validate_draft(draft):
    fields(draft, ("turn", "result", "diagnostic"), ("name_error", "parser_error", "plan_failures", "stdout_difference"))
    if "stdout_difference" in draft:
        require(draft["result"] == "output_mismatch" and draft["stdout_difference"] in STDOUT_DIFFERENCES,
                "Unexpected stdout difference")
    require(draft["result"] in GRADES and diagnostic(draft["diagnostic"]), "Invalid draft")
    if "name_error" in draft:
        require(draft["diagnostic"] == "E0101" and draft["name_error"] in {*NAME_ERRORS.values(), "other"},
                "Unexpected name error")
    if "parser_error" in draft:
        error = draft["parser_error"]
        fields(error, ("expected", "found"))
        require(draft["diagnostic"] == "E0002" and error["expected"] in {*PARSER_ERRORS.values(), "other"}
                and error["found"] in {*PUNCTUATION.values(), "word", "number", "line_end", "other"},
                "Unexpected parser error")
    require(isinstance(draft.get("plan_failures", []), list), "Invalid plan failures")
    for code in draft.get("plan_failures", []):
        require(code in CONTRACT_FAILURES or re.fullmatch("requirement_[0-9]+|extra_sink|missing_sink|missing_stdout|explain_failed", code),
                "Unexpected plan failure")
    require(draft["result"] != "plan" or draft.get("plan_failures"), "Missing plan failures")


def validate_trace(run, budget=BUDGET, *, stdout_feedback=False):
    validate_run(run["model"], run, budget.turns)
    status, drafts = run["status"], run["revisions"]
    require(natural(run["author_ms"]) and status in GRADES | STOPS, "Invalid session")
    for draft in drafts:
        validate_draft(draft)
    if status in GRADES:
        require(drafts and drafts[-1]["result"] == status and not run["trace"][-1]["calls"]
                and not run["trace"][-1].get("error"),
                "Inconsistent submission")
    if status == "output_token_limit":
        require(run["turns"] > 0, "Missing token-limited response")
    if status == "turn_limit":
        require(run["turns"] == budget.turns, "Premature turn limit")
    revisions = calls = inspected = 0
    for event in run["trace"]:
        fields(event, ("turn", "revision", "changed", "calls", "model_ms", "queue_ms",
                       "input_tokens", "output_tokens", "cost_microusd"), ("error", "finish_reason", "stdout_check"))
        require(type(event["changed"]) is bool, "Invalid change")
        if event.get("error") or event.get("finish_reason"):
            require(not event["calls"] and not event["changed"], "Invalid action changed the job")
        revisions += event["changed"]
        require(event["revision"] == revisions and event.get("error") in (None, "invalid_action"),
                "Inconsistent event")
        limited = event["turn"] == run["turns"] and status == "output_token_limit"
        require(event.get("finish_reason") == ("length" if limited else None), "Invalid token limit")
        require(all(natural(event[k]) for k in ("model_ms", "queue_ms", "input_tokens", "output_tokens"))
                and event["queue_ms"] <= event["model_ms"] and event["cost_microusd"] == 0, "Invalid usage")
        if "stdout_check" in event:
            require(stdout_feedback and event["stdout_check"] in ("missing", "satisfied")
                    and revisions > inspected and event["turn"] < budget.turns
                    and any(c["name"] in ("check", "test") and c["error"] is None for c in event["calls"]),
                    "Unexpected destination inspection")
            inspected = revisions
        for call in event["calls"]:
            fields(call, ("name", "error"), ("ms",))
            calls += 1
            require(call["name"] in (*TOOLS, "unauthorized") and natural(call.get("ms", 0))
                    and (call["error"] in ("tool_error", "interrupted", "invalid_arguments", "unauthorized")
                         or diagnostic(call["error"])), "Invalid tool call")
    require(calls <= budget.tools, "Over tool budget")


def validate(runs):
    slots = list(schedule())
    require(len(runs) == len(slots) == 108, "Expected all 108 starts, including failures")
    fingerprint = digest(FREEZE)
    for index, (run, (model, task, repeat)) in enumerate(zip(runs, slots), 1):
        fields(run, ("slot", "protocol_sha256", "model", "task", "repeat", "status", "author_ms",
                     "turns", "first_verified_turn", "trace", "revisions"))
        require((run["slot"], run["model"], run["task"], run["repeat"], run["protocol_sha256"])
                == (index, model, task.task_id, repeat, fingerprint), f"Wrong conditions at slot {index}")
        validate_trace(run)


def totals(runs):
    data = metrics(runs)
    solved = [r for r in runs if r["status"] == "verified"]
    repairs = [r for r in runs if r["revisions"] and r["revisions"][0]["result"] not in
               ("verified", "grader_unavailable")]
    recovered = [r for r in repairs if r["status"] == "verified"]
    events = [e for r in runs for e in r["trace"]]
    data.update(
        unavailable=sum(map(unavailable, runs)),
        edits=sum(max(0, len(r["revisions"]) - 1) for r in runs),
        failed_first_drafts=len(repairs), repaired_submissions=len(recovered),
        median_turns_after_bad_draft=median(
            [r["turns"] - r["revisions"][0]["turn"] for r in recovered]) if recovered else None,
        turns_after_working_draft_completed=sum(r["turns"] - r["first_verified_turn"] for r in solved),
        working_draft_without_verified_submission=sum(
            r["first_verified_turn"] is not None and r["status"] != "verified" for r in runs),
        unchanged_errors=sum((unchanged_errors(r) for r in runs), Counter()),
        observed_usage={key: sum(e[key] for e in events)
                        for key in ("input_tokens", "output_tokens", "cost_microusd", "queue_ms")},
        parser_expectations=Counter(d["parser_error"]["expected"] for r in runs
                                    for d in r["revisions"] if "parser_error" in d),
    )
    return data


def report(runs):
    validate(runs)
    return dict(
        overall=totals(runs),
        models={m: totals([r for r in runs if r["model"] == m]) for m in MODELS},
        by_task={task: [sum(r["status"] == "verified" and r["model"] == m and r["task"] == task
                            for r in runs) for m in MODELS] for task in sorted({r["task"] for r in runs})},
        failures=[(r["slot"], r["task"], r["model"], r["repeat"], r["status"])
                  for r in runs if r["status"] != "verified"],
    )


def study(original, extra):
    primary = report(original)
    missing = [r["slot"] for r in original if r["status"] == "adapter_unavailable"]
    require([r["slot"] for r in extra] == missing, "Expected one fresh start per unavailable route")
    by_slot = {r["slot"]: r for r in extra}
    panel = [by_slot.get(r["slot"], r) for r in original]
    return dict(primary=primary, supplemented=report(panel), extra=totals(extra),
                all_starts=totals(original + extra))


def load(path):
    return [json.loads(line, object_pairs_hook=unique_fields) for line in path.read_text().splitlines()]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", nargs="?", type=Path, default=ARCHIVE)
    parser.add_argument("--supplement", type=Path)
    args = parser.parse_args()
    runs = load(args.archive)
    result = study(runs, load(args.supplement)) if args.supplement else report(runs)
    print(json.dumps(result, indent=2))
