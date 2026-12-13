from collections import Counter
import json

import contract_filter as probe
from agent_checks import checked_final_draft, unavailable
from agent_contracts import FREEZE, MODELS, blocks
from agent_heldout import digest
from heldout_report import GRADES, fields, load, require, totals, validate_trace


ARCHIVE = FREEZE.with_name("2026-12-13-contracts.jsonl")


def validate(records):
    header, *runs = records
    require(header == dict(protocol_sha256=digest(FREEZE)), "Different frozen protocol")
    config = json.loads(FREEZE.read_text())
    slots = [(model, task.task_id, repeat, enabled)
             for model, task, repeat, order in blocks() for enabled in order]
    require(len(runs) == len(slots) == 64, "Expected all contract sessions")
    for run, slot in zip(runs, slots):
        fields(run, ("task", "repeat", "structured", "model", "request_sha256", "trace", "turns",
                     "author_ms", "revisions", "status", "first_verified_turn"))
        require(type(run["structured"]) is bool and type(run["repeat"]) is int
                and (run["model"], run["task"], run["repeat"], run["structured"]) == slot,
                "Misordered contract sessions")
        require(run["request_sha256"] == config["requests"][run["task"]][int(run["structured"])],
                "Unexpected assignment")
        validate_trace(run)
    return runs


def summarize(runs):
    data = totals(runs)
    data.update(
        verified_by_task=Counter(r["task"] for r in runs if r["status"] == "verified"),
        submitted_failures_after_checks=Counter(r["status"] for r in runs if checked_final_draft(r)
                                                and r["status"] in ("plan", "execution", "output_mismatch")),
        stdout_differences=Counter(r["revisions"][-1]["stdout_difference"] for r in runs
                                   if r["status"] == "output_mismatch"
                                   and "stdout_difference" in r["revisions"][-1]),
    )
    return data


def comparison(runs):
    prose = [r for r in runs if not r["structured"]]
    structured = [r for r in runs if r["structured"]]
    outcomes, turns = Counter(), Counter()
    for left, right in zip(prose, structured, strict=True):
        if unavailable(left) or unavailable(right):
            outcomes["unavailable"] += 1
        elif left["status"] == right["status"] == "verified":
            outcomes["both"] += 1
            if left["turns"] == right["turns"]:
                turns["equal"] += 1
            else:
                turns["prose" if left["turns"] < right["turns"] else "structured"] += 1
        elif left["status"] == "verified":
            outcomes["prose"] += 1
        elif right["status"] == "verified":
            outcomes["structured"] += 1
        else:
            outcomes["neither"] += 1
    return dict(verified_pairs=outcomes, fewer_turns_when_both_verified=turns,
                prose=summarize(prose), structured=summarize(structured))


def report(records):
    runs = validate(records)
    return dict(all_starts=totals(runs), overall=comparison(runs),
                models={m: comparison([r for r in runs if r["model"] == m]) for m in MODELS})


def filter_report(records):
    header, *runs = records
    require(header == probe.settings(), "Unexpected filter study settings")
    expected = [(n, t == probe.CLEAR) for n in range(1, 5) for t in probe.order(n)]
    require([(r["repeat"], r["explicit"]) for r in runs] == expected, "Unexpected filter study order")
    for run in runs:
        fields(run, ("task", "model", "repeat", "explicit", "trace", "turns", "author_ms", "revisions",
                     "status", "first_verified_turn"), ("without_filter_requirement",))
        require(run["model"] == probe.MODEL and run["task"] == probe.TASK.task_id
                and type(run["explicit"]) is bool, "Unexpected filter study session")
        validate_trace(run)
        omitted = run["status"] == "plan" and run["revisions"][-1]["plan_failures"] == ["requirement_4"]
        require(("without_filter_requirement" in run) == omitted and
                (not omitted or run["without_filter_requirement"] in GRADES), "Invalid secondary grade")
    groups = {}
    for explicit in (False, True):
        subset = [r for r in runs if r["explicit"] == explicit]
        secondary = Counter(r["without_filter_requirement"] for r in subset if "without_filter_requirement" in r)
        groups["explicit" if explicit else "original"] = dict(**summarize(subset), secondary=secondary)
    return groups


if __name__ == "__main__":
    print(json.dumps(dict(trial=report(load(ARCHIVE)), followup=filter_report(load(probe.ARCHIVE))), indent=2))
