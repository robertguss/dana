from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import re

import agent_calibration as calibration
import agent_destinations as destinations
from agent_checks import BUDGET, MAX_TOKENS, checked_final_draft
from agent_eval import summary
from agent_session import INSTRUCTIONS
from heldout_report import fields, load, require, totals, validate_trace


ROOT = Path(__file__).resolve().parent / "results"
TRIAL = ROOT / "2026-12-13-destinations.jsonl"
REMINDERS = ROOT / "2026-12-13-reminders.jsonl"
COLUMNS = ROOT / "2026-12-13-columns.jsonl"
PROBE = ROOT / "2026-12-13-calibration.jsonl"
BASE = ("task", "repeat", "trace", "turns", "author_ms", "revisions", "status", "first_verified_turn")
SHAPES = {"empty", "fenced", "non_json", "non_object", "source_object", "other_object"}


def differences(group):
    return Counter(r["revisions"][-1].get("stdout_difference", "other")
                   for r in group if r["status"] == "output_mismatch")


def inspect_destinations(records, *, reminder_control=None):
    config, *runs = records
    guides, binaries = config["guide_sha256"], config["binary_sha256"]
    require(all(isinstance(pair, list) and len(pair) == 2 and pair[0] != pair[1]
                and all(re.fullmatch("[a-f0-9]{64}", h) for h in pair) for pair in (guides, binaries)),
            "Expected two distinct guide and binary digests")
    reminders = reminder_control is not None
    protocol = "agent-reminders-v1" if reminders else "agent-destinations-v1"
    if reminders:
        require(config == dict(reminder_control, protocol=protocol), "Changed reminder study builds")
    require(config == dict(protocol=protocol, model=destinations.MODEL, budget=asdict(BUDGET),
                           max_tokens=MAX_TOKENS, prompt_sha256=sha256(INSTRUCTIONS.encode()).hexdigest(),
                           guide_sha256=guides, binary_sha256=binaries), "Unexpected trial settings")
    expected = [(t.task_id, repeat, name) for t, repeat, order in destinations.blocks(reminders) for name in order]
    require([(r["task"], r["repeat"], r["condition"]) for r in runs] == expected, "Incomplete trial")
    for run in runs:
        fields(run, (*BASE, "condition"))
        enabled = run["condition"] in ("feedback", "reminder")
        validate_trace(dict(run, model=config["model"]), stdout_feedback=enabled)
        checked = set()
        for e in run["trace"]:
            revision = e["revision"]
            if (enabled and revision and revision not in checked and e["turn"] < BUDGET.turns
                    and any(c["name"] in ("check", "test") and c["error"] is None for c in e["calls"])
                    and run["status"] not in ("time_limit", "tool_unavailable")):
                missing = "missing_stdout" in run["revisions"][revision - 1].get("plan_failures", [])
                require(e.get("stdout_check") == ("missing" if missing else "satisfied"),
                        "Destination inspection disagrees with plan")
                checked.add(revision)
    groups = {}
    conditions = ("original", "reminder") if reminders else destinations.CONDITIONS
    for name in conditions:
        group = [r for r in runs if r["condition"] == name]
        warned = [r for r in group if any(e.get("stdout_check") == "missing" for e in r["trace"])]
        groups[name] = dict(
            **totals(group),
            after_warning=Counter(r["status"] for r in warned),
            nonverified_after_checks=Counter(r["status"] for r in group
                                       if r["status"] != "verified" and checked_final_draft(r)),
            differences=differences(group),
        )
    return groups


def inspect_columns(records, trial):
    config, *runs = records
    require(config == dict(**destinations.column_settings(), guide_sha256=trial["guide_sha256"][1],
                           binary_sha256=trial["binary_sha256"][1]), "Unexpected column trial settings")
    expected = [(i, t.task_id, t == destinations.EXPLICIT)
                for i in range(1, 5) for t in destinations.column_order(i)]
    require([(r["repeat"], r["task"], r["explicit"]) for r in runs] == expected, "Incomplete column trial")
    for run in runs:
        fields(run, (*BASE, "explicit"))
        validate_trace(dict(run, model=config["model"]))
    groups = {}
    for explicit in (False, True):
        group = [r for r in runs if r["explicit"] == explicit]
        groups["explicit" if explicit else "original"] = dict(**totals(group), differences=differences(group))
    return groups


def inspect_calibration(records, trial):
    config, *runs = records
    require(config == dict(**calibration.settings(), guide_sha256=trial["guide_sha256"][1],
                           binary_sha256=trial["binary_sha256"][1]), "Unexpected calibration settings")
    require([(r["repeat"], r["mode"]) for r in runs] == list(calibration.schedule()), "Incomplete calibration")
    for run in runs:
        fields(run, (*BASE, "mode", "exact_first_write", "invalid_shapes"))
        validate_trace(dict(run, model=config["model"]), calibration.LIMIT)
        require(run["task"] == calibration.TASK.task_id and type(run["exact_first_write"]) is bool
                and (not run["exact_first_write"] or run["revisions"]), "Invalid calibration write")
        shapes = run["invalid_shapes"]
        require(isinstance(shapes, list) and set(shapes) <= SHAPES
                and len(shapes) == sum(e.get("error") == "invalid_action" for e in run["trace"]),
                "Unexpected action category")
    groups = {}
    for mode in calibration.MODES:
        group = [r for r in runs if r["mode"] == mode]
        groups[mode] = dict(
            **summary(group, calibration.LIMIT.turns),
            turns=sum(r["turns"] for r in group), first_turn_writes=sum(
                bool(r["trace"]) and r["trace"][0]["changed"] for r in group),
            exact_copies=sum(r["exact_first_write"] for r in group),
            shapes=Counter(code for r in group for code in r["invalid_shapes"]),
            passed_checks=sum(bool(r["revisions"]) and checked_final_draft(r) for r in group),
        )
    return groups


if __name__ == "__main__":
    trial = load(TRIAL)
    print(json.dumps(dict(destinations=inspect_destinations(trial),
                          reminders=inspect_destinations(load(REMINDERS), reminder_control=trial[0]),
                          columns=inspect_columns(load(COLUMNS), trial[0]),
                          calibration=inspect_calibration(load(PROBE), trial[0])), indent=2))
