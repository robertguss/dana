import argparse
from collections import Counter
import json
from pathlib import Path

from agent_eval import PROTOCOL, TASKS, summary
from agent_session import repeated_calls


def unchanged_errors(run):
    seen = set()
    repeated = Counter()
    for event in run["trace"]:
        repeated.update({code for _, code in repeated_calls(event, seen)})
    return repeated


def validate_run(model, run, limit):
    turns = run["turns"]
    if (not 0 <= turns <= limit
            or [e["turn"] for e in run["trace"]] != list(range(1, turns + 1))):
        raise ValueError(f"{model} has an inconsistent turn count")
    revisions = run["revisions"]
    if [e["turn"] for e in run["trace"] if e["changed"]] != [d["turn"] for d in revisions]:
        raise ValueError(f"{model} has inconsistent draft turns")
    first = next((d["turn"] for d in revisions if d["result"] == "verified"), None)
    if first != run["first_verified_turn"]:
        raise ValueError(f"{model} has an inconsistent first verified turn")
    if run["status"] == "verified" and (not revisions or revisions[-1]["result"] != "verified"):
        raise ValueError(f"{model} lacks a verified final draft")


def inspect_model(model, data, limit):
    runs = data["sessions"]
    expected = Counter((task.task_id, repeat) for task in TASKS for repeat in (1, 2, 3))
    if Counter((r["task"], r["repeat"]) for r in runs) != expected:
        raise ValueError(f"{model} needs exactly three independent sessions per task")
    for run in runs:
        if any("stdout_check" in event for event in run["trace"]):
            raise ValueError("Unexpected destination feedback")
        validate_run(model, run, limit)
    totals = summary(runs, limit)
    if totals != data["summary"]:
        raise ValueError(f"{model} summary disagrees with its session traces")
    unavailable = sum(r["status"].endswith("_unavailable")
                      or any(d["result"] == "grader_unavailable" for d in r["revisions"])
                      for r in runs)
    repeated = [unchanged_errors(r) for r in runs]
    return dict(
        summary=totals, unavailable=unavailable,
        verified_by_task=Counter(r["task"] for r in runs if r["status"] == "verified"),
        draft_errors=Counter(d["diagnostic"] for r in runs for d in r["revisions"] if d["diagnostic"]),
        sessions_repeating_errors_without_edits=sum(bool(c) for c in repeated),
        unchanged_error_turns=sum(repeated, Counter()),
    )


def inspect_reports(reports):
    models = {}
    conditions = None
    for report in reports:
        if (report["simulated"] is not False or report["protocol"] != PROTOCOL or report["repeats"] != 3
                or report.get("stdout_feedback")):
            raise ValueError("Expected live agent-iterations-v1 reports with three repeats")
        settings = (report["guide_sha256"], report["budget"], report.get("max_tokens"),
                    report.get("repeat_feedback", False))
        if conditions is not None and conditions != settings:
            raise ValueError("Guide, feedback or budgets differ across reports")
        conditions = settings
        for name, data in report["models"].items():
            if name in models:
                raise ValueError(f"Duplicate model {name}")
            models[name] = inspect_model(name, data, report["budget"]["turns"])
    if len(models) != 3:
        raise ValueError("Expected three distinct models")
    return models


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reports", nargs="+", type=Path)
    args = parser.parse_args()
    try:
        models = inspect_reports(json.loads(path.read_text()) for path in args.reports)
    except (ValueError, OSError, KeyError, TypeError) as error:
        parser.error(str(error))
    print(json.dumps(models, indent=2))
    if any(m["unavailable"] for m in models.values()):
        parser.exit(1, "Incomplete baseline. Inspect infrastructure failures before comparing models.\n")


if __name__ == "__main__":
    main()
