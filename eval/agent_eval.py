import argparse
from collections import Counter
from dataclasses import asdict, replace
from functools import partial
import json
from pathlib import Path
import statistics

from agent_session import Budget, adapter_turn, evaluate
from contract_tasks import CASES as CONTRACT_CASES
from phase5_guide_eval import TASKS, capture_guide

PROTOCOL = "agent-iterations-v1"


def summary(runs, limit):
    completed = [r for r in runs if r["status"] == "verified"]
    events = [event for r in runs for event in r["trace"]]
    calls = [call for event in events for call in event["calls"]]
    cutoffs = sorted({k for k in (1, 3, 5, 10, 20, limit) if k <= limit})
    inspections = Counter(e["stdout_check"] for e in events if "stdout_check" in e)
    repeats = Counter()
    names, repeated_names = Counter(), Counter()
    for run in runs:
        labels = [d.get("name_error") for d in run["revisions"]]
        names.update(label for label in labels if label)
        repeated_names.update(a for a, b in zip(labels, labels[1:]) if a == b and a not in (None, "other"))
        errors = [set() for _ in run["revisions"]]
        for event in run["trace"]:
            if event["revision"]:
                errors[event["revision"] - 1].update(
                    c["error"] for c in event["calls"] if c["error"]
                )
        for before, after in zip(errors, errors[1:]):
            repeats.update(before & after)

    def total(key):
        if any(r["status"] in ("adapter_unavailable", "time_limit") for r in runs):
            return None
        if events and all(e.get(key) is not None for e in events):
            return sum(e[key] for e in events)
        return None

    def median(items):
        return statistics.median(items) if items else None

    return dict(
        sessions=len(runs), verified=len(completed),
        terminal_statuses=Counter(r["status"] for r in runs),
        verified_by_turn={str(k): sum(r["turns"] <= k for r in completed) for k in cutoffs},
        first_verified_draft_by_turn={
            str(k): sum(r["first_verified_turn"] is not None and r["first_verified_turn"] <= k
                        for r in runs) for k in cutoffs
        },
        first_draft_verified=sum(bool(r["revisions"]) and r["revisions"][0]["result"] == "verified"
                                 for r in runs),
        sessions_with_drafts=sum(bool(r["revisions"]) for r in runs),
        median_turns_completed=median([r["turns"] for r in completed]),
        median_turns_to_working_draft_completed=median([r["first_verified_turn"] for r in completed]),
        median_edits_completed=median([len(r["revisions"]) - 1 for r in completed]),
        median_author_ms=median([r["author_ms"] for r in runs]),
        draft_results=Counter(d["result"] for r in runs for d in r["revisions"]),
        tool_calls=Counter(call["name"] for call in calls),
        tool_errors=Counter(call["error"] for call in calls if call["error"]),
        repeated_errors=repeats,
        **(dict(stdout_checks=inspections) if inspections else {}),
        **(dict(name_errors=names, repeated_name_errors=repeated_names) if names else {}),
        invalid_actions=sum(event.get("error") == "invalid_action" for event in events),
        input_tokens=total("input_tokens"), output_tokens=total("output_tokens"),
        cost_microusd=total("cost_microusd"),
    )


def positive(text):
    value = int(text)
    if value < 1:
        raise argparse.ArgumentTypeError("must be positive")
    return value


def simulate(task):
    def turn(messages, timeout):
        context = json.loads(messages[-1]["content"])
        index = context["turn"]
        if index == 1:
            action = dict(tools=[dict(name="lock_catalog", arguments={})])
        elif index == 2:
            action = dict(source="invalid", tools=[dict(name="check", arguments=dict(file="job.dana"))])
        elif index == 3:
            if context["feedback"][0]["error"] != "E0002":
                raise AssertionError("missing repair diagnostic")
            action = dict(source=task.reference_solution,
                          tools=[dict(name=t, arguments=dict(file="job.dana")) for t in ("check", "test")])
        else:
            if any(result["error"] for result in context["feedback"]):
                raise AssertionError("reference failed the author tools")
            action = dict(submit=True)
        return dict(text=json.dumps(action))
    return turn


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--adapter", type=Path)
    mode.add_argument("--simulate", action="store_true")
    parser.add_argument("--model", action="append")
    parser.add_argument("--contracts", choices=("structured", "prose"),
                        help="use the output contract suite with the selected request format")
    parser.add_argument("--task", action="append")
    parser.add_argument("--repeats", type=positive, default=1)
    parser.add_argument("--max-turns", type=positive, default=Budget.turns)
    parser.add_argument("--max-tools", type=positive, default=Budget.tools)
    parser.add_argument("--max-output-tokens", type=positive)
    parser.add_argument("--repeat-feedback", action="store_true",
                        help="show a repair hint after a diagnostic repeats without a source edit")
    parser.add_argument("--stdout-feedback", action="store_true",
                        help="compare checked plans with requested stdout sink counts")
    parser.add_argument("--seconds", type=positive, default=Budget.seconds)
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--out-json", type=Path, required=True)
    args = parser.parse_args()
    if bool(args.model) != bool(args.adapter):
        parser.error("supply --model only with --adapter and at least once for live runs")
    if args.simulate and args.max_output_tokens is not None:
        parser.error("--max-output-tokens requires a model adapter")
    models = args.model or ["scripted-repair"]
    if len(set(models)) != len(models):
        parser.error("duplicate model, use --repeats")
    if args.adapter and not args.adapter.is_file():
        parser.error("adapter does not exist")
    budget = Budget(args.max_turns, args.max_tools, args.seconds)
    suite = TASKS
    if args.contracts:
        suite = [replace(t, structured=args.contracts == "structured") for t, _ in CONTRACT_CASES]
    if args.task and not set(args.task) <= {t.task_id for t in suite}:
        parser.error("choose tasks from " + ", ".join(t.task_id for t in suite))
    tasks = [t for t in suite if not args.task or t.task_id in args.task]
    guide, digest = capture_guide(args.dana_bin)
    report = dict(protocol=PROTOCOL, simulated=args.simulate, guide_sha256=digest,
                  budget=asdict(budget), repeats=args.repeats, repeat_feedback=args.repeat_feedback, models={})
    if args.contracts:
        report.update(protocol="agent-contract-sessions-v1", contracts=args.contracts)
    if args.stdout_feedback:
        report["stdout_feedback"] = True
    if args.max_output_tokens is not None:
        report["max_tokens"] = args.max_output_tokens
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    if args.out_json.exists():
        parser.error("choose a new --out-json path")
    with args.out_json.open("x") as output:
        for model in models:
            runs = []
            for repeat in range(1, args.repeats + 1):
                for task in tasks:
                    agent = simulate(task) if args.simulate else partial(
                        adapter_turn, args.adapter.resolve(), model, max_tokens=args.max_output_tokens
                    )
                    result = evaluate(args.dana_bin, task, guide, agent, budget,
                                      repeat_feedback=args.repeat_feedback, stdout_feedback=args.stdout_feedback)
                    runs.append(dict(repeat=repeat, **result))
                    totals = summary(runs, budget.turns)
                    report["models"][model] = dict(summary=totals, sessions=runs)
                    output.seek(0)
                    json.dump(report, output, indent=2)
                    output.write("\n")
                    output.truncate()
                    output.flush()
                    print(model, repeat, task.task_id, result["status"], flush=True)
            print(json.dumps(totals, indent=2))
    return int(any(r["status"].endswith("_unavailable")
                   or any(d["result"] == "grader_unavailable" for d in r["revisions"])
                   or (args.simulate and r["status"] != "verified")
                   for m in report["models"].values() for r in m["sessions"]))


if __name__ == "__main__":
    raise SystemExit(main())
