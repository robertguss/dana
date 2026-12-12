import argparse
from collections import Counter
from dataclasses import asdict
from functools import partial
import hashlib
import json
from pathlib import Path

from agent_baseline import validate_run
from agent_checks import BUDGET, metrics, unavailable
from agent_eval import TASKS, capture_guide, positive, simulate
from agent_session import INSTRUCTIONS, PARSER_ERRORS, PUNCTUATION, Stall, adapter_turn, run_session, score

PROTOCOL = "agent-limits-v1"
LIMITS = (4096, 8192)


def order(repeat):
    return LIMITS if repeat % 2 else LIMITS[::-1]


def compare(binary, task, guide, agent, repeat, budget=BUDGET):
    binary = Path(binary).resolve()
    trace, drafts = [], []
    status, duration = run_session(binary, task, guide, partial(agent, max_tokens=LIMITS[0]),
                                   budget, trace, drafts, pause_on_parser=True)
    if not isinstance(status, Stall):
        return dict(repeat=repeat, initial=score(binary, task, status, duration, trace, drafts))
    initial = score(binary, task, "paused", duration, trace, drafts)
    result = dict(repeat=repeat, initial=initial, tools_left=status.tools_left,
                  seconds_left=status.seconds_left, branches=[])
    for cap in order(repeat):
        events, versions = trace.copy(), drafts.copy()
        end, ms = run_session(binary, task, guide, partial(agent, max_tokens=cap),
                              budget, events, versions, resume=status)
        run = score(binary, task, end, duration + ms, events, versions)
        result["branches"].append(dict(max_tokens=cap, **run))
    return result


def runs(start):
    return [start["initial"], *start.get("branches", [])]


def summarize(starts):
    groups = {str(cap): [] for cap in LIMITS}
    initial = Counter()
    outcomes = Counter()
    events = []
    outages = 0
    for start in starts:
        head = start["initial"]
        events.extend(head["trace"])
        for branch in start.get("branches", []):
            events.extend(branch["trace"][head["turns"]:])
        if any(unavailable(r) for r in runs(start)):
            outages += 1
            continue
        if head["status"] != "paused":
            continue
        error = head["revisions"][-1]["parser_error"]
        initial[(error["expected"], error["found"])] += 1
        verified = []
        for branch in start["branches"]:
            key = str(branch["max_tokens"])
            groups[key].append(branch)
            if branch["status"] == "verified":
                verified.append(key)
        outcome = "neither" if not verified else "both" if len(verified) == 2 else verified[0]
        outcomes[outcome] += 1

    def usage(key):
        if not events or outages or any(e.get(key) is None for e in events):
            return None
        if any(r["status"] == "time_limit" for s in starts for r in runs(s)):
            return None
        return sum(e[key] for e in events)

    return dict(starts=len(starts), unavailable=outages, complete_pairs=sum(outcomes.values()),
                initial_statuses=Counter(s["initial"]["status"] for s in starts),
                parser_errors=[dict(expected=a, found=b, count=n) for (a, b), n in sorted(initial.items())],
                verified_pairs=outcomes, responses=len(events), input_tokens=usage("input_tokens"),
                output_tokens=usage("output_tokens"), cost_microusd=usage("cost_microusd"),
                limits={key: metrics(group) for key, group in groups.items()})


def new_report(binary, guide_digest, model, task, repeats, simulated=False):
    return dict(protocol=PROTOCOL, model=model, task=task.task_id, simulated=simulated, repeats=repeats,
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), guide_sha256=guide_digest,
                prompt_sha256=hashlib.sha256(INSTRUCTIONS.encode()).hexdigest(),
                budget=asdict(BUDGET), limits=list(LIMITS), starts=[])


def verify_report(report):
    expected_repeats = list(range(1, report["repeats"] + 1))
    if (report["protocol"] != PROTOCOL or report["budget"] != asdict(BUDGET)
            or report["limits"] != list(LIMITS) or report["task"] not in {t.task_id for t in TASKS}
            or report["prompt_sha256"] != hashlib.sha256(INSTRUCTIONS.encode()).hexdigest()
            or not expected_repeats or [s["repeat"] for s in report["starts"]] != expected_repeats):
        raise ValueError("Invalid settings or missing starts")
    for start in report["starts"]:
        head = start["initial"]
        for run in runs(start):
            validate_run(report["model"], run, BUDGET.turns)
            if run["task"] != report["task"] or unavailable(run):
                raise ValueError("Unexpected task or unavailable session")
            if sum(len(e["calls"]) for e in run["trace"]) > BUDGET.tools:
                raise ValueError("Tool budget exceeded")
            for draft in run["revisions"]:
                if draft["diagnostic"] == "E0002":
                    label = draft["parser_error"]
                    if (set(label) != {"expected", "found"}
                            or label["expected"] not in {*PARSER_ERRORS.values(), "other"}
                            or label["found"] not in {*PUNCTUATION.values(), "word", "number", "line_end", "other"}):
                        raise ValueError("Invalid parser label")
            revision = 0
            for event in run["trace"]:
                revision += int(event["changed"])
                if (event["revision"] != revision or "edit" in event or "repair_hint" in event
                        or not 0 <= event.get("queue_ms", 0) <= event["model_ms"]):
                    raise ValueError("Unexpected revision or intervention")
        errors = [e["turn"] for e in head["trace"] if e["revision"] and e["turn"] < BUDGET.turns
                  and any(c["name"] in ("check", "test") and c["error"] == "E0002" for c in e["calls"])]
        if not errors:
            if "branches" in start or head["status"] == "paused":
                raise ValueError("No parser failure to resume")
            continue
        if (errors != [head["turns"]] or head["status"] != "paused"
                or head["revisions"][-1]["diagnostic"] != "E0002"
                or start["tools_left"] != BUDGET.tools - sum(len(e["calls"]) for e in head["trace"])
                or not 0 < start["seconds_left"] <= BUDGET.seconds
                or tuple(r["max_tokens"] for r in start["branches"]) != order(start["repeat"])):
            raise ValueError("Invalid pause or branch order")
        for run in start["branches"]:
            if (run["trace"][:head["turns"]] != head["trace"] or run["author_ms"] < head["author_ms"]
                    or run["revisions"][:len(head["revisions"])] != head["revisions"]):
                raise ValueError("Branches must share the entire initial session")
    if summarize(report["starts"]) != report["summary"]:
        raise ValueError("Summary differs from traces")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--adapter", type=Path)
    mode.add_argument("--simulate", action="store_true")
    parser.add_argument("--model")
    parser.add_argument("--task", choices=[t.task_id for t in TASKS], default="T02")
    parser.add_argument("--repeats", type=positive, default=1)
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--out-json", type=Path, required=True)
    args = parser.parse_args()
    if bool(args.adapter) != bool(args.model) or (args.adapter and not args.adapter.is_file()):
        parser.error("live runs require --model and an existing adapter")
    task = next(t for t in TASKS if t.task_id == args.task)
    guide, digest = capture_guide(args.dana_bin)
    report = new_report(args.dana_bin, digest, args.model or "scripted-repair", task, args.repeats, args.simulate)
    if args.simulate:
        scripted = simulate(task)

        def agent(messages, timeout, *, max_tokens):
            return scripted(messages, timeout)
    else:
        agent = partial(adapter_turn, args.adapter.resolve(), args.model)
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    with args.out_json.open("x") as output:
        for n in range(1, args.repeats + 1):
            start = compare(args.dana_bin, task, guide, agent, n)
            report["starts"].append(start)
            totals = report["summary"] = summarize(report["starts"])
            output.seek(0)
            json.dump(report, output)
            output.truncate()
            output.flush()
            print(n, totals["initial_statuses"], totals["verified_pairs"], flush=True)
            if totals["unavailable"] or (args.simulate and totals["verified_pairs"]["both"] != n):
                return 1
    verify_report(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
