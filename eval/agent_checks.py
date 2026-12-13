import argparse
from collections import Counter
from dataclasses import asdict
from functools import partial
import hashlib
import json
from pathlib import Path
import re

from agent_baseline import validate_run
from agent_eval import TASKS, capture_guide, positive, simulate, summary
from agent_session import BATCH_INSTRUCTIONS, INSTRUCTIONS, Budget, adapter_turn, evaluate

PROTOCOL = "agent-checks-v1"
BINARY_PROTOCOL = "agent-binaries-v1"
BUDGET = Budget()
MAX_TOKENS = 4096


def conditions(model_index, task_index, repeat):
    first = bool((model_index + task_index + repeat) % 2)
    return first, not first


def prompt_hashes(compare_bins=False):
    if compare_bins:
        return {"both": hashlib.sha256(INSTRUCTIONS.encode()).hexdigest()}
    return {key: hashlib.sha256(prompt.encode()).hexdigest() for key, prompt in (
        ("original", INSTRUCTIONS), ("combined", INSTRUCTIONS + "\n" + BATCH_INSTRUCTIONS))}


def unavailable(run):
    return (run["status"].endswith("_unavailable")
            or any(d["result"] == "grader_unavailable" for d in run["revisions"]))


def checked_final_draft(run):
    passed = {c["name"] for e in run["trace"] if e["revision"] == len(run["revisions"])
              for c in e["calls"] if c["error"] is None}
    return {"check", "test"} <= passed


def metrics(runs):
    totals = summary(runs, BUDGET.turns)
    events = [e for r in runs for e in r["trace"]]
    queue = [e.get("queue_ms") for e in events]
    queue_ms = sum(queue) if queue and None not in queue and not any(
        r["status"] == "time_limit" for r in runs) else None
    author_ms = sum(r["author_ms"] for r in runs)
    revised = [e for e in events if e["changed"]]
    together = sum({"check", "test"} <= {c["name"] for c in e["calls"]} for e in revised)
    totals["verified_by_turn"]["2"] = sum(r["status"] == "verified" and r["turns"] <= 2 for r in runs)
    totals["first_verified_draft_by_turn"]["2"] = sum(
        r["first_verified_turn"] is not None and r["first_verified_turn"] <= 2 for r in runs)
    totals.update(
        turns=len(events), tools=sum(len(e["calls"]) for e in events),
        author_ms=author_ms, queue_ms=queue_ms,
        author_ms_without_queue=author_ms - queue_ms if queue_ms is not None else None,
        writes=len(revised), writes_checked_together=together,
        verified_with_both_checks=sum(checked_final_draft(r) for r in runs if r["status"] == "verified"),
        plan_failures=Counter(code for r in runs if r["status"] == "plan"
                              for code in r["revisions"][-1]["plan_failures"]),
    )
    return totals


def summarize(runs, compare_bins=False):
    variant, field = ("candidate", "candidate") if compare_bins else ("combined", "batch_guidance")
    groups = {"original": [], variant: []}
    outcomes = Counter()
    for i in range(0, len(runs) - 1, 2):
        pair = runs[i:i + 2]
        if any(unavailable(r) for r in pair):
            continue
        control, candidate = sorted(pair, key=lambda r: r[field])
        groups["original"].append(control)
        groups[variant].append(candidate)
        original_ok = control["status"] == "verified"
        candidate_ok = candidate["status"] == "verified"
        if original_ok == candidate_ok:
            outcomes["both" if original_ok else "neither"] += 1
        else:
            outcomes["original" if original_ok else variant] += 1
    return dict(complete_pairs=sum(outcomes.values()), verified_pairs=outcomes,
                **{key: metrics(group) for key, group in groups.items()})


def verify_report(report):
    compare_bins = report["protocol"] == BINARY_PROTOCOL
    field, forbidden = ("candidate", "batch_guidance") if compare_bins else ("batch_guidance", "candidate")
    for key in ("guide_sha256", "binary_sha256"):
        if (not re.fullmatch("[0-9a-f]{64}", report[key])
                or compare_bins != ("candidate_" + key in report)
                or compare_bins and not re.fullmatch("[0-9a-f]{64}", report["candidate_" + key])):
            raise ValueError("Missing or unexpected comparison digest")
    if (report["protocol"] not in (PROTOCOL, BINARY_PROTOCOL) or report["budget"] != asdict(BUDGET)
            or report["max_tokens"] != MAX_TOKENS or report["prompts"] != prompt_hashes(compare_bins)
            or report["repeats"] < 1 or not report["models"] or not report["tasks"]):
        raise ValueError("Unexpected comparison settings")
    names = [m["model"] for m in report["models"]]
    if (len(names) != len(set(names))
            or report["tasks"] != [t.task_id for t in TASKS if t.task_id in report["tasks"]]):
        raise ValueError("Duplicate models or invalid task list")
    for m, model in enumerate(report["models"]):
        runs = model["sessions"]
        expected = [(task, n, enabled, position == 0)
                    for n in range(1, report["repeats"] + 1)
                    for i, task in enumerate(report["tasks"])
                    for position, enabled in enumerate(conditions(m, i, n))]
        if [(r["task"], r["repeat"], r[field], r["first"]) for r in runs] != expected:
            raise ValueError("Incomplete or misordered comparison")
        for run in runs:
            if forbidden in run:
                raise ValueError("Mixed comparison conditions")
            validate_run(model["model"], run, BUDGET.turns)
            if unavailable(run) or sum(len(e["calls"]) for e in run["trace"]) > BUDGET.tools:
                raise ValueError("Unavailable session or invalid tool budget")
            revision = 0
            for e in run["trace"]:
                revision += int(e["changed"])
                if e["revision"] != revision:
                    raise ValueError("Tool calls tied to an inconsistent revision")
                if not 0 <= e.get("queue_ms", 0) <= e["model_ms"] or "edit" in e or "repair_hint" in e or "stdout_check" in e:
                    raise ValueError("Unexpected timing or intervention")
        if model["summary"] != summarize(runs, compare_bins):
            raise ValueError("Comparison summary differs from session traces")


def new_report(binary, guide_digest, tasks, repeats, simulated=False, candidate=None):
    report = dict(protocol=BINARY_PROTOCOL if candidate else PROTOCOL, simulated=simulated,
                  models=[], repeats=repeats, tasks=[t.task_id for t in tasks], guide_sha256=guide_digest,
                  binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                  prompts=prompt_hashes(bool(candidate)), budget=asdict(BUDGET), max_tokens=MAX_TOKENS)
    if candidate:
        path, digest = candidate
        report.update(candidate_binary_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                      candidate_guide_sha256=digest)
    return report


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--adapter", type=Path)
    mode.add_argument("--simulate", action="store_true")
    parser.add_argument("--model", action="append")
    parser.add_argument("--task", action="append", choices=[t.task_id for t in TASKS])
    parser.add_argument("--repeats", type=positive, default=1)
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--candidate-bin", type=Path,
                        help="compare two Dana binaries and their guides with the same original instructions")
    parser.add_argument("--out-json", type=Path, required=True)
    args = parser.parse_args()
    if bool(args.model) != bool(args.adapter) or (args.adapter and not args.adapter.is_file()):
        parser.error("live runs require --model and an existing --adapter")
    names = args.model or ["scripted-repair"]
    if len(set(names)) != len(names):
        parser.error("models must be distinct")
    tasks = [t for t in TASKS if t.task_id in args.task] if args.task else TASKS[:4]
    guide, digest = capture_guide(args.dana_bin)
    compare_bins = args.candidate_bin is not None
    candidate = None
    variants = [(args.dana_bin, guide, False)]
    if compare_bins:
        candidate_guide, candidate_digest = capture_guide(args.candidate_bin)
        candidate = (args.candidate_bin, candidate_digest)
        variants.append((args.candidate_bin, candidate_guide, False))
    else:
        variants.append((args.dana_bin, guide, True))
    report = new_report(args.dana_bin, digest, tasks, args.repeats, args.simulate, candidate)
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    with args.out_json.open("x") as output:
        for m, name in enumerate(names):
            runs = []
            group = dict(model=name, sessions=runs)
            report["models"].append(group)
            for n in range(1, args.repeats + 1):
                for i, task in enumerate(tasks):
                    for position, enabled in enumerate(conditions(m, i, n)):
                        agent = simulate(task) if args.simulate else partial(
                            adapter_turn, args.adapter.resolve(), name, max_tokens=MAX_TOKENS)
                        binary, text, batch = variants[enabled]
                        run = evaluate(binary, task, text, agent, BUDGET, batch_guidance=batch)
                        run["candidate" if compare_bins else "batch_guidance"] = enabled
                        runs.append(dict(repeat=n, first=position == 0, **run))
                        group["summary"] = summarize(runs, compare_bins)
                        output.seek(0)
                        json.dump(report, output)
                        output.truncate()
                        output.flush()
                        print(name, task.task_id, n, enabled, run["status"], run["turns"], flush=True)
                        if unavailable(run) or (args.simulate and run["status"] != "verified"):
                            return 1
    verify_report(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
