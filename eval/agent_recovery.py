import argparse
from collections import Counter
from dataclasses import asdict
from functools import partial
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

from agent_eval import TASKS, capture_guide, positive
from agent_session import Budget, Stall, Stop, adapter_turn, mcp, prepare, run_session, score


def probe(binary, task, stall, source):
    results = []
    try:
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            prepare(root, task).write_text(source)
            deadline = time.monotonic() + 30
            for call, prior in zip(stall.calls, stall.feedback, strict=True):
                name = call["name"]
                if (name, prior["error"]) in stall.repeated:
                    result = mcp(binary, root, deadline, call)
                    results.append(dict(name=name, before=prior["error"], after=result["error"]))
    except (Stop, OSError, ValueError, subprocess.SubprocessError):
        return None
    return results


def compare(binary, task, guide, agent, budget, fresh_first):
    binary = Path(binary).resolve()
    trace, drafts = [], []
    stop, ms = run_session(binary, task, guide, agent, budget, trace, drafts, pause=True)
    if not isinstance(stop, Stall):
        return dict(initial=score(binary, task, stop, ms, trace, drafts))
    initial = score(binary, task, "stalled", ms, trace, drafts)
    result = dict(initial=initial, tools_left=stop.tools_left, seconds_left=stop.seconds_left,
                  fresh_first=fresh_first, repeated=sorted(stop.repeated))
    for fresh in (fresh_first, not fresh_first):
        events, versions = trace.copy(), drafts.copy()
        status, duration = run_session(binary, task, guide, agent, budget, events, versions,
                                       resume=stop, fresh=fresh)
        tail = versions[len(drafts):]
        if status == "submitted" and not tail:
            status = initial["revisions"][-1]["result"]
        branch = score(binary, task, status, duration, events[len(trace):], tail)
        if tail and tail[0][0] == len(trace) + 1:
            branch["probe"] = probe(binary, task, stop, tail[0][1])
        result["fresh" if fresh else "full"] = branch
    return result


def summarize(starts):
    pairs = [r for r in starts if "full" in r]
    runs = [r[k] for r in starts for k in ("initial", "full", "fresh") if k in r]

    def cost(group):
        if any(r["status"] in ("time_limit", "adapter_unavailable") for r in group):
            return None
        amounts = [e.get("cost_microusd") for r in group for e in r["trace"]]
        return sum(amounts) if amounts and None not in amounts else None

    def unavailable(run):
        return (run["status"].endswith("_unavailable") or run.get("probe", []) is None
                or any(v["result"] == "grader_unavailable" for v in run["revisions"]))

    result = dict(starts=len(starts), pairs=len(pairs), unavailable=sum(map(unavailable, runs)),
                  cost_microusd=cost(runs), initial_statuses=Counter(r["initial"]["status"] for r in starts))
    for key in ("full", "fresh"):
        group = [r[key] for r in pairs]
        probes = [r["probe"] for r in group if r.get("probe")]
        result[key] = dict(
            next_edits=sum("probe" in r for r in group),
            cleared=sum(all(c["after"] is None for c in p) for p in probes),
            changed_error=sum(any(c["after"] and c["after"] != c["before"] for c in p) for p in probes),
            verified=sum(r["status"] == "verified" for r in group),
            verified_by_turn={
                str(n): sum(r[key]["status"] == "verified" and r["initial"]["turns"] + r[key]["turns"] <= n
                            for r in pairs) for n in (5, 10, 20)
            },
            statuses=Counter(r["status"] for r in group),
            turns=sum(r["turns"] for r in group),
            cost_microusd=cost(group),
        )
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--adapter", type=Path, required=True)
    parser.add_argument("--model", required=True)
    parser.add_argument("--task", action="append", choices=[t.task_id for t in TASKS])
    parser.add_argument("--repeats", type=positive, default=1)
    parser.add_argument("--max-output-tokens", type=positive, default=4096)
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--out-json", type=Path, required=True)
    args = parser.parse_args()
    if not args.adapter.is_file():
        parser.error("adapter does not exist")
    budget = Budget()
    guide, digest = capture_guide(args.dana_bin)
    tasks = [t for t in TASKS if not args.task or t.task_id in args.task]
    agent = partial(adapter_turn, args.adapter.resolve(), args.model, max_tokens=args.max_output_tokens)
    starts = []
    report = dict(protocol="agent-recovery-v1", model=args.model, guide_sha256=digest,
                  binary_sha256=hashlib.sha256(args.dana_bin.read_bytes()).hexdigest(),
                  budget=asdict(budget), max_tokens=args.max_output_tokens,
                  task_ids=[t.task_id for t in tasks], repeats=args.repeats, starts=starts)
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    with args.out_json.open("x") as output:
        for repeat in range(1, args.repeats + 1):
            for index, task in enumerate(tasks):
                result = compare(args.dana_bin, task, guide, agent, budget, bool((index + repeat) % 2))
                starts.append(dict(repeat=repeat, **result))
                report["summary"] = summarize(starts)
                output.seek(0)
                json.dump(report, output)
                output.truncate()
                output.flush()
                print(task.task_id, repeat, report["summary"], flush=True)
                if report["summary"]["unavailable"]:
                    return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
