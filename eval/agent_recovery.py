import argparse
from collections import Counter
from dataclasses import asdict
from functools import partial
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from agent_eval import TASKS, capture_guide, positive
from agent_session import Budget, Stall, Stop, adapter_turn, mcp, prepare, run_session, score


def parser_change(prior, result, original, source):
    def first_line(text):
        return text.partition("\n")[0].partition("\\n")[0]

    header = first_line(prior["text"])
    match = re.fullmatch(r"error\[E0002\]: job\.dana:([0-9]+):[0-9]+: .*", header)
    if not match:
        return {}
    index = int(match[1]) - 1
    before, after = original.split("\n"), source.split("\n")
    if not 0 <= index < len(before):
        return {}
    return dict(line_changed=index >= len(after) or before[index] != after[index],
                same_site=result["error"] == "E0002" and first_line(result["text"]) == header)


def probe(binary, task, stall, source, original=None):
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
                    record = dict(name=name, before=prior["error"], after=result["error"])
                    if original is not None and prior["error"] == "E0002":
                        record.update(parser_change(prior, result, original, source))
                    results.append(record)
    except (Stop, OSError, ValueError, subprocess.SubprocessError):
        return None
    return results


def compare(binary, task, guide, agent, budget, candidate_first, *, candidate="fresh"):
    if candidate not in ("fresh", "edit"):
        raise ValueError("Unknown recovery experiment")
    binary = Path(binary).resolve()
    trace, drafts = [], []
    stop, ms = run_session(binary, task, guide, agent, budget, trace, drafts, pause=True)
    if not isinstance(stop, Stall):
        return dict(initial=score(binary, task, stop, ms, trace, drafts))
    initial = score(binary, task, "stalled", ms, trace, drafts)
    result = dict(initial=initial, tools_left=stop.tools_left, seconds_left=stop.seconds_left,
                  repeated=sorted(stop.repeated))
    result[f"{candidate}_first"] = candidate_first
    for key in ((candidate, "full") if candidate_first else ("full", candidate)):
        events, versions = trace.copy(), drafts.copy()
        status, duration = run_session(binary, task, guide, agent, budget, events, versions,
                                       resume=stop, fresh=key == "fresh", allow_edit=key == "edit")
        tail = versions[len(drafts):]
        if status == "submitted" and not tail:
            status = initial["revisions"][-1]["result"]
        branch = score(binary, task, status, duration, events[len(trace):], tail)
        if tail:
            immediate = tail[0][0] == len(trace) + 1
            if candidate == "edit":
                branch["probe" if immediate else "later_probe"] = probe(
                    binary, task, stop, tail[0][1], drafts[-1][1])
            elif immediate:
                branch["probe"] = probe(binary, task, stop, tail[0][1])
        result[key] = branch
    return result


def summarize(starts, candidate="fresh"):
    pairs = [r for r in starts if "full" in r]
    runs = [r[k] for r in starts for k in ("initial", "full", candidate) if k in r]

    def cost(group):
        if any(r["status"] in ("time_limit", "adapter_unavailable") for r in group):
            return None
        amounts = [e.get("cost_microusd") for r in group for e in r["trace"]]
        return sum(amounts) if amounts and None not in amounts else None

    def unavailable(run):
        return (run["status"].endswith("_unavailable") or run.get("probe", []) is None
                or run.get("later_probe", []) is None
                or any(v["result"] == "grader_unavailable" for v in run["revisions"]))

    result = dict(starts=len(starts), pairs=len(pairs), unavailable=sum(map(unavailable, runs)),
                  cost_microusd=cost(runs), initial_statuses=Counter(r["initial"]["status"] for r in starts))
    if candidate == "edit":
        pairs = [r for r in pairs if not any(unavailable(r[k]) for k in ("initial", "full", "edit"))]
        result["complete_pairs"] = len(pairs)
    for key in ("full", candidate):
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
        if candidate == "edit":
            attempts = [r.get("probe") or r.get("later_probe") or [] for r in group]
            parser = [p for p in attempts if any("same_site" in c for c in p)]
            result[key].update(
                edited=sum(bool(r["revisions"]) for r in group),
                fragment_outcomes=Counter(e["edit"] for r in group for e in r["trace"] if "edit" in e),
                used_fragment=sum(any(e.get("edit") == "applied" for e in r["trace"]) for r in group),
                parser_edits=len(parser),
                line_changed=sum(any(c.get("line_changed") for c in p) for p in parser),
                same_site=sum(any(c.get("same_site") for c in p) for p in parser),
                unknown_site=sum(any(c.get("same_site", False) is None for c in p)
                                 and not any(c.get("same_site") for c in p) for p in parser),
            )
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--adapter", type=Path, required=True)
    parser.add_argument("--model", required=True)
    parser.add_argument("--candidate", choices=("fresh", "edit"), default="fresh")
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
    if args.candidate == "edit":
        report["protocol"] = "agent-edit-v1"
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    with args.out_json.open("x") as output:
        for repeat in range(1, args.repeats + 1):
            for index, task in enumerate(tasks):
                result = compare(args.dana_bin, task, guide, agent, budget, bool((index + repeat) % 2),
                                 candidate=args.candidate)
                starts.append(dict(repeat=repeat, **result))
                report["summary"] = summarize(starts, args.candidate)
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
