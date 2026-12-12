import argparse
from collections import Counter
from dataclasses import asdict
from functools import partial
import hashlib
import json
from pathlib import Path

from agent_eval import TASKS, capture_guide, positive
from agent_session import Budget, adapter_turn, run_session, score
from phase5_mutations import replace_once

BUDGET = Budget(turns=3, tools=6, seconds=240)
PROMPT = """Repair one defect in the existing job.dana so it meets the original request.
Read current_source and the initial check result. Preserve unrelated code and tests.
Return one JSON object per turn. No Markdown. Use edit to replace a single exact fragment.
The old text must occur exactly once. Whole-file replacements are disabled.
{"edit":{"old":"wrong fragment","new":"correct fragment"},"tools":[{"name":"check","arguments":{"file":"job.dana"}}]}
Use tools or submit on each turn. You may submit with an edit. Tools act on the revised file.
Submit with {"submit":true} when done. Finish within the stated budget."""
BATCH = """When editing, run check and test together so there is time to submit.
{"edit":{"old":"wrong fragment","new":"correct fragment"},"tools":[{"name":"check","arguments":{"file":"job.dana"}},{"name":"test","arguments":{"file":"job.dana"}}]}
If both pass and the job meets the request, submit on the next turn. Do not repeat a successful check on unchanged code."""
CASES = {
    "file_table": ("T01", "fake_file(receipts, table {", "fake_file(receipts, {", "check"),
    "total_field": ("T01", "sum(.amount)", "sum(.amunt)", "check"),
    "pay_filter": ("T02", ".net > 0.00", ".net >= 0.00", "output_mismatch"),
    "pay_helper": ("T02", "net_pay(.gross, .bonus)", "net_pay(.gross, .extra)", "check"),
    "join_separator": ("T03", "| --- | --- | --- |\n    | 10", "| --- | --- |\n    | 10", "check"),
    "join_headcount": ("T03", "count_distinct(.student_id)", "count()", "test"),
}


def repair(binary, guide, case, agent, prompt=PROMPT):
    task_id, correct, defect, expected = CASES[case]
    task = next(t for t in TASKS if t.task_id == task_id)
    source = replace_once(task.reference_solution, correct, defect)
    trace, drafts = [], [(0, source)]
    binary = Path(binary).resolve()
    status, ms = run_session(binary, task, guide, agent, BUDGET, trace, drafts, repair_prompt=prompt)
    run = score(binary, task, status, ms, trace, drafts)
    seed = run["revisions"].pop(0)
    if seed["result"] != expected and seed["result"] != "grader_unavailable":
        raise ValueError(f"Unexpected starting grade for {case}")
    return dict(case=case, seed=seed, exact=drafts[-1][1] == task.reference_solution, **run)


def scripted(case):
    _, correct, defect, _ = CASES[case]

    def agent(messages, timeout):
        return dict(text=json.dumps(dict(edit=dict(old=defect, new=correct), submit=True)))

    return agent


def summarize(runs):
    events = [e for r in runs for e in r["trace"]]
    unavailable = sum(r["status"].endswith("_unavailable") or r["seed"]["result"] == "grader_unavailable"
                      or any(v["result"] == "grader_unavailable" for v in r["revisions"]) for r in runs)
    return dict(
        starts=len(runs), unavailable=unavailable,
        applied=sum(bool(r["revisions"]) for r in runs),
        working_by_turn={str(n): sum(r["first_verified_turn"] is not None and r["first_verified_turn"] <= n
                                     for r in runs) for n in range(1, BUDGET.turns + 1)},
        checked_together=sum(any({"check", "test"} <= {c["name"] for c in e["calls"]}
                                 for e in r["trace"] if e.get("edit") == "applied") for r in runs),
        verified_by_turn={str(n): sum(r["status"] == "verified" and r["turns"] <= n for r in runs)
                          for n in range(1, BUDGET.turns + 1)},
        exact_verified=sum(r["exact"] and r["status"] == "verified" for r in runs),
        statuses=Counter(r["status"] for r in runs),
        turns=len(events), tools=sum(len(e["calls"]) for e in events),
        edits=Counter(e["edit"] for e in events if "edit" in e),
        invalid_actions=sum(e.get("error") == "invalid_action" for e in events),
    )


def verify_report(report):
    prompt = PROMPT + ("\n" + BATCH if report["batch_guidance"] else "")
    if (report["protocol"] != "agent-fragments-v1" or report["budget"] != asdict(BUDGET)
            or report["prompt_sha256"] != hashlib.sha256(prompt.encode()).hexdigest()
            or report["cases"] != list(CASES) or report["repeats"] < 1):
        raise ValueError("Unexpected repair protocol")
    runs = report["runs"]
    expected = Counter((case, n) for case in CASES for n in range(1, report["repeats"] + 1))
    if Counter((r["case"], r["repeat"]) for r in runs) != expected:
        raise ValueError("Missing or duplicated repair trial")
    for run in runs:
        task, _, _, failure = CASES[run["case"]]
        events, edits = run["trace"], run["revisions"]
        if run["task"] != task or run["seed"]["turn"] != 0 or run["seed"]["result"] != failure:
            raise ValueError("Unexpected starting draft")
        if (not 0 <= run["turns"] <= BUDGET.turns
                or [e["turn"] for e in events] != list(range(1, run["turns"] + 1))
                or sum(len(e["calls"]) for e in events) > BUDGET.tools):
            raise ValueError("Inconsistent repair budget")
        applied = [e["turn"] for e in events if e.get("edit") == "applied"]
        if applied != [e["turn"] for e in events if e["changed"]] or applied != [v["turn"] for v in edits]:
            raise ValueError("Revision without a matching fragment")
        first = next((v["turn"] for v in edits if v["result"] == "verified"), None)
        if (first != run["first_verified_turn"]
                or (run["status"] == "verified" and (not edits or edits[-1]["result"] != "verified"))):
            raise ValueError("Inconsistent repair grade")
    totals = summarize(runs)
    if totals["unavailable"] or totals != report["summary"]:
        raise ValueError("Unavailable trial or inconsistent summary")
    return totals


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--adapter", type=Path)
    mode.add_argument("--simulate", action="store_true")
    parser.add_argument("--model")
    parser.add_argument("--batch-guidance", action="store_true")
    parser.add_argument("--repeats", type=positive, default=1)
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--out-json", type=Path, required=True)
    args = parser.parse_args()
    if bool(args.model) != bool(args.adapter) or (args.adapter and not args.adapter.is_file()):
        parser.error("live runs require --model and an existing --adapter")
    guide, digest = capture_guide(args.dana_bin)
    prompt = PROMPT + ("\n" + BATCH if args.batch_guidance else "")
    runs = []
    report = dict(protocol="agent-fragments-v1", simulated=args.simulate, model=args.model,
                  guide_sha256=digest, binary_sha256=hashlib.sha256(args.dana_bin.read_bytes()).hexdigest(),
                  batch_guidance=args.batch_guidance, prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
                  budget=asdict(BUDGET),
                  max_tokens=4096, cases=list(CASES), repeats=args.repeats, runs=runs)
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    with args.out_json.open("x") as output:
        for repeat in range(1, args.repeats + 1):
            for case in CASES:
                agent = scripted(case) if args.simulate else partial(
                    adapter_turn, args.adapter.resolve(), args.model, max_tokens=4096)
                run = repair(args.dana_bin, guide, case, agent, prompt)
                runs.append(dict(repeat=repeat, **run))
                report["summary"] = summarize(runs)
                output.seek(0)
                json.dump(report, output, indent=2)
                output.truncate()
                output.flush()
                print(case, repeat, run["status"], run["turns"], flush=True)
                if report["summary"]["unavailable"] or (args.simulate and run["status"] != "verified"):
                    return 1
    verify_report(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
