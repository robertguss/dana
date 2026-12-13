import argparse
from dataclasses import replace
from functools import partial
import json
from pathlib import Path

from agent_contracts import BUDGET, CASES, FREEZE, MAX_TOKENS, MODELS, digest, fingerprint
from agent_destinations import write_groups
from agent_session import adapter_turn, classify, run_session, score
from phase5_guide_eval import capture_guide, grade_source


TASK = next(t for t, _ in CASES if t.task_id == "T32")
CLEAR = replace(TASK, prompt=TASK.prompt.replace(
    "Keep nonnegative balances, replacing the input measures with the balance.",
    "Exclude workers whose remaining days are negative. Include workers with zero remaining days. "
    "Replace the input measures with the balance.",
))
RELAXED = replace(TASK, required_explain_substrings=tuple(s for s in TASK.required_explain_substrings
                                                         if s != "where("))
MODEL = MODELS[1]
ARCHIVE = FREEZE.with_name("2026-12-13-filter.jsonl")


def order(repeat):
    return (TASK, CLEAR) if repeat % 2 else (CLEAR, TASK)


def settings():
    return dict(protocol="agent-filter-v1", protocol_sha256=digest(FREEZE), model=MODEL,
                requests=[fingerprint(t) for t in (TASK, CLEAR)])


def attempt(binary, guide, agent, task, repeat):
    trace, drafts = [], []
    status, ms = run_session(binary, task, guide, agent, BUDGET, trace, drafts)
    run = score(binary, task, status, ms, trace, drafts)
    if run["status"] == "plan" and run["revisions"][-1]["plan_failures"] == ["requirement_4"]:
        run["without_filter_requirement"] = classify(grade_source(binary, RELAXED, drafts[-1][1]))
    return dict(model=MODEL, repeat=repeat, explicit=task == CLEAR, **run)


def run(binary, adapter, output):
    frozen = json.loads(FREEZE.read_text())
    guide, guide_hash = capture_guide(binary)
    if (digest(binary) != frozen["binary_sha256"] or guide_hash != frozen["guide_sha256"]
            or fingerprint(TASK) != frozen["requests"]["T32"][1]
            or digest(adapter) != frozen["files_sha256"]["heldout_free.py"]):
        raise ValueError("Unexpected filter study conditions")
    agent = partial(adapter_turn, adapter.resolve(), MODEL, max_tokens=MAX_TOKENS)

    def pair(repeat):
        return [attempt(binary, guide, agent, t, repeat) for t in order(repeat)]

    write_groups(output, settings(), pair, range(1, 5), 4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("binary", "adapter", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    run(args.binary.resolve(), args.adapter, args.output)
