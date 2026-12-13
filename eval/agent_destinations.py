import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, replace
from functools import partial
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path

from agent_checks import BUDGET, MAX_TOKENS
from agent_eval import capture_guide
from agent_session import INSTRUCTIONS, adapter_turn, evaluate
from heldout_tasks import CASES


EXAMPLE = "For a pipeline named `result`, write `sink out = stdout from result`. "
CONDITIONS = ("original", "example", "feedback")
JOBS = [t for t, _ in CASES if t.task_id in ("T14", "T17", "T18", "T19", "T21", "T24")]
MODEL = "nvidia/nemotron-3-ultra-550b-a55b:free"


def blocks(reminders=False):
    orders = list(permutations(CONDITIONS))
    for repeat in (1, 2):
        for i, (task, order) in enumerate(zip(JOBS, orders, strict=True)):
            if reminders:
                order = ("original", "reminder") if i % 2 == 0 else ("reminder", "original")
            yield task, repeat, order if repeat == 1 else order[::-1]


def settings(original, example):
    if example.count(EXAMPLE) != 1 or example.replace(EXAMPLE, "") != original:
        raise ValueError("Expected only the stdout example to change")
    return dict(protocol="agent-destinations-v1", model=MODEL, budget=asdict(BUDGET),
                max_tokens=MAX_TOKENS, prompt_sha256=sha256(INSTRUCTIONS.encode()).hexdigest(),
                guide_sha256=[sha256(text.encode()).hexdigest() for text in (original, example)])


WINDOW = next(t for t in JOBS if t.task_id == "T17")
EXPLICIT = replace(WINDOW, prompt=WINDOW.prompt + " The exact stdout header must be unit,day,score,previous.")


def column_order(repeat):
    return (WINDOW, EXPLICIT) if repeat % 2 else (EXPLICIT, WINDOW)


def column_settings():
    return dict(protocol="agent-columns-v1", model=MODEL, max_tokens=MAX_TOKENS, budget=asdict(BUDGET),
                requests=[sha256(t.prompt.encode()).hexdigest() for t in (WINDOW, EXPLICIT)])


def write_groups(output, config, compare, schedule, workers):
    with output.open("x") as handle, ThreadPoolExecutor(max_workers=workers) as pool:
        print(json.dumps(config), file=handle, flush=True)
        for group in pool.map(compare, schedule):
            for session in group:
                print(json.dumps(session, separators=(",", ":")), file=handle, flush=True)


def run_columns(binary, adapter, output):
    guide, digest = capture_guide(binary)
    config = dict(**column_settings(), guide_sha256=digest, binary_sha256=sha256(binary.read_bytes()).hexdigest())
    agent = partial(adapter_turn, adapter.resolve(), MODEL, max_tokens=MAX_TOKENS)

    def pair(repeat):
        results = []
        for task in column_order(repeat):
            result = evaluate(binary, task, guide, agent, BUDGET)
            results.append(dict(repeat=repeat, explicit=task == EXPLICIT, **result))
            print(repeat, task == EXPLICIT, result["status"], result["turns"], flush=True)
        return results

    write_groups(output, config, pair, range(1, 5), 4)


def run(original, example, adapter, output, reminders=False):
    guides = [capture_guide(binary)[0] for binary in (original, example)]
    config = settings(*guides)
    if reminders:
        config["protocol"] = "agent-reminders-v1"
    config["binary_sha256"] = [sha256(b.read_bytes()).hexdigest() for b in (original, example)]
    agent = partial(adapter_turn, adapter.resolve(), MODEL, max_tokens=MAX_TOKENS)

    def compare(block):
        task, repeat, order = block
        sessions = []
        for condition in order:
            updated = condition in ("example", "feedback")
            session = evaluate(example if updated else original, task, guides[updated], agent, BUDGET,
                               stdout_feedback=condition in ("feedback", "reminder"))
            sessions.append(dict(repeat=repeat, condition=condition, **session))
            print(task.task_id, repeat, condition, session["status"], session["turns"], flush=True)
        return sessions

    write_groups(output, config, compare, blocks(reminders), len(JOBS))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--original", type=Path)
    mode.add_argument("--columns", action="store_true")
    for name in ("example", "adapter", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--reminders", action="store_true")
    args = parser.parse_args()
    if args.reminders and args.columns:
        parser.error("choose one study")
    if args.columns:
        run_columns(args.example, args.adapter, args.output)
    else:
        run(args.original, args.example, args.adapter, args.output, args.reminders)
