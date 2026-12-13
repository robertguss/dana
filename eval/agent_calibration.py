import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, replace
from hashlib import sha256
import json
from pathlib import Path

from agent_checks import MAX_TOKENS
from agent_eval import TASKS, capture_guide
from agent_session import Budget, INSTRUCTIONS, adapter_turn, run_session, score


MODEL = "recursive/flint-v1.1:free"
TASK = TASKS[5]
LIMIT = Budget(turns=4)
REQUEST = " Write job.dana on turn one using source and request check and test together. Submit if both pass."
MODES = ("author_full", "copy_brief", "copy_full", "author_brief")


def assignment(mode):
    request = TASK.prompt + REQUEST
    if mode.startswith("copy"):
        request += "\nUse this exact supplied source, including the final newline.\n" + TASK.reference_solution
    return replace(TASK, prompt=request)


def settings():
    return dict(protocol="agent-calibration-v1", model=MODEL, budget=asdict(LIMIT), max_tokens=MAX_TOKENS,
                prompt_sha256=sha256(INSTRUCTIONS.encode()).hexdigest(),
                requests={m: sha256(assignment(m).prompt.encode()).hexdigest() for m in MODES})


def schedule():
    for index in range(len(MODES)):
        for mode in MODES[index:] + MODES[:index]:
            yield index + 1, mode


def shape(text):
    if not text.strip():
        return "empty"
    if text.lstrip().startswith("```"):
        return "fenced"
    try:
        body = json.loads(text)
    except (ValueError, RecursionError):
        return "non_json"
    if not isinstance(body, dict):
        return "non_object"
    if "source" in body:
        return "source_object"
    return "other_object"


def calibrate(binary, guide, agent, repeat, mode):
    task = assignment(mode)
    shapes, trace, drafts = [], [], []

    def observed(messages, timeout):
        reply = agent(messages, timeout)
        shapes.append(shape(reply["text"]))
        return reply

    context = guide if mode.endswith("full") else ""
    status, elapsed = run_session(binary.resolve(), task, context, observed, LIMIT, trace, drafts)
    session = score(binary.resolve(), task, status, elapsed, trace, drafts)
    invalid = [shapes[i] for i, event in enumerate(trace) if event.get("error") == "invalid_action"]
    exact = bool(drafts) and drafts[0][1] == task.reference_solution
    return dict(repeat=repeat, mode=mode, exact_first_write=exact, invalid_shapes=invalid, **session)


def run(binary, adapter, output):
    guide, digest = capture_guide(binary)
    config = dict(**settings(), guide_sha256=digest, binary_sha256=sha256(binary.read_bytes()).hexdigest())

    def agent(messages, timeout):
        return adapter_turn(adapter.resolve(), MODEL, messages, timeout, max_tokens=MAX_TOKENS)

    def start(slot):
        session = calibrate(binary, guide, agent, *slot)
        print(*slot, session["status"], session["turns"], len(session["revisions"]), flush=True)
        return session

    with output.open("x") as handle, ThreadPoolExecutor(max_workers=4) as pool:
        print(json.dumps(config), file=handle, flush=True)
        for session in pool.map(start, schedule()):
            print(json.dumps(session, separators=(",", ":")), file=handle, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("binary", "adapter", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    run(args.binary, args.adapter, args.output)
