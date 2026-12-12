import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
from functools import partial
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil

from agent_checks import BUDGET, MAX_TOKENS
from agent_session import INSTRUCTIONS, adapter_turn, evaluate
from heldout_tasks import CASES
from phase5_guide_eval import capture_guide, grade_source

ROOT = Path(__file__).resolve().parent
FREEZE = ROOT / "results/2026-12-12-heldout-protocol.json"
MODELS = ("meta/muse-ember-1.1:free", "nvidia/nemotron-3-ultra-550b-a55b:free", "recursive/flint-v1.1:free")
WORKERS = 12


def schedule():
    for repeat in range(1, 4):
        for index, (task, _) in enumerate(CASES):
            for offset in range(len(MODELS)):
                yield MODELS[(index + repeat - 1 + offset) % len(MODELS)], task, repeat


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def protocol(binary, guide_hash):
    files = ("heldout_tasks.py", "phase5_fixtures.py", "phase5_outputs.py", "phase5_guide_eval.py",
             "phase5_task_model.py", "agent_session.py", "heldout_free.py", "agent_heldout.py")
    return dict(protocol="agent-heldout-v1", binary_sha256=digest(binary), guide_sha256=guide_hash,
                prompt_sha256=sha256(INSTRUCTIONS.encode()).hexdigest(), budget=asdict(BUDGET),
                max_tokens=MAX_TOKENS, workers=WORKERS, retries=0, models=list(MODELS),
                tasks=[t.task_id for t, _ in CASES], repeats=3,
                files_sha256={name: digest(ROOT / name) for name in files})


def preflight(binary):
    for task, wrong in CASES:
        positive = grade_source(binary, task, task.reference_solution)
        negative = grade_source(binary, task, wrong)
        if not positive.passed or negative.note not in ("outputs: stdout mismatch", "outputs: report mismatch"):
            raise ValueError(f"{task.task_id} failed controls: {positive.note}, {negative.note}")


def run(binary, folder):
    guide, guide_hash = capture_guide(binary)
    if protocol(binary, guide_hash) != json.loads(FREEZE.read_text()):
        raise ValueError("Conditions differ from the frozen protocol")
    if not os.environ.get("DANA_EVAL_API_KEY"):
        raise ValueError("Missing DANA_EVAL_API_KEY")
    preflight(binary)
    folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    adapter = folder / "heldout_free.py"
    shutil.copyfile(ROOT / adapter.name, adapter)

    def start(indexed):
        index, (model, task, repeat) = indexed
        path = folder / f"{index:03}.json"
        if path.exists():
            return
        agent = partial(adapter_turn, adapter, model, max_tokens=MAX_TOKENS)
        session = evaluate(binary, task, guide, agent, BUDGET)
        record = dict(slot=index, protocol_sha256=digest(FREEZE), model=model, repeat=repeat, **session)
        with path.open("x") as handle:
            print(json.dumps(record, separators=(",", ":")), file=handle)
        print(index, model, task.task_id, repeat, session["status"], session["turns"], flush=True)

    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        list(pool.map(start, enumerate(schedule(), 1)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dana-bin", required=True, type=Path)
    parser.add_argument("--live-dir", required=True, type=Path)
    args = parser.parse_args()
    run(args.dana_bin.resolve(), args.live_dir.resolve())
