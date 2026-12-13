import argparse
from dataclasses import asdict, replace
from functools import partial
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil

from agent_checks import BUDGET, MAX_TOKENS, conditions
from agent_destinations import write_groups
from agent_heldout import digest
from agent_session import INSTRUCTIONS, adapter_turn, evaluate
from contract_tasks import CASES
from output_contract import author_request
from phase5_guide_eval import capture_guide, grade_source


ROOT = Path(__file__).resolve().parent
FREEZE = ROOT / "results/2026-12-13-contracts-protocol.json"
MODELS = ("nvidia/nemotron-3-ultra-550b-a55b:free", "meta/muse-ember-1.1:free")
WORKERS = 8


def blocks():
    for repeat in (1, 2):
        for index, (task, _) in enumerate(CASES):
            for m, model in enumerate(MODELS):
                yield model, task, repeat, conditions(m, index, repeat)


def fingerprint(task):
    data = dict(**author_request(task), task=task.task_id, lock=task.lock, policy=task.policy)
    return sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def protocol(binary, guide_hash):
    files = ("agent_contracts.py", "agent_checks.py", "agent_destinations.py", "agent_session.py",
             "output_contract.py", "contract_tasks.py", "heldout_tasks.py", "heldout_free.py",
             "phase5_task_model.py", "phase5_fixtures.py", "phase5_guide_eval.py", "phase5_outputs.py")
    return dict(protocol="agent-contracts-v1", models=list(MODELS), repeats=2, workers=WORKERS,
                prompt_sha256=sha256(INSTRUCTIONS.encode()).hexdigest(), guide_sha256=guide_hash,
                binary_sha256=digest(binary), budget=asdict(BUDGET), max_tokens=MAX_TOKENS,
                requests={t.task_id: [fingerprint(replace(t, structured=b)) for b in (False, True)]
                          for t, _ in CASES},
                files_sha256={f: digest(ROOT / f) for f in files})


def preflight(binary):
    for task, wrong in CASES:
        good = grade_source(binary, task, task.reference_solution)
        bad = grade_source(binary, task, wrong)
        if not good.passed or bad.note not in ("outputs: stdout mismatch", "outputs: report mismatch"):
            raise ValueError(f"Control failure on {task.task_id}: {good.note}, {bad.note}")


def run(binary, folder):
    guide, guide_hash = capture_guide(binary)
    config = protocol(binary, guide_hash)
    if config != json.loads(FREEZE.read_text()):
        raise ValueError("Unexpected contract trial settings")
    if not os.environ.get("DANA_EVAL_API_KEY"):
        raise ValueError("Missing DANA_EVAL_API_KEY")
    preflight(binary)
    folder.mkdir(mode=0o700, parents=True, exist_ok=False)
    adapter = folder / "heldout_free.py"
    shutil.copyfile(ROOT / adapter.name, adapter)

    def compare(block):
        model, task, repeat, order = block
        agent = partial(adapter_turn, adapter, model, max_tokens=MAX_TOKENS)
        sessions = []
        for enabled in order:
            variant = replace(task, structured=enabled)
            result = evaluate(binary, variant, guide, agent, BUDGET)
            sessions.append(dict(model=model, structured=enabled, repeat=repeat,
                                 request_sha256=fingerprint(variant), **result))
            print(model, task.task_id, repeat, enabled, result["status"], result["turns"], flush=True)
        return sessions

    write_groups(folder / "sessions.jsonl", dict(protocol_sha256=digest(FREEZE)), compare, blocks(), WORKERS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dana-bin", required=True, type=Path)
    parser.add_argument("--live-dir", required=True, type=Path)
    args = parser.parse_args()
    run(args.dana_bin.resolve(), args.live_dir.resolve())
