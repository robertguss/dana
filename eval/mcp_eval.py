import argparse
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time

from phase4_tasks import PHASE4_TASKS, Phase4Task, verify_live_outputs

HERE = Path(__file__).resolve().parent
GRADE_TIMEOUT_S = 30
EXPECTED_MCP_TOOLS = {"check", "explain", "test", "lock_catalog", "column_lineage", "guide"}


@dataclass
class TrialGrade:
    task_id: str
    title: str
    check_ok: bool
    format_idempotent: bool
    test_ok: bool
    explain_ok: bool
    outputs_ok: bool
    passed: bool
    stage_failed: str
    note: str
    grader_stderr: str
    elapsed_s: float = 0.0
    runner_rc: int = 0
    mcp_tool_calls: int = 0


def param_flags(params: dict[str, str]) -> list[str]:
    out: list[str] = []
    for k, v in sorted(params.items()):
        out.extend(["--param", f"{k}={v}"])
    return out


def collect_dana_files(workspace_dir: Path) -> list[Path]:
    return sorted(
        p for p in workspace_dir.rglob("*.dana") if ".agents" not in p.parts and p.is_file()
    )


def grade_workspace(
    dana_bin: Path,
    task: Phase4Task,
    workspace_dir: Path,
    timeout_s: int = GRADE_TIMEOUT_S,
) -> TrialGrade:
    entry = workspace_dir / "job.dana"
    if not entry.is_file():
        return TrialGrade(
            task.task_id, task.title, False, False, False, False, False, False,
            "missing_entry", "workspace missing job.dana", "",
        )
    dana_files = collect_dana_files(workspace_dir)
    entry_text = entry.read_text(encoding="utf-8", errors="replace")
    if task.requires_import:
        if "import " not in entry_text or len(dana_files) < 2:
            return TrialGrade(
                task.task_id, task.title, False, False, False, False, False, False,
                "missing_import", "task requires top-level import with at least two .dana files", "",
            )

    with tempfile.TemporaryDirectory(prefix=f"dana_p4_grade_{task.task_id}_") as tmp:
        root = Path(tmp)
        host_dir = root / "host"
        host_dir.mkdir(mode=0o700)
        pol_p = host_dir / "dana.policy"
        lock_p = host_dir / "schema.lock"
        pol_p.write_text(task.policy, encoding="utf-8")
        lock_p.write_text(task.lock, encoding="utf-8")
        p_args = param_flags(task.params)

        def run_dana(args: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
            return subprocess.run(
                [str(dana_bin.resolve()), *args],
                cwd=workspace_dir,
                capture_output=True,
                timeout=timeout_s,
                env=env if env is not None else {},
            )

        chk = run_dana(["check", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
        if chk.returncode != 0:
            err = chk.stderr.decode("utf-8", errors="replace")
            return TrialGrade(
                task.task_id, task.title, False, False, False, False, False, False,
                "check", f"check failed: {err.strip()[:200]}", err,
            )

        fmt_ok = True
        for fpath in dana_files:
            f1 = run_dana(["format", str(fpath)])
            if f1.returncode != 0:
                err = f1.stderr.decode("utf-8", errors="replace")
                return TrialGrade(
                    task.task_id, task.title, True, False, False, False, False, False,
                    "format", f"format failed on {fpath.name}", err,
                )
            tmp_fmt = root / f"fmt_{fpath.name}"
            tmp_fmt.write_bytes(f1.stdout)
            f2 = run_dana(["format", str(tmp_fmt)])
            if f2.returncode != 0 or f1.stdout != f2.stdout:
                fmt_ok = False
                break
        if not fmt_ok:
            return TrialGrade(
                task.task_id, task.title, True, False, False, False, False, False,
                "format", "format not idempotent", "",
            )

        tst = run_dana(["test", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
        tst_out = tst.stdout.decode("utf-8", errors="replace")
        tst_err = tst.stderr.decode("utf-8", errors="replace")
        m_pass = re.search(r"ok \((\d+) passed\)", tst_out)
        if tst.returncode != 0 or not m_pass or int(m_pass.group(1)) < 1:
            return TrialGrade(
                task.task_id, task.title, True, True, False, False, False, False,
                "test", f"test failed: {(tst_err or tst_out).strip()[:200]}", tst_err,
            )

        exp = run_dana(["explain", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
        exp_out = exp.stdout.decode("utf-8", errors="replace")
        exp_err = exp.stderr.decode("utf-8", errors="replace")
        missing = [s for s in task.required_explain_substrings if s not in exp_out]
        if exp.returncode != 0 or missing:
            return TrialGrade(
                task.task_id, task.title, True, True, True, False, False, False,
                "explain", f"missing required IR markers: {missing}", exp_err,
            )

        data_root = root / "data"
        data_root.mkdir(mode=0o700)
        (data_root / "reports").mkdir(mode=0o700)
        for rel, content in task.live_inputs.items():
            dest = data_root / rel
            dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")
            dest.chmod(0o600)

        run_args = [
            "run", str(entry), "--policy", str(pol_p), "--lock", str(lock_p),
            "--root", str(data_root), *p_args,
        ]
        run_env: dict[str, str] = {}
        db_path: Path | None = None
        if task.sqlite_db_name:
            db_path = host_dir / f"{task.sqlite_db_name}.sqlite"
            conn = sqlite3.connect(str(db_path))
            try:
                conn.executescript(task.sqlite_setup)
                conn.commit()
            finally:
                conn.close()
            run_args.extend(["--db", f"{task.sqlite_db_name}={db_path}"])
        for sec_k, sec_v in sorted(task.secrets.items()):
            run_env[f"DANA_SECRET_{sec_k}"] = sec_v
        ledger_path: Path | None = None
        if task.needs_export:
            ledger_dir = host_dir / "ledger"
            ledger_dir.mkdir(mode=0o700)
            ledger_path = ledger_dir / "dana.ledger"
            run_args.extend(["--allow-export", "--ledger", str(ledger_path)])

        live = run_dana(run_args, env=run_env)
        live_err = live.stderr.decode("utf-8", errors="replace")
        if live.returncode != 0 or live.stderr:
            return TrialGrade(
                task.task_id, task.title, True, True, True, True, False, False,
                "run", f"live run failed (rc={live.returncode}): {live_err.strip()[:200]}", live_err,
            )

        mismatch = verify_live_outputs(task, dana_bin, live.stdout, data_root, db_path, ledger_path)
        if mismatch:
            return TrialGrade(
                task.task_id, task.title, True, True, True, True, False, False,
                "outputs", mismatch, live_err,
            )

        return TrialGrade(
            task.task_id, task.title, True, True, True, True, True, True,
            "", "ok", "",
        )


def build_agent_prompt(task: Phase4Task) -> str:
    params_note = ""
    if task.params:
        kv = ", ".join(f"{k}={v}" for k, v in sorted(task.params.items()))
        params_note = (
            f" When calling MCP tools check/test/explain, pass params {json.dumps(task.params)} "
            f"(override values: {kv})."
        )
    return (
        "You are authoring a Dana v2 ETL pipeline inside the current working directory. "
        "A `dana` MCP server is mounted for this workspace with tools: "
        "`lock_catalog`, `guide`, `check`, `test`, `explain`, and `column_lineage`. "
        "First call `lock_catalog` and `guide` on the `dana` MCP server to inspect authorized "
        "schemas, types, tags, keys, and exact Dana v2 syntax. Then write the required `.dana` "
        "file(s) in the current workspace and iterate using the `dana` MCP tools (`check`, `test`, "
        "`explain`) until all checks and offline tests pass with zero errors. "
        "Do NOT write code comments (Dana has no comments)."
        f"{params_note}\n\n"
        f"TASK ({task.task_id} — {task.title}):\n{task.prompt}\n\n"
        "When finished, reply briefly with the file(s) written and your final check/test status."
    )


def build_runner_invocation(
    runner: str,
    bin_path: str,
    model: str,
    dana_bin: Path,
    ws_dir: Path,
    host_dir: Path,
    prompt: str,
) -> tuple[list[str], dict[str, str], Path]:
    mcp_args = [
        "mcp",
        "--workspace",
        str(ws_dir.resolve()),
        "--policy",
        str((host_dir / "dana.policy").resolve()),
        "--lock",
        str((host_dir / "schema.lock").resolve()),
    ]
    env = dict(os.environ)
    for k in list(env):
        if k.startswith(("DANA_DB_", "DANA_SECRET_")) or k in (
            "DANA_ROOT", "DANA_POLICY", "DANA_LOCK", "DANA_LEDGER", "DANA_MAX_MEMORY_MB",
        ):
            env.pop(k, None)

    if runner == "codex":
        cmd = [
            bin_path,
            "exec",
            "--ignore-user-config",
            "--ephemeral",
            "--skip-git-repo-check",
            "--sandbox",
            "workspace-write",
            "-C",
            str(ws_dir.resolve()),
            "--json",
            "-c",
            'approval_policy="never"',
            "-c",
            f"mcp_servers.dana.command={json.dumps(str(dana_bin.resolve()))}",
            "-c",
            f"mcp_servers.dana.args=[{','.join(json.dumps(a) for a in mcp_args)}]",
        ]
        if model:
            cmd.extend(["-m", model])
        cmd.append(prompt)
        return cmd, env, ws_dir

    if runner == "agy":
        plugin_dir = ws_dir / ".agents" / "plugins" / "dana"
        plugin_dir.mkdir(parents=True, exist_ok=True)
        (plugin_dir / "plugin.json").write_text(
            json.dumps({"name": "dana", "description": "Dana v2 offline compiler MCP"}, indent=2),
            encoding="utf-8",
        )
        (plugin_dir / "mcp_config.json").write_text(
            json.dumps(
                {
                    "mcpServers": {
                        "dana": {
                            "command": str(dana_bin.resolve()),
                            "args": mcp_args,
                        }
                    }
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        cmd = [
            bin_path,
            "--output-format=stream-json",
            "--dangerously-skip-permissions",
            "--disable-slash-commands",
            f"--model={model}",
            f"-p={prompt}",
        ]
        return cmd, env, ws_dir

    if runner == "claude":
        cfg_path = host_dir / "claude_mcp.json"
        cfg_path.write_text(
            json.dumps(
                {
                    "mcpServers": {
                        "dana": {
                            "command": str(dana_bin.resolve()),
                            "args": mcp_args,
                        }
                    }
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        cmd = [
            bin_path,
            "--print",
            "--mcp-config",
            str(cfg_path),
            "--strict-mcp-config",
            "--output-format",
            "stream-json",
            "--verbose",
            "--dangerously-skip-permissions",
        ]
        if model:
            cmd.extend(["--model", model])
        cmd.append(prompt)
        return cmd, env, ws_dir

    raise ValueError(f"unsupported runner: {runner}")


def count_mcp_tool_calls(transcript: str) -> int:
    hits = 0
    for line in transcript.splitlines():
        if not line.strip().startswith("{"):
            continue
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(ev, dict):
            continue
        item = ev.get("item")
        if (
            isinstance(item, dict)
            and item.get("type") == "mcp_tool_call"
            and item.get("status") == "completed"
            and item.get("error") is None
            and item.get("server") == "dana"
            and item.get("tool") in EXPECTED_MCP_TOOLS
        ):
            hits += 1
            continue
        su = ev.get("step_update")
        if (
            isinstance(su, dict)
            and su.get("tool_name") == "call_mcp_tool"
            and su.get("state") == "DONE"
        ):
            params = su.get("tool_info", {}).get("parameters", {})
            if (
                params.get("ServerName") in ("dana", "dana_dana")
                and params.get("ToolName") in EXPECTED_MCP_TOOLS
            ):
                hits += 1
                continue
        if ev.get("type") == "assistant" and "mcp__dana__" in line:
            hits += 1
    return hits


def save_trial_artifacts(
    trial_dir: Path,
    ws_dir: Path,
    transcript: str,
    runner_stderr: str,
    grade: TrialGrade,
) -> None:
    trial_dir.mkdir(parents=True, exist_ok=True)
    ws_out = trial_dir / "workspace"
    ws_out.mkdir(exist_ok=True)
    for fpath in collect_dana_files(ws_dir):
        rel = fpath.relative_to(ws_dir)
        dest = ws_out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(fpath, dest)
    (trial_dir / "transcript.jsonl").write_text(transcript, encoding="utf-8")
    (trial_dir / "runner_stderr.txt").write_text(runner_stderr, encoding="utf-8")
    (trial_dir / "grader_stderr.txt").write_text(grade.grader_stderr, encoding="utf-8")
    (trial_dir / "grade.json").write_text(json.dumps(asdict(grade), indent=2) + "\n", encoding="utf-8")


def verify_mcp_stdio_roundtrip(dana_bin: Path) -> None:
    task = PHASE4_TASKS[0]
    with tempfile.TemporaryDirectory(prefix="dana_mcp_smoke_") as tmp:
        root = Path(tmp)
        host = root / "host"
        ws = root / "ws"
        host.mkdir(mode=0o700)
        ws.mkdir(mode=0o700)
        pol_p = host / "dana.policy"
        lock_p = host / "schema.lock"
        pol_p.write_text(task.policy, encoding="utf-8")
        lock_p.write_text(task.lock, encoding="utf-8")
        for rel, content in task.reference_files.items():
            dest = ws / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")

        requests = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
            {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "lock_catalog", "arguments": {}}},
            {"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "guide", "arguments": {}}},
            {"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "check", "arguments": {"file": "job.dana", "params": task.params}}},
            {"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": {"name": "test", "arguments": {"file": "job.dana", "params": task.params}}},
            {"jsonrpc": "2.0", "id": 7, "method": "tools/call", "params": {"name": "explain", "arguments": {"file": "job.dana", "params": task.params}}},
            {"jsonrpc": "2.0", "id": 8, "method": "tools/call", "params": {"name": "column_lineage", "arguments": {"file": "job.dana", "params": task.params}}},
            {"jsonrpc": "2.0", "id": 9, "method": "tools/call", "params": {"name": "check", "arguments": {"file": "../host/dana.policy"}}},
        ]
        payload = "\n".join(json.dumps(r) for r in requests) + "\n"
        proc = subprocess.run(
            [
                str(dana_bin.resolve()),
                "mcp",
                "--workspace",
                str(ws),
                "--policy",
                str(pol_p),
                "--lock",
                str(lock_p),
            ],
            input=payload,
            capture_output=True,
            text=True,
            timeout=30,
            env={},
        )
        if proc.returncode != 0:
            raise AssertionError(f"dana mcp smoke failed: {proc.stderr}")
        resps = {json.loads(line)["id"]: json.loads(line) for line in proc.stdout.splitlines() if line.strip()}
        tools = {t["name"] for t in resps[2]["result"]["tools"]}
        assert tools == EXPECTED_MCP_TOOLS, f"unexpected tools: {tools}"
        for rid in (3, 4, 5, 6, 7, 8):
            assert not resps[rid]["result"]["isError"], f"tool {rid} failed: {resps[rid]}"
        exp_txt = resps[7]["result"]["content"][0]["text"]
        assert '"constants":"masked"' in exp_txt
        assert "0.0" not in exp_txt
        assert resps[9]["result"]["isError"], "host policy traversal must fail closed"


def run_self_test(dana_bin: Path) -> int:
    verify_mcp_stdio_roundtrip(dana_bin)
    for task in PHASE4_TASKS:
        with tempfile.TemporaryDirectory(prefix=f"dana_p4_ref_{task.task_id}_") as tmp:
            ws = Path(tmp) / "ws"
            ws.mkdir(mode=0o700)
            for rel, content in task.reference_files.items():
                dest = ws / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(content, encoding="utf-8")
            grade = grade_workspace(dana_bin, task, ws)
            if not grade.passed:
                print(f"self-test FAILED on {task.task_id}: {grade.stage_failed} - {grade.note}\n{grade.grader_stderr}")
                return 1
            print(f"self-test {task.task_id}: PASS ({task.title})")

            target = ws / task.mutation_file
            orig = target.read_text(encoding="utf-8")
            assert orig.count(task.mutation_before) == 1, f"non-unique mutation in {task.task_id}"
            target.write_text(orig.replace(task.mutation_before, task.mutation_after, 1), encoding="utf-8")
            mut = grade_workspace(dana_bin, task, ws)
            if mut.passed or mut.stage_failed not in ("outputs", "test"):
                print(f"self-test mutation FAILED on {task.task_id}: passed={mut.passed} stage={mut.stage_failed} note={mut.note}")
                return 1

    with tempfile.TemporaryDirectory(prefix="dana_p4_runners_") as tmp:
        root = Path(tmp)
        host = root / "host"
        ws = root / "ws"
        host.mkdir(mode=0o700)
        ws.mkdir(mode=0o700)
        (host / "dana.policy").write_text(PHASE4_TASKS[0].policy, encoding="utf-8")
        (host / "schema.lock").write_text(PHASE4_TASKS[0].lock, encoding="utf-8")
        (ws / "job.dana").write_text("schema Broken { x: Nope }\n", encoding="utf-8")
        for runner, model in (("codex", "gpt-5"), ("agy", "gemini-4-neon-medium"), ("claude", "sonnet")):
            cmd, env, cwd = build_runner_invocation(
                runner, runner, model, dana_bin, ws, host, build_agent_prompt(PHASE4_TASKS[0])
            )
            assert cwd == ws and cmd[0] == runner
            assert "DANA_DB_Campus" not in env and "DANA_SECRET_intake_key" not in env
        assert (ws / ".agents" / "plugins" / "dana" / "mcp_config.json").is_file()
        assert (host / "claude_mcp.json").is_file()
        art_dir = root / "artifacts" / "P01"
        bad_grade = grade_workspace(dana_bin, PHASE4_TASKS[0], ws)
        assert not bad_grade.passed and bad_grade.grader_stderr
        save_trial_artifacts(art_dir, ws, '{"event":"test"}\n', "sample stderr\n", bad_grade)
        assert (art_dir / "workspace" / "job.dana").is_file()
        assert "sample stderr" in (art_dir / "runner_stderr.txt").read_text(encoding="utf-8")
        assert (art_dir / "grader_stderr.txt").read_text(encoding="utf-8").strip()
        rejected_codex = json.dumps(
            {
                "type": "item.completed",
                "item": {
                    "type": "mcp_tool_call",
                    "server": "dana",
                    "tool": "check",
                    "status": "failed",
                    "error": {"message": "requires approval"},
                },
            }
        )
        ok_codex = json.dumps(
            {
                "type": "item.completed",
                "item": {
                    "type": "mcp_tool_call",
                    "server": "dana",
                    "tool": "check",
                    "status": "completed",
                    "error": None,
                },
            }
        )
        assert count_mcp_tool_calls(rejected_codex + "\n") == 0
        assert count_mcp_tool_calls(rejected_codex + "\n" + ok_codex + "\n") == 1

    print(f"Phase 4 MCP eval self-test passed: {len(PHASE4_TASKS)}/{len(PHASE4_TASKS)} reference tasks, mutations, MCP stdio smoke, and runner unit checks")
    return 0


def run_live_suite(
    dana_bin: Path,
    runner: str,
    bin_path: str,
    model: str,
    timeout_s: int,
    out_dir: Path,
    task_ids: set[str] | None,
) -> int:
    selected = [t for t in PHASE4_TASKS if task_ids is None or t.task_id in task_ids]
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    run_label = f"{runner}_{re.sub(r'[^A-Za-z0-9._-]+', '_', model or 'default')}"
    suite_dir = out_dir / run_label
    suite_dir.mkdir(parents=True, exist_ok=True)
    print(f"timestamp_utc={ts} runner={runner} model={model or 'default'} tasks={len(selected)} out={suite_dir}")
    grades: list[TrialGrade] = []
    with tempfile.TemporaryDirectory(prefix="dana_bin_stage_") as bin_tmp:
        staged_bin = Path(bin_tmp) / "dana"
        shutil.copy2(dana_bin.resolve(), staged_bin)
        staged_bin.chmod(0o755)
        for task in selected:
            t0 = time.monotonic()
            with (
                tempfile.TemporaryDirectory(prefix=f"dana_host_{task.task_id}_") as host_tmp,
                tempfile.TemporaryDirectory(prefix=f"dana_ws_{task.task_id}_") as ws_tmp,
            ):
                host = Path(host_tmp)
                ws = Path(ws_tmp)
                host.chmod(0o700)
                ws.chmod(0o700)
                (host / "dana.policy").write_text(task.policy, encoding="utf-8")
                (host / "schema.lock").write_text(task.lock, encoding="utf-8")
                cmd, env, cwd = build_runner_invocation(
                    runner, bin_path, model, staged_bin, ws, host, build_agent_prompt(task)
                )
                try:
                    proc = subprocess.run(
                        cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout_s
                    )
                    transcript = proc.stdout
                    runner_stderr = proc.stderr
                    runner_rc = proc.returncode
                except subprocess.TimeoutExpired as exc:
                    transcript = (exc.stdout or "") if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", "replace")
                    runner_stderr = (exc.stderr or "") if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", "replace")
                    runner_stderr += f"\nTIMEOUT after {timeout_s}s\n"
                    runner_rc = 124
                elapsed = round(time.monotonic() - t0, 2)
                grade = grade_workspace(staged_bin, task, ws)
                grade.elapsed_s = elapsed
                grade.runner_rc = runner_rc
                grade.mcp_tool_calls = count_mcp_tool_calls(transcript)
                save_trial_artifacts(suite_dir / task.task_id, ws, transcript, runner_stderr, grade)
                grades.append(grade)
                status = "PASS" if grade.passed else f"FAIL({grade.stage_failed})"
                print(
                    f"{task.task_id}: {status} elapsed={elapsed}s rc={runner_rc} "
                    f"mcp_calls={grade.mcp_tool_calls} - {grade.note}"
                )
    passed = sum(1 for g in grades if g.passed)
    summary = {
        "protocol": "phase4-mcp-cli-v1",
        "timestamp_utc": ts,
        "runner": runner,
        "model": model or "default",
        "passed": passed,
        "total": len(grades),
        "results": [asdict(g) for g in grades],
    }
    (suite_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"FINAL SCORE ({run_label}): {passed} / {len(grades)}")
    return 0 if passed == len(grades) else 1


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dana-bin", type=Path, default=HERE.parent / "target/debug/dana")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--runner", choices=("codex", "agy", "claude"), default="codex")
    parser.add_argument("--runner-bin", default=None)
    parser.add_argument("--model", default="")
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--tasks", default="")
    args = parser.parse_args()

    if args.self_test:
        return run_self_test(args.dana_bin)
    if args.run_live:
        if args.out_dir is None:
            parser.error("--out-dir is required for --run-live (keep artifacts outside git)")
        bin_path = args.runner_bin or shutil.which(args.runner) or args.runner
        task_ids = {t.strip() for t in args.tasks.split(",") if t.strip()} or None
        return run_live_suite(
            args.dana_bin, args.runner, bin_path, args.model, args.timeout, args.out_dir, task_ids
        )
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
