import argparse
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import stat
import subprocess
import sys
import tempfile
import time

from phase4_tasks import PHASE4_TASKS, Phase4Task, verify_live_outputs, verify_p07_shared_rules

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


def read_confined_dana_files(workspace_dir: Path) -> dict[str, bytes]:
    out: dict[str, bytes] = {}
    try:
        root_fd = os.open(workspace_dir, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    except OSError:
        return out

    def walk(dir_fd: int, prefix: str) -> None:
        for name in sorted(os.listdir(dir_fd)):
            if name == ".agents":
                continue
            rel = f"{prefix}{name}"
            try:
                cfd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
            except OSError:
                continue
            try:
                st = os.fstat(cfd)
                if stat.S_ISDIR(st.st_mode):
                    walk(cfd, f"{rel}/")
                elif stat.S_ISREG(st.st_mode) and name.endswith(".dana"):
                    with os.fdopen(cfd, "rb", closefd=False) as fh:
                        out[rel] = fh.read()
            finally:
                os.close(cfd)

    try:
        walk(root_fd, "")
    finally:
        os.close(root_fd)
    return out


def grade_workspace(
    dana_bin: Path,
    task: Phase4Task,
    workspace_dir: Path,
    timeout_s: int = GRADE_TIMEOUT_S,
    skip_test: bool = False,
    preloaded_files: dict[str, bytes] | None = None,
) -> TrialGrade:
    def fail(stage: str, note: str, err: str = "", c: bool = False, f: bool = False, t: bool = False, e: bool = False) -> TrialGrade:
        return TrialGrade(task.task_id, task.title, c, f, t, e, False, False, stage, note, err)

    dana_files = preloaded_files if preloaded_files is not None else read_confined_dana_files(workspace_dir)
    if "job.dana" not in dana_files:
        return fail("missing_entry", "workspace missing confined non-symlink job.dana")
    if task.requires_import and "common/rules.dana" not in dana_files:
        return fail("missing_import", 'task requires confined common/rules.dana file')

    with tempfile.TemporaryDirectory(prefix=f"dana_p4_grade_{task.task_id}_") as tmp:
        root = Path(tmp)
        snap_ws = root / "ws"
        snap_ws.mkdir(mode=0o700)
        for rel, raw in dana_files.items():
            dst = snap_ws / rel
            dst.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            dst.write_bytes(raw)
        entry = snap_ws / "job.dana"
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
                cwd=snap_ws,
                capture_output=True,
                timeout=timeout_s,
                env=env if env is not None else {},
            )

        try:
            chk = run_dana(["check", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
        except subprocess.TimeoutExpired:
            return fail("check", "check timed out")
        if chk.returncode != 0:
            err = chk.stderr.decode("utf-8", errors="replace")
            return fail("check", f"check failed: {err.strip()[:200]}", err)

        fmt_ok = True
        formatted_map: dict[str, str] = {}
        for idx, rel in enumerate(sorted(dana_files)):
            fpath = snap_ws / rel
            try:
                f1 = run_dana(["format", str(fpath)])
            except subprocess.TimeoutExpired:
                return fail("format", "format timed out", c=True)
            if f1.returncode != 0:
                err = f1.stderr.decode("utf-8", errors="replace")
                return fail("format", f"format failed on {rel}", err, c=True)
            tmp_fmt = root / f"fmt_{idx}.dana"
            tmp_fmt.write_bytes(f1.stdout)
            try:
                f2 = run_dana(["format", str(tmp_fmt)])
            except subprocess.TimeoutExpired:
                return fail("format", "format check timed out", c=True)
            if f2.returncode != 0 or f1.stdout != f2.stdout:
                fmt_ok = False
                break
            formatted_map[rel] = f1.stdout.decode("utf-8", errors="replace")
        if not fmt_ok:
            return fail("format", "format not idempotent", c=True)

        if task.requires_import:
            job_fmt = formatted_map["job.dana"]
            rules_fmt = formatted_map["common/rules.dana"]
            req_decls = (
                r'(?m)^tag billing$',
                r'(?m)^schema Invoice \{',
                r'(?m)^fn net_amount\(',
                r'(?m)^pipeline normalized\(',
            )
            if not re.search(r'(?m)^import "common/rules\.dana"$', job_fmt):
                return fail("missing_import", 'job.dana missing import "common/rules.dana"', c=True, f=True)
            if any(not re.search(pat, rules_fmt) for pat in req_decls) or any(re.search(pat, job_fmt) for pat in req_decls):
                return fail("missing_import", "billing/Invoice/net_amount/normalized must be declared in common/rules.dana only", c=True, f=True)

        if not skip_test:
            try:
                tst = run_dana(["test", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
            except subprocess.TimeoutExpired:
                return fail("test", "test timed out", c=True, f=True)
            tst_out = tst.stdout.decode("utf-8", errors="replace")
            tst_err = tst.stderr.decode("utf-8", errors="replace")
            m_pass = re.search(r"ok \((\d+) passed\)", tst_out)
            if tst.returncode != 0 or not m_pass or int(m_pass.group(1)) < 1:
                return fail("test", f"test failed: {(tst_err or tst_out).strip()[:200]}", tst_err, c=True, f=True)

        try:
            exp = run_dana(["explain", "--show-constants", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), *p_args])
        except subprocess.TimeoutExpired:
            return fail("explain", "explain timed out", c=True, f=True, t=True)
        exp_out = exp.stdout.decode("utf-8", errors="replace")
        exp_err = exp.stderr.decode("utf-8", errors="replace")
        missing = [s for s in task.required_explain_substrings if s not in exp_out]
        if exp.returncode != 0 or missing:
            return fail("explain", f"missing required IR markers: {missing}", exp_err, c=True, f=True, t=True)
        if task.default_explain_substrings:
            try:
                d_exp = run_dana(["explain", "--show-constants", str(entry), "--policy", str(pol_p), "--lock", str(lock_p)])
            except subprocess.TimeoutExpired:
                return fail("explain", "default explain timed out", c=True, f=True, t=True)
            d_out = d_exp.stdout.decode("utf-8", errors="replace")
            d_err = d_exp.stderr.decode("utf-8", errors="replace")
            d_missing = [s for s in task.default_explain_substrings if s not in d_out]
            if d_exp.returncode != 0 or d_missing:
                return fail("explain", f"missing default-param IR markers: {d_missing}", d_err, c=True, f=True, t=True)

        data_root = root / "data"
        data_root.mkdir(mode=0o700)
        (data_root / "reports").mkdir(mode=0o700)
        for rel, content in task.live_inputs.items():
            dest = data_root / rel
            dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")
            dest.chmod(0o600)

        run_args = ["run", str(entry), "--policy", str(pol_p), "--lock", str(lock_p), "--root", str(data_root), *p_args]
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

        try:
            live = run_dana(run_args, env=run_env)
        except subprocess.TimeoutExpired:
            return fail("run", "live run timed out", c=True, f=True, t=True, e=True)
        live_err = live.stderr.decode("utf-8", errors="replace")
        if live.returncode != 0 or live.stderr:
            return fail("run", f"live run failed (rc={live.returncode}): {live_err.strip()[:200]}", live_err, c=True, f=True, t=True, e=True)

        mismatch = verify_live_outputs(task, dana_bin, live.stdout, data_root, db_path, ledger_path)
        if mismatch:
            return fail("outputs", mismatch, live_err, c=True, f=True, t=True, e=True)
        if task.requires_import:
            p07_err = verify_p07_shared_rules(dana_bin, task, snap_ws, pol_p, lock_p, formatted_map["common/rules.dana"], timeout_s)
            if p07_err:
                return fail("missing_import", p07_err, c=True, f=True, t=True, e=True)
        return TrialGrade(task.task_id, task.title, True, True, True, True, True, True, "", "ok", "")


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
            bin_path, "exec", "--ignore-user-config", "--ephemeral", "--skip-git-repo-check",
            "--sandbox", "workspace-write", "-C", str(ws_dir.resolve()), "--json",
            "-c", 'approval_policy="never"',
            "-c", f"mcp_servers.dana.command={json.dumps(str(dana_bin.resolve()))}",
            "-c", f"mcp_servers.dana.args=[{','.join(json.dumps(a) for a in mcp_args)}]",
        ]
        if model:
            cmd.extend(["-m", model])
        cmd.append(prompt)
        return cmd, env, ws_dir

    mcp_cfg = {"mcpServers": {"dana": {"command": str(dana_bin.resolve()), "args": mcp_args}}}
    if runner == "agy":
        plugin_dir = ws_dir / ".agents" / "plugins" / "dana"
        plugin_dir.mkdir(parents=True, exist_ok=True)
        (plugin_dir / "plugin.json").write_text(
            json.dumps({"name": "dana", "description": "Dana v2 offline compiler MCP"}, indent=2),
            encoding="utf-8",
        )
        (plugin_dir / "mcp_config.json").write_text(json.dumps(mcp_cfg, indent=2), encoding="utf-8")
        cmd = [bin_path, "--output-format=stream-json", "--dangerously-skip-permissions", "--disable-slash-commands"]
        if model:
            cmd.append(f"--model={model}")
        cmd.append(f"-p={prompt}")
        return cmd, env, ws_dir

    if runner == "claude":
        cfg_path = host_dir / "claude_mcp.json"
        cfg_path.write_text(json.dumps(mcp_cfg, indent=2), encoding="utf-8")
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


def _extract_result_text(val: object) -> str | None:
    if isinstance(val, str):
        return val
    if isinstance(val, dict):
        if val.get("isError") or val.get("error") is not None:
            return None
        items = val.get("content")
    elif isinstance(val, list):
        items = val
    else:
        return None
    if not isinstance(items, list) or not items:
        return None
    parts: list[str] = []
    for entry in items:
        if not isinstance(entry, dict) or entry.get("type") != "text" or not isinstance(entry.get("text"), str):
            return None
        parts.append(entry["text"])
    return "\n".join(parts)


def _is_valid_tool_output(tool: str, val: object) -> bool:
    txt = _extract_result_text(val)
    if txt is None:
        return False
    s = txt.strip()
    if tool == "check":
        return bool(re.fullmatch(r"ok \(digest: [0-9a-f]{64}\)", s))
    if tool == "test":
        return bool(re.fullmatch(r"ok \(\d+ passed\)", s))
    if tool == "guide":
        return s.startswith("# Dana v2 language reference") and "error[E" not in s and not re.search(r'"isError"\s*:\s*true', s)
    try:
        obj = json.loads(s)
    except json.JSONDecodeError:
        return False
    if not isinstance(obj, dict) or obj.get("isError") or obj.get("error") is not None:
        return False
    if tool == "explain":
        return isinstance(obj.get("digest"), str) and obj.get("constants") == "masked" and isinstance(obj.get("plan"), list) and isinstance(obj.get("sinks"), list)
    if tool == "lock_catalog":
        return isinstance(obj.get("lock_loaded"), bool) and isinstance(obj.get("policy"), dict) and isinstance(obj.get("entries"), list)
    if tool == "column_lineage":
        return isinstance(obj.get("digest"), str) and isinstance(obj.get("targets"), list)
    return False


def count_mcp_tool_calls(transcript: str) -> int:
    hits = 0
    claude_pending: dict[str, str] = {}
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
        if isinstance(item, dict) and item.get("type") == "mcp_tool_call":
            tool = item.get("tool")
            if (
                item.get("status") == "completed"
                and item.get("error") is None
                and item.get("server") == "dana"
                and isinstance(tool, str)
                and tool in EXPECTED_MCP_TOOLS
                and _is_valid_tool_output(tool, item.get("result"))
            ):
                hits += 1
            continue
        su = ev.get("step_update")
        if (
            isinstance(su, dict)
            and su.get("tool_name") == "call_mcp_tool"
            and su.get("state") == "DONE"
        ):
            ti = su.get("tool_info")
            if isinstance(ti, dict) and not ti.get("error"):
                params = ti.get("parameters")
                tname = params.get("ToolName") if isinstance(params, dict) else None
                if (
                    isinstance(params, dict)
                    and params.get("ServerName") in ("dana", "dana_dana")
                    and isinstance(tname, str)
                    and tname in EXPECTED_MCP_TOOLS
                    and _is_valid_tool_output(tname, ti.get("output"))
                ):
                    hits += 1
            continue
        msg = ev.get("message")
        if isinstance(msg, dict) and isinstance(msg.get("content"), list):
            for block in msg["content"]:
                if not isinstance(block, dict):
                    continue
                if block.get("type") == "tool_use":
                    name = block.get("name")
                    tid = block.get("id")
                    if (
                        isinstance(name, str)
                        and name.startswith("mcp__dana__")
                        and name.removeprefix("mcp__dana__") in EXPECTED_MCP_TOOLS
                        and isinstance(tid, str)
                    ):
                        claude_pending[tid] = name.removeprefix("mcp__dana__")
                elif block.get("type") == "tool_result":
                    tuid = block.get("tool_use_id")
                    if isinstance(tuid, str) and tuid in claude_pending:
                        tname = claude_pending.pop(tuid)
                        if not block.get("is_error") and _is_valid_tool_output(tname, block.get("content")):
                            hits += 1
    return hits


def save_trial_artifacts(
    trial_dir: Path,
    ws_dir: Path,
    transcript: str,
    runner_stderr: str,
    grade: TrialGrade,
    workspace_files: dict[str, bytes] | None = None,
) -> None:
    trial_dir.mkdir(parents=True, exist_ok=True)
    ws_out = trial_dir / "workspace"
    ws_out.mkdir(exist_ok=True)
    files = workspace_files if workspace_files is not None else read_confined_dana_files(ws_dir)
    for rel, raw in files.items():
        dest = ws_out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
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
            [str(dana_bin.resolve()), "mcp", "--workspace", str(ws), "--policy", str(pol_p), "--lock", str(lock_p)],
            input=payload, capture_output=True, text=True, timeout=30, env={},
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
            mut = grade_workspace(dana_bin, task, ws, skip_test=True)
            if mut.passed or mut.stage_failed != "outputs":
                print(f"self-test mutation FAILED on {task.task_id}: passed={mut.passed} stage={mut.stage_failed} note={mut.note}")
                return 1

    p05_task = next(t for t in PHASE4_TASKS if t.task_id == "P05")
    with tempfile.TemporaryDirectory(prefix="dana_p4_bad_pq_") as tmp:
        ws = Path(tmp) / "ws"
        ws.mkdir(mode=0o700)
        ws_ok = Path(tmp) / "ws_ok"
        ws_ok.mkdir(mode=0o700)
        bad_p05 = p05_task.reference_files["job.dana"].replace("headcount", "student_cnt")
        (ws / "job.dana").write_text(bad_p05, encoding="utf-8")
        (ws_ok / "job.dana").write_text(p05_task.reference_files["job.dana"], encoding="utf-8")
        old_root = os.environ.get("DANA_ROOT")
        old_lock = os.environ.get("DANA_LOCK")
        os.environ["DANA_ROOT"] = "/tmp"
        os.environ["DANA_LOCK"] = "/nonexistent/dana.lock"
        try:
            ok_pq_grade = grade_workspace(dana_bin, p05_task, ws_ok, skip_test=True)
            bad_pq_grade = grade_workspace(dana_bin, p05_task, ws, skip_test=True)
        finally:
            if old_root is None:
                os.environ.pop("DANA_ROOT", None)
            else:
                os.environ["DANA_ROOT"] = old_root
            if old_lock is None:
                os.environ.pop("DANA_LOCK", None)
            else:
                os.environ["DANA_LOCK"] = old_lock
        assert ok_pq_grade.passed, ok_pq_grade
        assert not bad_pq_grade.passed and bad_pq_grade.stage_failed == "outputs", bad_pq_grade

    with tempfile.TemporaryDirectory(prefix="dana_p4_runners_") as tmp:
        root = Path(tmp)
        host = root / "host"
        ws = root / "ws"
        host.mkdir(mode=0o700)
        ws.mkdir(mode=0o700)
        (host / "dana.policy").write_text(PHASE4_TASKS[0].policy, encoding="utf-8")
        (host / "schema.lock").write_text(PHASE4_TASKS[0].lock, encoding="utf-8")
        (ws / "job.dana").write_text("schema Broken { x: Nope }\n", encoding="utf-8")
        (ws / "link.dana").symlink_to(host / "dana.policy")
        for runner, model in (("codex", "gpt-5"), ("agy", ""), ("agy", "gemini-4-neon-medium"), ("claude", "sonnet")):
            cmd, env, cwd = build_runner_invocation(
                runner, runner, model, dana_bin, ws, host, build_agent_prompt(PHASE4_TASKS[0])
            )
            assert cwd == ws and cmd[0] == runner
            assert "--model=" not in cmd
            assert "DANA_DB_Campus" not in env and "DANA_SECRET_intake_key" not in env
        assert (ws / ".agents" / "plugins" / "dana" / "mcp_config.json").is_file()
        assert (host / "claude_mcp.json").is_file()
        art_dir = root / "artifacts" / "P01"
        bad_grade = grade_workspace(dana_bin, PHASE4_TASKS[0], ws)
        assert not bad_grade.passed and bad_grade.grader_stderr
        save_trial_artifacts(art_dir, ws, '{"event":"test"}\n', "sample stderr\n", bad_grade)
        assert (art_dir / "workspace" / "job.dana").is_file()
        assert not (art_dir / "workspace" / "link.dana").exists()
        assert "sample stderr" in (art_dir / "runner_stderr.txt").read_text(encoding="utf-8")
        assert (art_dir / "grader_stderr.txt").read_text(encoding="utf-8").strip()
        ok_dig = "ok (digest: " + "a" * 64 + ")"
        def c_ev(tool: object, res: object, status: str = "completed", err: object = None) -> str:
            return json.dumps({"type": "item.completed", "item": {"type": "mcp_tool_call", "server": "dana", "tool": tool, "status": status, "error": err, "result": res}})
        def a_ev(tool: object, out: object, err: object = None) -> str:
            ti = None if tool is None else {"parameters": {"ServerName": "dana", "ToolName": tool}, "output": out, "error": err}
            return json.dumps({"step_update": {"tool_name": "call_mcp_tool", "state": "DONE", "tool_info": ti}})
        bad_events = [
            c_ev("check", None, "failed", {"message": "denied"}),
            c_ev("check", {"isError": True, "content": [{"type": "text", "text": ok_dig}]}),
            c_ev("check", None), c_ev("check", {}), c_ev("check", {"content": []}),
            c_ev(["check"], {"content": [{"type": "text", "text": ok_dig}]}),
            a_ev(None, None), a_ev("check", ok_dig, {"message": "fail"}), a_ev("check", None),
            a_ev("check", "null"), a_ev("check", "workspace file missing, outside workspace, or forbidden symlink"),
            a_ev("check", {"isError": True}), a_ev("check", '{"isError" : true}'), a_ev(["check"], ok_dig),
            a_ev("guide", '{"isError":true,"text":"# Dana v2 language reference"}'),
            a_ev("guide", "error[E0001]: # Dana v2 language reference"),
            a_ev("column_lineage", json.dumps({"digest": "a" * 64, "targets": [], "error": "permission denied"})),
            a_ev("explain", json.dumps({"digest": "a" * 64, "constants": "masked", "plan": [], "sinks": [], "isError": True})),
            a_ev("lock_catalog", json.dumps({"lock_loaded": True, "policy": {}, "entries": [], "error": "failure"})),
            json.dumps({"type": "assistant", "message": {"content": [{"type": "text", "text": "call mcp__dana__check"}]}}),
            json.dumps({"type": "assistant", "message": {"content": [{"type": "tool_use", "id": "tu_bad", "name": "mcp__dana__check", "input": {}}]}}),
            json.dumps({"type": "user", "message": {"content": [{"type": "tool_result", "tool_use_id": "tu_bad", "is_error": False, "content": [{"type": "text", "text": "permission denied"}]}]}}),
        ]
        assert count_mcp_tool_calls("\n".join(bad_events) + "\n") == 0
        ok_events = [
            c_ev("check", {"isError": False, "content": [{"type": "text", "text": ok_dig}]}),
            a_ev("check", ok_dig),
            json.dumps({"type": "assistant", "message": {"content": [{"type": "tool_use", "id": "tu_1", "name": "mcp__dana__test", "input": {}}]}}),
            json.dumps({"type": "user", "message": {"content": [{"type": "tool_result", "tool_use_id": "tu_1", "is_error": False, "content": [{"type": "text", "text": "ok (2 passed)"}]}]}}),
        ]
        assert count_mcp_tool_calls("\n".join(ok_events) + "\n") == 3
        os.mkfifo(ws / "stall.fifo")
        os.mkfifo(ws / "stall.dana")
        assert list(read_confined_dana_files(ws).keys()) == ["job.dana"]
        sym_ws = root / "sym_ws"
        sym_ws.symlink_to(ws)
        assert read_confined_dana_files(sym_ws) == {} and grade_workspace(dana_bin, PHASE4_TASKS[0], sym_ws).stage_failed == "missing_entry"
        p07_task = next(t for t in PHASE4_TASKS if t.task_id == "P07")
        p07_ref_r, p07_ref_j = p07_task.reference_files["common/rules.dana"], p07_task.reference_files["job.dana"]
        p07_cases = [
            ("bypass", "schema InvoiceStub { x: Int }\nfn net_amount_stub(a: Int) -> Int { a }\npipeline normalized_stub(t: Table(InvoiceStub)) = t\n",
             'import "common/rules.dana"\n' + p07_ref_r.replace("schema Invoice", "schema  Invoice").replace("fn net_amount", "fn  net_amount").replace("pipeline normalized", "pipeline  normalized") + "\n" + p07_ref_j.replace('import "common/rules.dana"\n', "")),
            ("bad_fn", p07_ref_r.replace("gross - (discount ?? 0.00)", "gross + (discount ?? 0.00)").replace("net_amount(.gross, .discount)", ".gross - (.discount ?? 0.00)"), p07_ref_j),
            ("unused_fn", p07_ref_r.replace("net_amount(.gross, .discount)", ".gross - (.discount ?? 0.00)"), p07_ref_j),
            ("id_norm", p07_ref_r.replace("t |> derive(net: net_amount(.gross, .discount)) |> where(.net >= 0.00)", "t"), p07_ref_j.replace("normalized(invoices.ok)", "invoices.ok |> derive(net: .gross - (.discount ?? 0.00)) |> where(.net >= 0.00)")),
            ("bypass_counts", p07_ref_r, p07_ref_j.replace("pipeline dept_counts = clean", "pipeline dept_counts = invoices.ok |> derive(net: .gross - (.discount ?? 0.00)) |> where(.net >= 0.00)")),
            ("bypass_details", p07_ref_r, p07_ref_j.replace("pipeline details = clean", "pipeline details = invoices.ok |> derive(net: .gross - (.discount ?? 0.00)) |> where(.net >= 0.00)")),
        ]
        for label, r_src, j_src in p07_cases:
            cdir = root / f"p07_{label}"
            (cdir / "common").mkdir(parents=True)
            (cdir / "common" / "rules.dana").write_text(r_src, encoding="utf-8")
            (cdir / "job.dana").write_text(j_src, encoding="utf-8")
            cg = grade_workspace(dana_bin, p07_task, cdir)
            assert not cg.passed and cg.stage_failed == "missing_import", (label, cg)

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
                ws_files: dict[str, bytes] = {}
                try:
                    ws_files = read_confined_dana_files(ws)
                    grade = grade_workspace(staged_bin, task, ws, preloaded_files=ws_files)
                    mcp_calls = count_mcp_tool_calls(transcript)
                except Exception as exc:
                    grade = TrialGrade(
                        task.task_id, task.title, False, False, False, False, False, False,
                        "grader_error", f"grader exception: {exc}", str(exc),
                    )
                    mcp_calls = 0
                grade.elapsed_s = elapsed
                grade.runner_rc = runner_rc
                grade.mcp_tool_calls = mcp_calls
                if grade.passed and runner_rc != 0:
                    grade.passed = False
                    grade.stage_failed = "runner"
                    grade.note = f"runner exited nonzero (rc={runner_rc})"
                elif grade.passed and grade.mcp_tool_calls < 1:
                    grade.passed = False
                    grade.stage_failed = "mcp_unused"
                    grade.note = "no successful dana MCP tool call observed"
                save_trial_artifacts(suite_dir / task.task_id, ws, transcript, runner_stderr, grade, workspace_files=ws_files)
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
        known_ids = {t.task_id for t in PHASE4_TASKS}
        task_ids = {t.strip() for t in args.tasks.split(",") if t.strip()} or None
        if task_ids is not None:
            unknown = sorted(task_ids - known_ids)
            if unknown:
                parser.error(f"unknown --tasks IDs: {', '.join(unknown)}")
        return run_live_suite(
            args.dana_bin, args.runner, bin_path, args.model, args.timeout, args.out_dir, task_ids
        )
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
