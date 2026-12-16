import argparse
from dataclasses import replace
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))

from contract_tasks import CASES as CONTRACT_CASES
from heldout_tasks import CASES as HELDOUT_CASES
from output_contract import Output, plan_failure
from phase5_fixtures import FIXTURES
from phase5_mutations import replace_once, wrong_answers
from phase5_outputs import check_outputs, classify_execution_failure, stdout_difference
from phase5_task_model import EvalTask, GradeResult
from phase5_tasks_a import TASKS_A
from phase5_tasks_b import TASKS_B

TASKS: Tuple[EvalTask, ...] = TASKS_A + TASKS_B
EXTRA_CASES: Tuple[Tuple[EvalTask, str], ...] = HELDOUT_CASES + CONTRACT_CASES
PASS_THRESHOLD = 10
GRADE_TIMEOUT_S = 60


def extract_dana_source(raw: str) -> str:
    explicit = re.findall(r"```dana[ \t]*\r?\n(.*?)```", raw, flags=re.DOTALL | re.IGNORECASE)
    if explicit:
        return explicit[0].strip() + "\n"
    untagged = re.findall(r"```[ \t]*\r?\n(.*?)```", raw, flags=re.DOTALL)
    if untagged:
        return untagged[0].strip() + "\n"
    return raw.strip() + "\n"


def count_stdout_sinks(explain_out: str) -> int:
    in_sinks = False
    count = 0
    for line in explain_out.splitlines():
        if line == "sinks:":
            in_sinks = True
            continue
        if in_sinks:
            if line and not line.startswith("  "):
                break
            if re.match(r"^\s+k\d+\s+\S+:\s+stdout from p\d+\b", line):
                count += 1
    return count


def run_dana(args: List[str], cwd: Path, timeout_s: int) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        args,
        cwd=str(cwd),
        env={},
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )


def grade_source(
    dana_bin: Path,
    task: EvalTask,
    source: str,
    timeout_s: int = GRADE_TIMEOUT_S,
) -> GradeResult:
    resolved_bin = dana_bin.resolve()
    with tempfile.TemporaryDirectory(prefix=f"dana-grade-{task.task_id}-") as td:
        tmp = Path(td)
        src_path = tmp / f"{task.task_id}.dana"
        pol_path = tmp / "dana.policy"
        lock_path = tmp / "schema.lock"
        src_path.write_text(source, encoding="utf-8")
        pol_path.write_text(task.policy, encoding="utf-8")
        lock_path.write_text(task.lock, encoding="utf-8")

        try:
            chk = run_dana(
                [str(resolved_bin), "check", str(src_path), "--policy", str(pol_path), "--lock", str(lock_path)],
                tmp,
                timeout_s,
            )
        except subprocess.TimeoutExpired:
            return GradeResult(task.task_id, False, False, False, False, False, "check: timeout")
        if chk.returncode != 0:
            msg = (chk.stderr or chk.stdout).strip().splitlines()[:2]
            return GradeResult(task.task_id, False, False, False, False, False, "check: " + " | ".join(msg))

        fmt_ok = False
        fmt_note = "format failed"
        try:
            fmt1 = run_dana([str(resolved_bin), "format", str(src_path)], tmp, timeout_s)
            if fmt1.returncode == 0 and fmt1.stdout.strip():
                fmt1_path = tmp / "fmt1.dana"
                fmt1_path.write_text(fmt1.stdout, encoding="utf-8")
                fmt2 = run_dana([str(resolved_bin), "format", str(fmt1_path)], tmp, timeout_s)
                fmt_chk = run_dana(
                    [str(resolved_bin), "check", str(fmt1_path), "--policy", str(pol_path), "--lock", str(lock_path)],
                    tmp,
                    timeout_s,
                )
                if fmt2.returncode == 0 and fmt1.stdout == fmt2.stdout and fmt_chk.returncode == 0:
                    fmt_ok = True
                elif fmt2.returncode != 0 or fmt1.stdout != fmt2.stdout:
                    fmt_note = "format not idempotent"
                else:
                    fmt_note = "formatted output failed check"
        except subprocess.TimeoutExpired:
            fmt_note = "format timeout"

        test_ok = False
        test_note = ""
        try:
            tst = run_dana(
                [str(resolved_bin), "test", str(src_path), "--policy", str(pol_path), "--lock", str(lock_path)],
                tmp,
                timeout_s,
            )
            m_pass = re.fullmatch(r"ok \((\d+) passed\)", tst.stdout.strip())
            test_ok = tst.returncode == 0 and m_pass is not None and int(m_pass.group(1)) >= 1
            if not test_ok:
                detail = (tst.stderr or tst.stdout).strip().replace("\n", " ")[:140]
                test_note = "test: " + (detail if detail else f"exit={tst.returncode}")
        except subprocess.TimeoutExpired:
            test_note = "test: timeout"

        ir_ok = False
        ir_note = ""
        plan_failures = []
        try:
            exp = run_dana(
                [str(resolved_bin), "explain", str(src_path), "--policy", str(pol_path), "--lock", str(lock_path)],
                tmp,
                timeout_s,
            )
            if exp.returncode != 0:
                plan_failures.append("explain_failed")
                detail = (exp.stderr or exp.stdout).strip().replace("\n", " ")[:140]
                ir_note = "explain: " + (detail if detail else f"exit={exp.returncode}")
            else:
                missing = []
                for index, sub in enumerate(task.required_explain_substrings, 1):
                    if sub not in exp.stdout:
                        missing.append(sub)
                        plan_failures.append(f"requirement_{index}")
                stdout_count = count_stdout_sinks(exp.stdout)
                if stdout_count < task.min_stdout_sinks:
                    plan_failures.append("missing_stdout")
                    missing.append(f"stdout_sinks>={task.min_stdout_sinks} (got {stdout_count})")
                sinks = re.findall(r"^  k\d+ \w+: ", exp.stdout.partition("\nsinks:\n")[2], re.M)
                fixture = FIXTURES[task.task_id]
                expected = len(fixture.stdout) + bool(fixture.report) + (task.task_id == "T05")
                if len(sinks) != expected:
                    plan_failures.append("extra_sink" if len(sinks) > expected else "missing_sink")
                    missing.append(f"exactly {expected} sinks (got {len(sinks)})")
                if task.outputs:
                    plan = run_dana(
                        [str(resolved_bin), "explain", str(src_path), "--policy", str(pol_path),
                         "--lock", str(lock_path), "--json"], tmp, timeout_s,
                    )
                    try:
                        if plan.returncode:
                            raise ValueError
                        failure = plan_failure(task.outputs, json.loads(plan.stdout))
                    except (KeyError, TypeError, ValueError):
                        return GradeResult(task.task_id, True, fmt_ok, test_ok, False, False,
                                           "contract grader unavailable")
                    if failure:
                        plan_failures.append(failure)
                        missing.append(failure)
                ir_ok = len(missing) == 0
                if not ir_ok:
                    ir_note = "missing IR: " + ", ".join(missing)
        except subprocess.TimeoutExpired:
            ir_note = "explain: timeout"

        outputs_ok = None
        difference = None
        notes: List[str] = []
        if not fmt_ok:
            notes.append(fmt_note)
        if not test_ok:
            notes.append(test_note)
        if not ir_ok:
            notes.append(ir_note)
        if fmt_ok and test_ok and ir_ok:
            try:
                error, difference = check_outputs(
                    resolved_bin, task.task_id, tmp, src_path, pol_path, lock_path, timeout_s
                )
                outputs_ok = not error
                if error:
                    notes.append("outputs: " + error)
            except (OSError, ImportError, subprocess.SubprocessError, ValueError) as exc:
                notes.append(f"output grader unavailable: {type(exc).__name__}")
        return GradeResult(
            task_id=task.task_id,
            check_ok=True,
            format_idempotent=fmt_ok,
            test_ok=test_ok,
            ir_ok=ir_ok,
            outputs_ok=outputs_ok,
            stdout_difference=difference,
            plan_failures=tuple(plan_failures),
            passed=outputs_ok is True,
            note="; ".join(notes) if notes else "all gates passed",
        )


def capture_guide(dana_bin: Path) -> Tuple[str, str]:
    res = subprocess.run([str(dana_bin.resolve()), "guide"], capture_output=True, text=True, check=True)
    digest = hashlib.sha256(res.stdout.encode("utf-8")).hexdigest()
    return res.stdout, digest


def run_single_live_trial(
    agy_bin: str,
    model: str,
    guide_text: str,
    task: EvalTask,
    timeout_s: int,
) -> str:
    prompt = (
        "You are writing a Dana v2 program from scratch using ONLY the embedded Dana v2 guide below.\n"
        "Output ONLY a single ```dana code fence containing the complete, valid Dana v2 program.\n"
        "Do NOT include comments (Dana has no comments) and do NOT invoke any tools.\n\n"
        "=== DANA V2 EMBEDDED GUIDE ===\n"
        f"{guide_text}\n"
        "=== END GUIDE ===\n\n"
        f"=== TASK {task.task_id}: {task.title} ===\n"
        f"{task.prompt}\n\n"
        "Exact host dana.policy:\n"
        f"```text\n{task.policy}```\n\n"
        "Exact host schema.lock:\n"
        f"```text\n{task.lock}```\n"
    )
    with tempfile.TemporaryDirectory(prefix=f"dana-isolated-{task.task_id}-") as empty_dir:
        cmd = [
            agy_bin,
            "--model",
            model,
            "--disable-slash-commands",
            "--sandbox",
            f"-p={prompt}",
        ]
        proc = subprocess.run(
            cmd,
            cwd=empty_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env={
                "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
                "HOME": os.environ.get("HOME", ""),
            },
        )
        if proc.returncode != 0:
            raise RuntimeError(f"agy failed for {task.task_id}: {proc.stderr.strip()}")
        return extract_dana_source(proc.stdout)


def verify_extract_and_sink_helpers() -> None:
    sample = "```text\nignored\n```\n```\nalso ignored\n```\n```Dana\nschema A { x: Int }\n```\n"
    assert extract_dana_source(sample) == "schema A { x: Int }\n"
    assert extract_dana_source("```\nschema B { x: Int }\n```") == "schema B { x: Int }\n"
    assert extract_dana_source("schema C { x: Int }") == "schema C { x: Int }\n"
    spoof_explain = (
        "sources:\n"
        "  s0 stdout: file(\"a.csv\")\n"
        "plan:\n"
        "  p0: read(s0, Ok) | fields=[stdout:[]:trusted]\n"
        "sinks:\n"
        "  k0 stdout: file(\"out.csv\", private=false, sanitize_formulas=false) from p0\n"
    )
    assert count_stdout_sinks(spoof_explain) == 0
    real_explain = (
        "sinks:\n"
        "  k0 a: stdout from p1 allows=[]\n"
        "  k1 b: stdout from p2 allows=[]\n"
    )
    assert count_stdout_sinks(real_explain) == 2


def verify_grader_unit_tests(dana_bin: Path) -> Tuple[str, str]:
    verify_extract_and_sink_helpers()
    expected = b'code,qty\n"one,\ntwo",3\nA,4\nA,4\n'
    for label, candidate in (
        ("header", expected.replace(b"code", b"sku")),
        ("last_header_only", expected.replace(b"qty", b"count")),
        ("row_count", expected[:-4]),
        ("order", b'code,qty\nA,4\n"one,\ntwo",3\nA,4\n'),
        ("cells", expected.replace(b"A,4", b"B,4", 1)),
        ("serialization", expected.replace(b"A,4", b'"A",4')),
        ("malformed", b'code,qty\n"unfinished'),
        ("malformed", b"\xff"),
    ):
        assert stdout_difference([b"other", candidate], [expected, b"other"]) == label
    assert stdout_difference([], [expected]) == "sections"
    assert stdout_difference([b"x", b"x"], [expected, expected]) == "sections"

    for rc, err, prefix in (
        (0, b"warning: stray\n", "unexpected_stderr:"),
        (1, b"execution failed [stage=exec code=duplicate]: /tmp/secret/db\n", "duplicate_key:"),
        (1, b"execution error: decode failed on /home/user/data.csv\n", "decode_error:"),
        (1, b"execution error: constraint violation\n", "constraint_error:"),
        (1, b"execution failed [stage=exec code=arithmetic]\n", "arithmetic_error:"),
        (1, b"export denied: regulated job requires --allow-export\n", "export_denied:"),
        (1, b"unknown host failure\n", "runtime_error:"),
    ):
        classified = classify_execution_failure(rc, err)
        assert classified.startswith(prefix), classified
        assert "/tmp/secret" not in classified and "/home/user" not in classified, classified

    for bad_cols in ((), (("x", "Int?"), ("x", "Date")), (("x", "int"),), (("bad name", "Int"),), (("x", "Int??"),)):
        try:
            Output("public", bad_cols, "source order")
            raise AssertionError(f"expected ValueError for {bad_cols}")
        except ValueError:
            pass
    try:
        Output("private", (("id", "Int"),), "source order", "../reports/out.jsonl")
        raise AssertionError("expected ValueError for traversal private_file")
    except ValueError:
        pass

    cols = (("item", "Text"),)
    public = Output("items", cols, "source order")
    private = Output("report", cols, "source order", "reports/items.jsonl")
    sinks = [dict(kind="file", private=True, target=private.private_file, plan=7), dict(kind="stdout", plan=7)]
    plan = dict(plan=[dict(step=7, fields=[dict(name="item", type="Text")])], sinks=sinks)
    assert plan_failure((public, private), plan) is None
    assert plan_failure((public, public), plan) == "contract_destination"
    assert plan_failure((private,), plan) == "contract_destination"
    sinks[0]["private"] = False
    assert plan_failure((public, private), plan) == "contract_destination"
    sinks[0].update(private=True, target="reports/other.jsonl")
    assert plan_failure((public, private), plan) == "contract_destination"

    guide_text, digest = capture_guide(dana_bin)
    example = guide_text.split("## Offline tests", 1)[1].split("```dana\n", 1)[1].split("```", 1)[0]
    with tempfile.TemporaryDirectory(prefix="dana_guide_snippet_") as tmpdir:
        root = Path(tmpdir)
        job_p = root / "job.dana"
        pol_p = root / "dana.policy"
        lock_p = root / "schema.lock"
        job_p.write_text(example, encoding="utf-8")
        pol_p.write_text('allow read file "items.csv" []\n', encoding="utf-8")
        lock_p.write_text(
            'file "items.csv" {\n  row []\n  order []\n  price: numeric []\n  note: text? []\n}\n',
            encoding="utf-8",
        )
        res = subprocess.run(
            [str(dana_bin), "test", str(job_p), "--policy", str(pol_p), "--lock", str(lock_p)],
            capture_output=True,
            text=True,
            timeout=GRADE_TIMEOUT_S,
        )
        assert res.returncode == 0, f"guide offline example failed: {res.stderr}"

    contract_task = CONTRACT_CASES[0][0]
    output, = contract_task.outputs
    for changed, code in (
        (replace(output, private_file="reports/wrong.parquet"), "contract_destination"),
        (replace(output, columns=output.columns[::-1]), "contract_columns"),
        (replace(output, columns=output.columns[:-1] + (("next_visit", "Date"),)), "contract_types"),
        (replace(output, columns=output.columns[:-1] + (("next_visit", "Text?"),)), "contract_types"),
    ):
        grade = grade_source(dana_bin, replace(contract_task, outputs=(changed,)), contract_task.reference_solution)
        assert grade.check_ok and grade.test_ok and grade.plan_failures == (code,) and grade.outputs_ok is None

    for task, _ in HELDOUT_CASES:
        if task.min_stdout_sinks:
            stripped = task.reference_solution.replace("sink out = stdout from result\n", "")
            grade = grade_source(dana_bin, task, stripped)
            assert grade.check_ok and grade.test_ok and grade.format_idempotent and not grade.passed
            assert "missing_stdout" in grade.plan_failures and "missing_sink" in grade.plan_failures
            assert grade.outputs_ok is None

    return guide_text, digest


def run_self_test(dana_bin: Path) -> int:
    expected_ids = [f"T{i:02d}" for i in range(1, 13)]
    actual_ids = [t.task_id for t in TASKS]
    if actual_ids != expected_ids:
        print(f"self-test failed: task IDs {actual_ids} != {expected_ids}")
        return 1
    _, digest = verify_grader_unit_tests(dana_bin)
    print(f"guide_sha256={digest}")
    passed = 0
    for task in TASKS:
        res = grade_source(dana_bin, task, task.reference_solution)
        print(f"self-test {task.task_id}: passed={res.passed} ({res.note})")
        if not res.passed:
            return 1
        passed += 1

    broken = grade_source(dana_bin, TASKS[0], "schema Broken { x: UnknownType }\n")
    if broken.passed or broken.check_ok:
        print("self-test negative check failed: broken program passed")
        return 1

    no_tests = TASKS[0].reference_solution.split('test "', 1)[0]
    res_no_tests = grade_source(dana_bin, TASKS[0], no_tests)
    if res_no_tests.passed or not res_no_tests.check_ok or res_no_tests.test_ok:
        print("self-test negative check failed: program without tests passed")
        return 1

    failing_test = TASKS[0].reference_solution.replace('| "Travel" | 2.00 |', '| "Travel" | 9.99 |')
    res_fail_test = grade_source(dana_bin, TASKS[0], failing_test)
    if res_fail_test.passed or not res_fail_test.check_ok or res_fail_test.test_ok:
        print("self-test negative check failed: failing assertion passed")
        return 1

    missing_bad_sink = TASKS[0].reference_solution.replace(
        "sink out_bad = stdout from receipts.bad |> select(.line, .column, .error_kind)\n",
        "",
    )
    res_missing_ir = grade_source(dana_bin, TASKS[0], missing_bad_sink)
    if res_missing_ir.passed or not res_missing_ir.test_ok or res_missing_ir.ir_ok:
        print("self-test negative check failed: missing quarantine sink passed")
        return 1

    missing_sort = TASKS[2].reference_solution.replace(" |> sort(asc(.program))", "")
    res_missing_sort = grade_source(dana_bin, TASKS[2], missing_sort)
    if res_missing_sort.passed or not res_missing_sort.test_ok or res_missing_sort.ir_ok:
        print("self-test negative check failed: T03 missing sort passed")
        return 1

    rejected = 0
    for task, source in wrong_answers(TASKS):
        grade = grade_source(dana_bin, task, source)
        if (
            grade.passed or grade.outputs_ok is not False
            or not all((grade.check_ok, grade.format_idempotent, grade.test_ok, grade.ir_ok))
            or grade.note not in ("outputs: stdout mismatch", "outputs: report mismatch", "outputs: database mismatch")
        ):
            print(f"self-test failed: expected an output mismatch for {task.task_id} ({grade.note})")
            return 1
        rejected += 1
    if rejected != 14:
        print(f"self-test failed: expected 14 wrong answers, got {rejected}")
        return 1
    roster = TASKS[4]
    skipped_write = replace_once(roster.reference_solution, "from new_rows", "from new_rows |> where(.person_id != 5)")
    missed = grade_source(dana_bin, roster, skipped_write)
    if missed.passed or missed.note != "outputs: database mismatch":
        print(f"self-test failed: expected a missing roster insert ({missed.note})")
        return 1
    for task, wrong in EXTRA_CASES:
        good = grade_source(dana_bin, task, task.reference_solution)
        bad = grade_source(dana_bin, task, wrong)
        if not good.passed or bad.note not in ("outputs: stdout mismatch", "outputs: report mismatch"):
            print(f"self-test failed on {task.task_id}: good={good.note}, bad={bad.note}")
            return 1
    win_task = HELDOUT_CASES[4][0]
    for before, after in (("visits.ok", "visits.ok |> sort(asc(.day))"), ("asc(.day)", "asc(.day), asc(.score)")):
        win_bad = grade_source(dana_bin, win_task, win_task.reference_solution.replace(before, after))
        if win_bad.note != "outputs: stdout mismatch":
            print(f"self-test failed on T17 window control: {win_bad.note}")
            return 1
    print(
        f"self-test passed: {passed}/{len(TASKS)} core + {len(EXTRA_CASES)} heldout/contract tasks + "
        f"5 negative checks + {rejected}/14 wrong answers + missing insert + grader unit checks"
    )
    return 0


def run_live(
    dana_bin: Path,
    agy_bin: str,
    model: str,
    timeout_s: int,
    out_json: Optional[Path],
) -> int:
    guide_text, digest = capture_guide(dana_bin)
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    print(f"timestamp_utc={ts} model={model} guide_sha256={digest}")
    results: List[dict] = []
    passed = 0
    unavailable = 0
    for task in TASKS:
        try:
            gen_src = run_single_live_trial(agy_bin, model, guide_text, task, timeout_s)
            grade = grade_source(dana_bin, task, gen_src)
        except Exception as exc:
            gen_src = ""
            unavailable += 1
            grade = GradeResult(task.task_id, False, False, False, False, False, f"runner error: {type(exc).__name__}")
        if grade.passed:
            passed += 1
        if grade.ir_ok and grade.format_idempotent and grade.test_ok and grade.outputs_ok is None:
            unavailable += 1
        line_count = len(gen_src.splitlines())
        print(
            f"{task.task_id}: {'PASS' if grade.passed else 'FAIL'} "
            f"(lines={line_count} check={grade.check_ok} fmt={grade.format_idempotent} test={grade.test_ok} ir={grade.ir_ok} outputs={grade.outputs_ok}) "
            f"- {grade.note}"
        )
        results.append(
            {
                "task_id": task.task_id,
                "title": task.title,
                "lines": line_count,
                "check_ok": grade.check_ok,
                "format_idempotent": grade.format_idempotent,
                "test_ok": grade.test_ok,
                "ir_ok": grade.ir_ok,
                "outputs_ok": grade.outputs_ok,
                "passed": grade.passed,
                "note": grade.note,
                "generated_source": gen_src,
            }
        )
    summary = {
        "protocol": "synthetic-outputs-v1",
        "unavailable": unavailable,
        "timestamp_utc": ts,
        "model": model,
        "guide_sha256": digest,
        "passed": passed,
        "total": len(TASKS),
        "threshold": PASS_THRESHOLD,
        "results": results,
    }
    print(f"FINAL SCORE: {passed} / {len(TASKS)} ({100.0 * passed / len(TASKS):.1f}%)")
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0 if not unavailable and passed >= PASS_THRESHOLD else 1


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dana-bin", type=Path, default=Path("target/debug/dana"))
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--unit-test", action="store_true")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--agy-bin", default=shutil.which("agy") or "agy")
    parser.add_argument("--model", default="gemini-4-neon-high")
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--out-json", type=Path, default=None)
    args = parser.parse_args()

    if args.unit_test:
        _, digest = verify_grader_unit_tests(args.dana_bin)
        print(f"unit-test passed (guide_sha256={digest})")
        return 0
    if args.self_test:
        return run_self_test(args.dana_bin)
    if args.run_live:
        return run_live(args.dana_bin, args.agy_bin, args.model, args.timeout, args.out_json)
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
