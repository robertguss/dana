import argparse
import json
import random
import secrets
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path
from pprint import pformat

from phase5_mutations import replace_once
from review_runner import CHOICES

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parent / "examples"


def example(name):
    program, _ = (EXAMPLES / f"{name}.dana").read_text().split('\ntest "', 1)
    return program.strip() + "\n"


def proposals():
    expenses = example("expenses")
    receipts = (
        "From expenses.csv accept valid receipts of at least {minimum}, including the "
        "boundary. Print category sums in ascending category order and print just the "
        "line, column and error kind for rejected records."
    )
    yield receipts.format(minimum="10.00"), replace_once(expenses, "0.00", "10.00"), (
        "matches", "The inclusive cutoff admits 10.00 and the totals use sum."
    )
    yield receipts.format(minimum="0.00"), replace_once(expenses, ">= 0.00", "> 0.00"), (
        "population", "Zero moves to rejects. A category with only zero receipts disappears."
    )

    enrollment = example("enrollment_report")
    programs = (
        "Join Seminary students and enrollments by student ID. For each program report "
        "unique student headcount and all enrolled credits. Apply Dana suppression with "
        "a minimum of {minimum} distinct students. Rank by descending credits, breaking "
        "display ties by program name. Write privately to reports/enrollment.parquet."
    )
    yield programs.format(minimum=6), replace_once(enrollment, "min: 5", "min: 6"), (
        "matches", "Distinct headcount, sum of credits and a six-person threshold."
    )
    yield programs.format(minimum=5), replace_once(enrollment, "count_distinct(.student_id)", "count()"), (
        "calculation", "Headcount counts joined rows. A student with two enrollments counts twice."
    )

    registrar = example("registrar_sync")
    intake = (
        "From staging/registrar_students.jsonl require an @ in email. Upsert only valid "
        "IDs absent from Seminary students, keyed by student ID. Trim email and program and "
        "lowercase only email. Write all rejected rows privately to reports/{team}.jsonl."
    )
    yield intake.format(team="rejected"), registrar, (
        "matches", "The anti-join excludes existing IDs and incoming.bad goes to reports/rejected.jsonl."
    )
    yield intake.format(team="registrar"), replace_once(registrar, "rejected.jsonl", "admissions.jsonl"), (
        "destination", "Rejected rows go to admissions.jsonl instead of registrar.jsonl."
    )


def excerpt(data):
    lines = []
    for s in data["sources"]:
        lines.append("  ".join([f"s{s['index']}", s["name"], *s["constraints"]]))
    for step in data["plan"]:
        lines.append(f"p{step['step']}  {step['op']}")
        if step["logic"]:
            lines.append("    " + step["logic"])
    for sink in data["sinks"]:
        dest = ".".join(sink[k] for k in ("database", "target") if k in sink)
        kind = ("private " if sink.get("private") else "") + sink["kind"]
        lines.append(f"p{sink['plan']} -> {kind} {dest}  export gate {sink['export_gate']}")
    return "\n".join(lines)


def prepare(directory, binary):
    session = secrets.token_hex(8)
    policy = (EXAMPLES / "dana.policy").read_text()
    for team in ("registrar", "admissions"):
        for action in ("write", "export"):
            policy += f'\nallow {action} file "reports/{team}.jsonl" [pii, ferpa]\n'
    jobs = list(proposals())
    random.SystemRandom().shuffle(jobs)
    cases, key = [], []
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "study.policy").write_text(policy)
        for request, source, (expected, reason) in jobs:
            (work / "job.dana").write_text(source)
            result = subprocess.run(
                [binary.resolve(), "explain", "--json", "job.dana", "--policy", "study.policy",
                 "--lock", EXAMPLES / "schema.lock"],
                cwd=work, env={}, check=True, stdout=subprocess.PIPE,
            )
            data = json.loads(result.stdout)
            identifier = secrets.token_hex(8)
            cases.append(dict(id=identifier, request=request, source=source, plan=excerpt(data)))
            key.append(dict(id=identifier, expected=expected, reason=reason, digest=data["digest"]))
    directory.mkdir(mode=0o700, parents=True)
    runner = (HERE / "review_runner.py").read_text()
    (directory / "review.py").write_text(runner + f"\n\nreview({session!r}, {pformat(cases)})\n")
    (directory / "key.json").write_text(json.dumps(dict(session=session, cases=key), indent=2))


def score(key, response):
    cases, answers = key["cases"], response["answers"]
    if response["session"] != key["session"] or len(answers) != len(cases):
        raise ValueError("Wrong session or incomplete response")
    results = []
    for case, answer in zip(cases, answers):
        decision, ms, note = answer["decision"], answer["ms"], answer["note"]
        if (case["id"] != answer["id"] or decision not in CHOICES
                or type(ms) is not int or not 0 <= ms <= 2**63 - 1
                or not isinstance(note, str) or not 1 <= len(note.strip()) <= 500
                or not note.isprintable()):
            raise ValueError("Invalid or out-of-order answer")
        expected = case["expected"]
        if decision == "unsure":
            outcome = "unsure"
        elif decision == expected:
            outcome = "correct"
        elif decision == "matches":
            outcome = "missed"
        elif expected == "matches":
            outcome = "false_alarm"
        else:
            outcome = "wrong_category"
        results.append(dict(**case, decision=decision, ms=ms, note=note, outcome=outcome))
    changes = [r for r in results if r["expected"] != "matches"]
    return dict(
        session=key["session"], cases=len(results), changes=len(changes),
        changes_identified=sum(r["outcome"] == "correct" for r in changes),
        controls=len(results) - len(changes),
        counts={name: sum(r["outcome"] == name for r in results)
                for name in ("correct", "missed", "false_alarm", "wrong_category", "unsure")},
        median_ms=statistics.median(r["ms"] for r in results), results=results,
    )


def self_test(binary):
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp) / "trial"
        prepare(directory, binary)
        key = json.loads((directory / "key.json").read_text())
        packet = directory / "review.py"
        script = packet.read_text()
        inputs = []
        for case in key["cases"]:
            assert case["reason"] not in script and case["digest"] not in script
            inputs.extend(["", "0", str(CHOICES.index(case["expected"]) + 1), "", "Synthetic"])
        assert 'test "' not in script and "fake_db(" not in script and "fake_file(" not in script
        packet_input = "\n".join(inputs) + "\n"
        command = [sys.executable, "-I", packet]
        output = subprocess.run(command, text=True, input=packet_input, check=True, stdout=subprocess.PIPE).stdout
        assert "headcount = count()" in output and "amount: (.amount > <Decimal>)" in output
        assert "private file reports/admissions.jsonl" in output
        path = directory / f"responses-{key['session']}.json"
        response = json.loads(path.read_text())
        assert subprocess.run(command, capture_output=True, input=b"").returncode != 0
        assert json.loads(path.read_text()) == response
        report = score(key, response)
        assert report["counts"]["correct"] == 6 and report["changes_identified"] == 3
        answers = response["answers"]
        for i, a in enumerate(answers):
            a["ms"] = 100 * i
            a["decision"] = dict(calculation="matches", population="destination",
                                 destination="unsure", matches="population")[a["decision"]]
        report = score(key, response)
        assert report["median_ms"] == 250 and report["changes_identified"] == 0
        assert report["counts"] == dict(correct=0, missed=1, false_alarm=3, wrong_category=1, unsure=1)
        broken = [dict(response, session="other"), dict(response, answers=answers[:-1])]
        for edit in (dict(id=answers[1]["id"]), dict(decision="other"), dict(note=" "),
                     dict(ms=-1), dict(ms=True), dict(ms=float("nan"))):
            broken.append(dict(response, answers=[dict(answers[0], **edit), *answers[1:]]))
        for invalid in broken:
            try:
                score(key, invalid)
            except ValueError:
                continue
            raise AssertionError("accepted malformed response")
    print("Synthetic review exercise passed. No human measurements collected.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dana-bin", type=Path, default=HERE.parent / "target/debug/dana")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare").add_argument("directory", type=Path)
    grading = commands.add_parser("score")
    grading.add_argument("key", type=Path)
    grading.add_argument("response", type=Path)
    commands.add_parser("self-test")
    args = parser.parse_args()
    try:
        if args.command == "prepare":
            prepare(args.directory, args.dana_bin)
            print(f"Give the reviewer only {args.directory / 'review.py'}. Keep key.json private.")
        elif args.command == "score":
            report = score(json.loads(args.key.read_text()), json.loads(args.response.read_text()))
            print(json.dumps(report, indent=2))
        else:
            self_test(args.dana_bin)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
