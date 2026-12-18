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

BADGE_SOURCE = """schema Badge {
  badge_code: Text
  score: Decimal
  dept: Text
}
source badges = file("staging/staff_badges.csv") as Badge
pipeline top_badges = badges.ok
  |> derive(
    valid_code: validate_pattern(.badge_code, "^[A-Z]{2}-[0-9]{4}$"),
    points: to_int(.score)
  )
  |> where(.points >= 80)
  |> select(.valid_code, .dept, .points)
  |> sort(desc(.points), asc(.valid_code))
  |> limit(10)
sink out = stdout from top_badges
"""

BADGE_LOCK = """
file "staging/staff_badges.csv" {
  row []
  order []
  badge_code: text []
  score: numeric []
  dept: text [trusted]
}
"""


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
        "matches",
        "The inclusive cutoff admits 10.00 and the totals use sum.",
    )
    yield receipts.format(minimum="0.00"), replace_once(expenses, ">= 0.00", "> 0.00"), (
        "population",
        "Zero moves to rejects. A category with only zero receipts disappears.",
    )

    enrollment = example("enrollment_report")
    programs = (
        "Join Seminary students and enrollments by student ID. For each program report "
        "unique student headcount and all enrolled credits. Apply Dana suppression with "
        "a minimum of {minimum} distinct students. Rank by descending credits, breaking "
        "display ties by program name. Write privately to reports/enrollment.parquet."
    )
    yield programs.format(minimum=6), replace_once(enrollment, "min: 5", "min: 6"), (
        "matches",
        "Distinct headcount, sum of credits and a six-person threshold.",
    )
    yield programs.format(minimum=5), replace_once(
        enrollment, "count_distinct(.student_id)", "count()"
    ), (
        "calculation",
        "Headcount counts joined rows. A student with two enrollments counts twice.",
    )

    registrar = example("registrar_sync")
    intake = (
        "From staging/registrar_students.jsonl require an @ in email. Upsert only valid "
        "IDs absent from Seminary students, keyed by student ID. Trim email and program and "
        "lowercase only email. Write all rejected rows privately to reports/{team}.jsonl."
    )
    yield intake.format(team="rejected"), registrar, (
        "matches",
        "The anti-join excludes existing IDs and incoming.bad goes to reports/rejected.jsonl.",
    )
    yield intake.format(team="registrar"), replace_once(
        registrar, "rejected.jsonl", "admissions.jsonl"
    ), (
        "destination",
        "Rejected rows go to admissions.jsonl instead of registrar.jsonl.",
    )

    badges = (
        "From staging/staff_badges.csv validate badge_code against pattern {pattern}, truncate "
        "score to whole integer points, keep rows with points at least 80, sort by descending "
        "points then ascending valid_code, and print the top 10 rows to stdout."
    )
    yield badges.format(pattern="^[A-Z]{2}-[0-9]{4}$"), BADGE_SOURCE, (
        "matches",
        "Pattern matches two letters and four digits, threshold is >= 80, and limit is 10.",
    )
    yield badges.format(pattern="^[A-Z]{2}-[0-9]{4}$"), replace_once(
        BADGE_SOURCE, "^[A-Z]{2}-[0-9]{4}$", "^[A-Z]{2}-[0-9]{3}$"
    ), (
        "population",
        "Pattern validates three digits instead of four, failing validation on valid four-digit codes and aborting execution.",
    )


def excerpt(data):
    lines = []
    for s in data["sources"]:
        target = s.get("target", "")
        adapter = f"{s['adapter']}({target})" if target else s["adapter"]
        lines.append("  ".join([f"s{s['index']}", s["name"], adapter, *s["constraints"]]))
    for step in data["plan"]:
        lines.append(f"p{step['step']}  {step['op']}")
        if step["logic"]:
            lines.append("    " + step["logic"])
    for rel in data.get("releases", []):
        sinks = ",".join(rel["sinks"])
        lines.append(f"release p{rel['step']}  {rel['kind']} ({rel['detail']}) -> [{sinks}]")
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
    policy += '\nallow read file "staging/staff_badges.csv" []\n'
    lock_text = (EXAMPLES / "schema.lock").read_text() + BADGE_LOCK
    jobs = list(proposals())
    random.SystemRandom().shuffle(jobs)
    cases, key = [], []
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "study.policy").write_text(policy)
        (work / "study.lock").write_text(lock_text)
        for request, source, (expected, reason) in jobs:
            (work / "job.dana").write_text(source)
            result = subprocess.run(
                [
                    binary.resolve(),
                    "explain",
                    "--json",
                    "--show-constants",
                    "job.dana",
                    "--policy",
                    "study.policy",
                    "--lock",
                    "study.lock",
                ],
                cwd=work,
                env={},
                check=True,
                stdout=subprocess.PIPE,
            )
            data = json.loads(result.stdout)
            if data.get("constants") != "concrete":
                raise ValueError("Expected concrete constants in human review explain output")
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
        viewed = answer.get("viewed_source")
        if (
            case["id"] != answer["id"]
            or decision not in CHOICES
            or type(ms) is not int
            or not 0 <= ms <= 2**63 - 1
            or type(viewed) is not bool
            or not isinstance(note, str)
            or not 1 <= len(note.strip()) <= 500
            or len(note) > 500
            or not note.isprintable()
        ):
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
        results.append(
            dict(**case, decision=decision, ms=ms, viewed_source=viewed, note=note, outcome=outcome)
        )
    changes = [r for r in results if r["expected"] != "matches"]
    viewed_count = sum(1 for r in results if r["viewed_source"])
    return dict(
        session=key["session"],
        cases=len(results),
        changes=len(changes),
        changes_identified=sum(r["outcome"] == "correct" for r in changes),
        controls=len(results) - len(changes),
        viewed_source_count=viewed_count,
        plan_only_count=len(results) - viewed_count,
        counts={
            name: sum(r["outcome"] == name for r in results)
            for name in ("correct", "missed", "false_alarm", "wrong_category", "unsure")
        },
        median_ms=statistics.median(r["ms"] for r in results),
        results=results,
    )


def summarize(key, responses):
    if not responses:
        raise ValueError("At least one response file is required")
    seen_ids = set()
    for resp in responses:
        sub_id = resp.get("submission_id")
        if not isinstance(sub_id, str) or not sub_id.strip():
            raise ValueError("Missing submission_id in response")
        if sub_id in seen_ids:
            raise ValueError(f"Duplicate response submission_id: {sub_id}")
        seen_ids.add(sub_id)
    reports = [score(key, resp) for resp in responses]
    all_rows = [row for rep in reports for row in rep["results"]]
    total_cases = len(all_rows)
    total_changes = sum(rep["changes"] for rep in reports)
    total_controls = sum(rep["controls"] for rep in reports)
    changes_identified = sum(rep["changes_identified"] for rep in reports)
    false_alarms = sum(rep["counts"]["false_alarm"] for rep in reports)
    correct = sum(rep["counts"]["correct"] for rep in reports)
    plan_only = sum(rep["plan_only_count"] for rep in reports)
    return dict(
        session=key["session"],
        reviewers=len(reports),
        total_cases=total_cases,
        total_changes=total_changes,
        changes_identified=changes_identified,
        defect_recall=changes_identified / total_changes if total_changes else 0.0,
        false_alarm_rate=false_alarms / total_controls if total_controls else 0.0,
        accuracy=correct / total_cases if total_cases else 0.0,
        plan_only_decisions=plan_only,
        plan_only_rate=plan_only / total_cases if total_cases else 0.0,
        median_ms=statistics.median(row["ms"] for row in all_rows),
        per_reviewer=[
            dict(
                correct=rep["counts"]["correct"],
                cases=rep["cases"],
                changes_identified=rep["changes_identified"],
                changes=rep["changes"],
                plan_only_count=rep["plan_only_count"],
                median_ms=rep["median_ms"],
            )
            for rep in reports
        ],
    )


def self_test(binary):
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp) / "trial"
        prepare(directory, binary)
        key = json.loads((directory / "key.json").read_text())
        assert len(key["cases"]) == 8
        packet = directory / "review.py"
        script = packet.read_text()
        inputs = []
        for idx, case in enumerate(key["cases"]):
            assert case["reason"] not in script and case["digest"] not in script
            if idx == 0:
                inputs.extend(["", "s", str(CHOICES.index(case["expected"]) + 1), "", "Synthetic"])
            else:
                inputs.extend(["", "0", str(CHOICES.index(case["expected"]) + 1), "", "Synthetic"])
        assert 'test "' not in script and "fake_db(" not in script and "fake_file(" not in script
        packet_input = "\n".join(inputs) + "\n"
        command = [sys.executable, "-I", packet]
        output = subprocess.run(
            command, text=True, input=packet_input, check=True, stdout=subprocess.PIPE
        ).stdout
        assert "headcount = count()" in output
        assert "amount: (.amount >= 10.0)" in output
        assert "amount: (.amount > 0.0)" in output
        assert 'validate_pattern(.badge_code, "^[A-Z]{2}-[0-9]{3}$")' in output
        assert "n=10)" in output
        assert "<Decimal>" not in output and "<Text>" not in output
        assert "private file reports/admissions.jsonl" in output
        path = directory / f"responses-{key['session']}.json"
        response = json.loads(path.read_text())
        assert subprocess.run(command, capture_output=True, input=b"").returncode != 0
        assert json.loads(path.read_text()) == response
        report = score(key, response)
        assert report["counts"]["correct"] == 8 and report["changes_identified"] == 4
        assert report["viewed_source_count"] == 1 and report["plan_only_count"] == 7

        second = dict(response, submission_id=secrets.token_hex(8))
        summary = summarize(key, [response, second])
        assert summary["reviewers"] == 2 and summary["accuracy"] == 1.0
        assert summary["defect_recall"] == 1.0 and summary["false_alarm_rate"] == 0.0
        assert summary["plan_only_decisions"] == 14
        try:
            summarize(key, [response, response])
            raise AssertionError("accepted duplicate submission_id")
        except ValueError:
            pass

        answers = response["answers"]
        for i, a in enumerate(answers):
            a["ms"] = 100 * i
            a["decision"] = dict(
                calculation="matches",
                population="destination",
                destination="unsure",
                matches="population",
            )[a["decision"]]
        report = score(key, response)
        assert report["median_ms"] == 350 and report["changes_identified"] == 0
        assert report["counts"] == dict(
            correct=0, missed=1, false_alarm=4, wrong_category=2, unsure=1
        )
        broken = [dict(response, session="other"), dict(response, answers=answers[:-1])]
        for edit in (
            dict(id=answers[1]["id"]),
            dict(decision="other"),
            dict(note=" "),
            dict(note=(" " * 500) + "ok"),
            dict(ms=-1),
            dict(ms=True),
            dict(ms=float("nan")),
            dict(viewed_source="yes"),
            dict(viewed_source=1),
        ):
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
    agg = commands.add_parser("summarize")
    agg.add_argument("key", type=Path)
    agg.add_argument("responses", type=Path, nargs="+")
    commands.add_parser("self-test")
    args = parser.parse_args()
    try:
        if args.command == "prepare":
            prepare(args.directory, args.dana_bin)
            print(f"Give the reviewer only {args.directory / 'review.py'}. Keep key.json private.")
        elif args.command == "score":
            report = score(json.loads(args.key.read_text()), json.loads(args.response.read_text()))
            print(json.dumps(report, indent=2))
        elif args.command == "summarize":
            key = json.loads(args.key.read_text())
            resps = [json.loads(p.read_text()) for p in args.responses]
            print(json.dumps(summarize(key, resps), indent=2))
        else:
            self_test(args.dana_bin)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
