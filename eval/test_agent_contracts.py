from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import contract_filter as probe
from agent_contracts import BUDGET, CASES, MODELS, blocks, fingerprint, preflight
from agent_eval import TASKS, capture_guide, simulate
from agent_session import evaluate
from contract_report import ARCHIVE, filter_report, load, report, validate
from output_contract import Output, author_request, plan_failure
from phase5_guide_eval import grade_source


BINARY = Path("target/debug/dana")


class ContractTests(unittest.TestCase):
    def test_references_and_semantic_controls(self):
        preflight(BINARY)

    def test_invalid_contract(self):
        for columns in ((), (("x", "Int?"), ("x", "Date")), (("x", "int"),),
                        (("bad name", "Int"),), (("x", "Int??"),)):
            with self.assertRaises(ValueError):
                Output("public", columns, "source order")
        with self.assertRaises(ValueError):
            Output("private", (("id", "Int"),), "source order", "../reports/out.jsonl")

    def test_public_requirements_only(self):
        task = CASES[0][0]
        self.assertEqual(author_request(TASKS[0]), dict(request=TASKS[0].prompt))
        for mode in (False, True):
            variant = replace(task, structured=mode)
            altered = replace(variant, reference_solution="hidden", required_explain_substrings=("hidden",))
            self.assertEqual(fingerprint(variant), fingerprint(altered))
            self.assertNotIn("hidden", json.dumps(author_request(altered)))
        self.assertNotEqual(fingerprint(task), fingerprint(replace(task, structured=False)))

    def test_author_receives_requirements_once(self):
        for structured in (True, False):
            task = replace(CASES[3][0], structured=structured)
            scripted = simulate(task)
            requests = []

            def author(messages, timeout):
                requests.append(json.loads(messages[-1]["content"]))
                return scripted(messages, timeout)

            run = evaluate(BINARY, task, capture_guide(BINARY)[0], author, BUDGET)
            self.assertEqual(run["status"], "verified")
            if structured:
                main, rejected = requests[0]["output_contract"]
                self.assertEqual(main["destination"], {"kind": "stdout"})
                self.assertEqual(main["columns"], [{"name": "code", "type": "Text"},
                                                   {"name": "net_grams", "type": "Int"}])
                self.assertEqual(rejected["row_order"], "source line ascending")
            else:
                self.assertNotIn("output_contract", requests[0])
                self.assertIn("code (Text), net_grams (Int)", requests[0]["request"])
                self.assertIn("source line ascending", requests[0]["request"])
            self.assertTrue(all("output_contract" not in message for message in requests[1:]))
            self.assertNotIn(task.reference_solution, requests[0]["request"])

    def test_typed_plan_checks_even_when_csv_would_match(self):
        task = CASES[0][0]
        output, = task.outputs
        columns = output.columns
        for changed, code in (
            (replace(output, private_file="reports/wrong.parquet"), "contract_destination"),
            (replace(output, columns=columns[::-1]), "contract_columns"),
            (replace(output, columns=columns[:-1] + (("next_visit", "Date"),)), "contract_types"),
            (replace(output, columns=columns[:-1] + (("next_visit", "Text?"),)), "contract_types"),
        ):
            grade = grade_source(BINARY, replace(task, outputs=(changed,)), task.reference_solution)
            self.assertTrue(grade.test_ok and grade.check_ok)
            self.assertEqual(grade.plan_failures, (code,))
            self.assertIsNone(grade.outputs_ok)
            self.assertFalse(grade.passed)

    def test_sinks_match_by_destination_and_fields(self):
        cols = (("item", "Text"),)
        public = Output("items", cols, "source order")
        private = Output("report", cols, "source order", "reports/items.jsonl")
        sinks = [dict(kind="file", private=True, target=private.private_file, plan=7),
                 dict(kind="stdout", plan=7)]
        plan = dict(plan=[dict(step=7, fields=[dict(name="item", type="Text")])], sinks=sinks)
        self.assertIsNone(plan_failure((public, private), plan))
        self.assertEqual(plan_failure((public, public), plan), "contract_destination")
        self.assertEqual(plan_failure((private,), plan), "contract_destination")
        sinks[0]["private"] = False
        self.assertEqual(plan_failure((public, private), plan), "contract_destination")
        sinks[0].update(private=True, target="reports/other.jsonl")
        self.assertEqual(plan_failure((public, private), plan), "contract_destination")

    def test_cli_suites_stay_separate(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "trial.json"
            args = [sys.executable, "-B", "eval/agent_eval.py", "--simulate",
                    "--task", "T25", "--out-json", str(output)]
            self.assertNotEqual(subprocess.run(args, capture_output=True).returncode, 0)
            subprocess.run(args + ["--contracts", "prose"], capture_output=True, check=True)
            data = json.loads(output.read_text())
            self.assertEqual(data["contracts"], "prose")
            self.assertEqual(data["models"]["scripted-repair"]["summary"]["verified"], 1)

    def test_schedule(self):
        first = {(m, task.task_id): order[0] for m, task, n, order in blocks() if n == 1}
        self.assertEqual(len(first), 16)
        for m, task, n, order in blocks():
            self.assertEqual(set(order), {False, True})
            self.assertEqual(first[m, task.task_id], order[n - 1])

    def test_secondary_grade_preserves_failed_submission(self):
        wrong = probe.TASK.reference_solution.replace(" |> where(.days_left >= 0)", "")
        wrong = wrong.replace("8|1|2|none", "8|1|1|none").replace("|4|5|", "|4|5|\n    |8|0|")

        def submit(messages, timeout):
            return dict(text=json.dumps(dict(source=wrong, submit=True)))

        run = probe.attempt(BINARY.resolve(), "", submit, probe.TASK, 1)
        self.assertEqual(run["status"], "plan")
        self.assertEqual(run["without_filter_requirement"], "output_mismatch")
        self.assertNotIn(wrong, json.dumps(run))

    def test_filter_archive(self):
        records = load(probe.ARCHIVE)
        self.assertEqual(filter_report(records)["explicit"]["sessions"], 4)
        with self.assertRaises(ValueError):
            filter_report(records[:-1])
        records[1]["without_filter_requirement"] = "unrecognized"
        with self.assertRaises(ValueError):
            filter_report(records)

    def test_archived_sessions(self):
        records = load(ARCHIVE)
        result = report(records)
        for model in MODELS:
            for mode in ("prose", "structured"):
                self.assertEqual(result["models"][model][mode]["sessions"], 16)
        with self.assertRaises(ValueError):
            validate(records[:-1])
        for change in (dict(request_sha256="other"), dict(structured=not records[1]["structured"]),
                       dict(model="other"), dict(repeat=2), dict(source="hidden")):
            modified = deepcopy(records)
            modified[1].update(change)
            with self.assertRaises(ValueError):
                validate(modified)


if __name__ == "__main__":
    unittest.main()
