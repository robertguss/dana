from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

from agent_eval import TASKS, capture_guide
from agent_limits import compare, new_report, summarize, verify_report
from agent_session import Budget, mcp, parser_error

BINARY = Path("target/debug/dana")
TASK = TASKS[1]
SOURCE = TASK.reference_solution
BAD = SOURCE.replace("derive(net:", "derive(net =")
CHECK = dict(name="check", arguments=dict(file="job.dana"))
TEST = dict(name="test", arguments=dict(file="job.dana"))


def response(**action):
    return dict(text=json.dumps(action), input_tokens=20, output_tokens=10, cost_microusd=3)


class LimitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.guide, cls.digest = capture_guide(BINARY)

    def test_first_parser_failure_preserves_context_and_isolates_repairs(self):
        for repeat, caps in ((1, [4096, 8192]), (2, [8192, 4096])):
            histories = []

            def agent(messages, timeout, *, max_tokens):
                ctx = json.loads(messages[-1]["content"])
                self.assertGreater(timeout, 0)
                if ctx["turn"] == 1:
                    self.assertEqual(max_tokens, 4096)
                    return response(source=BAD, tools=[CHECK, TEST])
                if ctx["turn"] == 2:
                    histories.append((max_tokens, deepcopy(messages)))
                    self.assertEqual(ctx["tools_left"], 38)
                    self.assertEqual(ctx["feedback"][0]["error"], "E0002")
                    if max_tokens == 4096:
                        return dict(text="", finish_reason="length", input_tokens=20,
                                    output_tokens=4096, cost_microusd=3)
                    return response(source=SOURCE, tools=[CHECK, TEST])
                self.assertEqual((max_tokens, ctx["turn"]), (8192, 3))
                return response(submit=True)

            start = compare(BINARY, TASK, self.guide, agent, repeat)
            self.assertEqual([x[0] for x in histories], caps)
            self.assertEqual(histories[0][1], histories[1][1])
            self.assertEqual(json.loads(histories[0][1][-2]["content"])["source"], BAD)
            self.assertNotIn("parser_error", json.dumps(histories))
            self.assertNotIn("net_pay", json.dumps(start))
            totals = summarize([start])
            self.assertEqual(totals["parser_errors"], [dict(expected="colon", found="assign", count=1)])
            self.assertEqual(totals["verified_pairs"], {"8192": 1})
            self.assertEqual(totals["responses"], 4)
            self.assertEqual(totals["output_tokens"], 4126)
            self.assertEqual(totals["cost_microusd"], 12)
            self.assertEqual(totals["limits"]["4096"]["terminal_statuses"], {"output_token_limit": 1})
            self.assertEqual(totals["limits"]["8192"]["verified_by_turn"]["3"], 1)
            self.assertEqual(totals["limits"]["8192"]["verified_with_both_checks"], 1)

    def test_parser_labels_do_not_copy_input_or_match_excerpts(self):
        header = "check: error[E0002]: T02.dana:1:1: "
        self.assertEqual(parser_error(header + "expected '|' | 1 | secret", "secret"),
                         dict(expected="bar", found="word"))
        self.assertEqual(parser_error(header + "secret | expected 'table'", "123"),
                         dict(expected="other", found="number"))
        self.assertEqual(parser_error("test: " + header + "expected 'table'", "sensitive"),
                         dict(expected="other", found="other"))
        self.assertEqual(parser_error(header + "expected expression", "é")["found"], "other")

    def test_payroll_feedback_marks_the_incomplete_row_without_archiving_values(self):
        bad = SOURCE.replace("100.004 | none |", "777.123 |", 1)
        line = next(i for i, s in enumerate(bad.splitlines(), 1) if "777.123" in s)

        def agent(messages, timeout, *, max_tokens):
            if len(messages) == 2:
                return response(source=bad, tools=[CHECK, TEST])
            for item in json.loads(messages[-1]["content"])["feedback"]:
                self.assertIn(f"job.dana:{line}:5:", item["text"])
                self.assertIn("In data row 1, expected 3 cells, found 2.", item["text"])
                self.assertIn("777.123", item["text"])
                self.assertNotIn("10.126", item["text"])
            return response(source=SOURCE, submit=True)

        start = compare(BINARY, TASK, self.guide, agent, 1)
        self.assertEqual(summarize([start])["parser_errors"], [dict(expected="row_width", found="bar", count=1)])
        self.assertNotIn("777.123", json.dumps(start))

    def test_embedded_offline_example_runs_with_synthetic_schema(self):
        example = self.guide.split("## Offline tests", 1)[1].split("```dana\n", 1)[1].split("```", 1)[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "workspace").mkdir()
            (root / "workspace/job.dana").write_text(example)
            (root / "dana.policy").write_text('allow read file "items.csv" []\n')
            (root / "schema.lock").write_text(
                'file "items.csv" {\n row []\n order []\n price: numeric []\n note: text? []\n}\n')
            result = mcp(BINARY.resolve(), root, time.monotonic() + 10, TEST)
            self.assertIsNone(result["error"], result["text"])

    def test_limits_do_not_reset_and_unmodified_submission_is_graded(self):
        def agent(messages, timeout, *, max_tokens):
            if len(messages) == 2:
                return response(source=BAD, tools=[TEST])
            return response(submit=True) if max_tokens == 4096 else response(source=SOURCE, tools=[CHECK])

        start = compare(BINARY, TASK, self.guide, agent, 1, Budget(turns=2, tools=1))
        self.assertEqual(start["tools_left"], 0)
        self.assertEqual([r["status"] for r in start["branches"]], ["check", "tool_limit"])
        self.assertEqual(summarize([start])["verified_pairs"], {"neither": 1})
        last = compare(BINARY, TASK, self.guide, agent, 1, Budget(turns=1))
        self.assertEqual(last["initial"]["status"], "turn_limit")
        self.assertNotIn("branches", last)

    def test_no_failure_and_adapter_outage_are_not_pairs(self):
        clean = compare(BINARY, TASK, self.guide, lambda *a, **k: response(source=SOURCE, submit=True), 1)
        self.assertEqual(clean["initial"]["status"], "verified")
        self.assertNotIn("branches", clean)

        def agent(messages, timeout, *, max_tokens):
            if len(messages) == 2:
                return response(source=BAD, tools=[CHECK])
            return {} if max_tokens == 8192 else response(source=SOURCE, submit=True)

        outage = compare(BINARY, TASK, self.guide, agent, 2)
        totals = summarize([clean, outage])
        self.assertEqual((totals["starts"], totals["unavailable"], totals["complete_pairs"]), (2, 1, 0))
        self.assertEqual(totals["limits"]["4096"]["sessions"], 0)
        report = new_report(BINARY, self.digest, "test", TASK, 2, simulated=True)
        with self.assertRaisesRegex(ValueError, "unavailable"):
            verify_report(dict(report, starts=[clean, outage], summary=totals))

    def test_rehearsal_and_archive_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "result.json"
            command = [sys.executable, "-B", "eval/agent_limits.py", "--simulate", "--out-json", path]
            subprocess.run(command, capture_output=True, check=True)
            report = json.loads(path.read_text())
            self.assertTrue(report["simulated"])
            verify_report(report)
            self.assertEqual(report["summary"]["verified_pairs"], {"both": 1})
            self.assertNotEqual(subprocess.run(command, capture_output=True).returncode, 0)
            self.assertEqual(json.loads(path.read_text()), report)
            start = report["starts"][0]
            start["branches"].reverse()
            with self.assertRaisesRegex(ValueError, "order"):
                verify_report(report)
            start["branches"].reverse()
            start["branches"][0]["trace"][0]["model_ms"] += 1
            with self.assertRaisesRegex(ValueError, "share"):
                verify_report(report)
            start["branches"][0]["trace"][0]["model_ms"] -= 1
            report["summary"]["responses"] += 1
            with self.assertRaisesRegex(ValueError, "Summary"):
                verify_report(report)


if __name__ == "__main__":
    unittest.main()
