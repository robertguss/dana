from copy import deepcopy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from agent_calibration import TASK, calibrate, shape
from agent_destinations import BUDGET, EXAMPLE, JOBS, settings
from agent_eval import TASKS, summary
from agent_session import Budget, Stop, evaluate, stdout_check
from destination_report import COLUMNS, PROBE, REMINDERS, TRIAL, inspect_calibration, inspect_columns
from destination_report import inspect_destinations
from heldout_report import load, validate_draft
from phase5_outputs import stdout_difference


BINARY = Path("target/debug/dana")
CHECK = dict(name="check", arguments=dict(file="job.dana"))
TEST = dict(name="test", arguments=dict(file="job.dana"))


def reply(**action):
    return dict(text=json.dumps(action), input_tokens=4, output_tokens=5, cost_microusd=0)


class Destinations(unittest.TestCase):
    def test_guide_only_comparison(self):
        original = "Every sink consumes a flow."
        settings(original, EXAMPLE + original)
        for updated in (original, EXAMPLE * 2 + original, EXAMPLE + "different"):
            with self.assertRaises(ValueError):
                settings(original, updated)

    def test_inspect_once_per_changed_checked_revision(self):
        task = next(t for t in JOBS if t.task_id == "T21")
        missing = task.reference_solution.replace("sink out = stdout from result\n", "")
        contexts = []

        def author(messages, timeout):
            contexts.append(json.loads(messages[-1]["content"]))
            return [
                reply(source=missing, tools=[CHECK, TEST]),
                reply(tools=[TEST]),
                reply(source=task.reference_solution, tools=[CHECK, TEST]),
                reply(submit=True),
            ][len(contexts) - 1]

        run = evaluate(BINARY, task, "", author, BUDGET, stdout_feedback=True)
        self.assertEqual(run["status"], "verified")
        self.assertEqual([e.get("stdout_check") for e in run["trace"]], ["missing", None, "satisfied", None])
        self.assertEqual(sum(len(e["calls"]) for e in run["trace"]), 5)
        self.assertEqual(summary([run], 20)["stdout_checks"], {"missing": 1, "satisfied": 1})
        self.assertIn("requires 2 stdout sink(s). The current plan has 1", contexts[1]["destination_feedback"])
        self.assertNotIn("destination_feedback", contexts[2])
        self.assertNotIn("destination_feedback", contexts[3])
        self.assertEqual(run["revisions"][0]["result"], "plan")

    def test_no_spurious_inspection(self):
        task = JOBS[0]
        for t, source, enabled, turns in (
            (task, "invalid", True, 2),
            (task, task.reference_solution, False, 2),
            (task, task.reference_solution, True, 1),
            (TASKS[1], TASKS[1].reference_solution, True, 2),
        ):
            def author(messages, timeout):
                if json.loads(messages[-1]["content"])["turn"] == 1:
                    return reply(source=source, tools=[CHECK])
                return reply(submit=True)

            with patch("agent_session.stdout_check") as inspect:
                evaluate(BINARY, t, "", author, Budget(turns=turns), stdout_feedback=enabled)
                inspect.assert_not_called()

    def test_no_plan_text_in_feedback(self):
        sinks = [dict(kind="file", name="stdout", path="canary")]
        with patch("agent_session.mcp", return_value=dict(error=None, text=json.dumps(dict(sinks=sinks)))):
            hint = stdout_check(None, None, None, 1)
            self.assertIn("plan has 0", hint)
            self.assertNotIn("canary", hint)
        for answer in (dict(error="tool_error"), dict(error=None, text='{"sinks":[{}]}'),
                       dict(error=None, text='{"sinks":"canary"}')):
            with patch("agent_session.mcp", return_value=answer), self.assertRaises(Stop):
                stdout_check(None, None, None, 1)

    def test_output_categories_preserve_exact_grading(self):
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
            self.assertEqual(stdout_difference([b"other", candidate], [expected, b"other"]), label)
        self.assertEqual(stdout_difference([], [expected]), "sections")
        self.assertEqual(stdout_difference([b"x", b"x"], [expected, expected]), "sections")
        with self.assertRaises(ValueError):
            validate_draft(dict(turn=1, result="output_mismatch", diagnostic=None, stdout_difference="canary"))

    def test_window_mismatch_never_reaches_agent(self):
        task = next(t for t in JOBS if t.task_id == "T17")
        for old, new, expected in (
            ("partition_by: [.unit], ", "", "cells"),
            ("visits.ok", "visits.ok |> sort(asc(.day))", "order"),
            ("asc(.day)", "asc(.day), asc(.score)", "cells"),
        ):
            def author(messages, timeout):
                context = json.loads(messages[-1]["content"])
                if context["turn"] == 1:
                    return reply(source=task.reference_solution.replace(old, new), tools=[CHECK, TEST])
                self.assertEqual(set(context), {"turn", "tools_left", "max_turns", "feedback"})
                return reply(submit=True)

            run = evaluate(BINARY, task, "", author, BUDGET, stdout_feedback=True)
            self.assertEqual(run["status"], "output_mismatch")
            self.assertEqual(run["revisions"][0]["stdout_difference"], expected)

    def test_calibration_records_only_fixed_labels(self):
        def agent(messages, timeout):
            context = json.loads(messages[-1]["content"])
            if context["turn"] == 1:
                self.assertEqual(context["guide"], "")
                self.assertIn(TASK.reference_solution, context["request"])
                return dict(text="canary")
            if context["turn"] == 2:
                return reply(source=TASK.reference_solution, tools=[CHECK, TEST])
            return reply(submit=True)

        result = calibrate(BINARY, "guide", agent, 1, "copy_brief")
        self.assertTrue(result["exact_first_write"])
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["invalid_shapes"], ["non_json"])
        self.assertNotIn("canary", json.dumps(result))
        self.assertEqual(shape('{"source":"canary"}'), "source_object")

    def test_archives(self):
        sessions = load(TRIAL)
        reminders = load(REMINDERS)
        followup = inspect_destinations(reminders, reminder_control=sessions[0])
        self.assertEqual(followup["reminder"]["sessions"], 12)
        with self.assertRaises(ValueError):
            inspect_destinations(reminders)
        calibration = load(PROBE)
        headers = load(COLUMNS)
        self.assertEqual(inspect_columns(headers, sessions[0])["explicit"]["sessions"], 4)
        with self.assertRaises(ValueError):
            inspect_columns(headers[:-1], sessions[0])
        result = inspect_destinations(sessions)
        self.assertEqual(sum(r["sessions"] for r in result.values()), 36)
        result = inspect_calibration(calibration, sessions[0])
        self.assertEqual(sum(r["sessions"] for r in result.values()), 16)
        with self.assertRaises(ValueError):
            inspect_calibration(calibration[:-1], sessions[0])
        with self.assertRaises(ValueError):
            inspect_destinations(sessions[:-1])
        modified = deepcopy(sessions)
        modified[1]["trace"][0]["stdout_check"] = "satisfied"
        with self.assertRaises(ValueError):
            inspect_destinations(modified)
        modified = deepcopy(calibration)
        modified[1]["invalid_shapes"] = ["canary"]
        with self.assertRaises(ValueError):
            inspect_calibration(modified, sessions[0])


if __name__ == "__main__":
    unittest.main()
