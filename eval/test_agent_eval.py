import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from agent_baseline import inspect_reports, unchanged_errors
from agent_eval import PROTOCOL, TASKS, Budget, capture_guide, evaluate, simulate, summary
from agent_session import TOOLS
from chat_adapter import complete
from phase5_mutations import wrong_answers

BINARY = Path("target/debug/dana")
TASK = TASKS[0]
SOURCE = TASK.reference_solution
CHECK = dict(name="check", arguments=dict(file="job.dana"))
TEST = dict(name="test", arguments=dict(file="job.dana"))


class AgentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.guide, _ = capture_guide(BINARY)

    def trial(self, *actions, budget=Budget(), repeat_feedback=False):
        stream = iter(actions)
        self.contexts = []

        def agent(messages, timeout):
            self.assertGreater(timeout, 0)
            self.contexts.append(json.loads(messages[-1]["content"]))
            action = next(stream)
            return dict(text=action if isinstance(action, str) else json.dumps(action),
                        input_tokens=50, output_tokens=10, cost_microusd=15)

        return evaluate(BINARY, TASK, self.guide, agent, budget, repeat_feedback=repeat_feedback)

    def test_repeated_diagnostic_feedback_is_opt_in_and_resets_on_edits(self):
        actions = [
            dict(source="invalid", tools=[CHECK, CHECK]),
            dict(tools=[TEST]),
            dict(tools=[dict(name="lock_catalog", arguments={})]),
            dict(source="invalid", tools=[CHECK, TEST]),
            dict(source="different", tools=[CHECK]),
            dict(source="invalid", tools=[CHECK]),
            dict(source=SOURCE, submit=True),
        ]
        self.trial(*actions)
        standard = self.contexts
        run = self.trial(*actions, repeat_feedback=True)
        self.assertEqual(run["status"], "verified")
        self.assertEqual([e["turn"] for e in run["trace"] if e.get("repair_hint")], [4])
        hint = self.contexts[4].pop("repair_hint")
        self.assertIn("check E0002", hint)
        self.assertIn("test E0002", hint)
        self.assertIn('"source"', hint)
        self.assertNotIn("invalid", hint)
        self.assertEqual(self.contexts, standard)
        self.assertEqual(unchanged_errors(run), {"E0002": 1})

    def test_no_hint_for_denials_or_after_last_turn(self):
        denied = dict(name="run", arguments={})
        run = self.trial(dict(source="invalid", tools=[denied, CHECK]),
                         dict(tools=[denied]), dict(tools=[CHECK]),
                         repeat_feedback=True, budget=Budget(turns=3))
        self.assertEqual(run["status"], "turn_limit")
        self.assertFalse(any("repair_hint" in event for event in run["trace"]))
        self.assertFalse(any("repair_hint" in context for context in self.contexts))

    def test_no_check_suggestion_after_tool_budget_is_spent(self):
        run = self.trial(dict(source="invalid", tools=[CHECK]), dict(tools=[CHECK]),
                         dict(source=SOURCE, submit=True), repeat_feedback=True, budget=Budget(tools=2))
        self.assertEqual(run["status"], "verified")
        self.assertNotIn("repair_hint", self.contexts[-1])
        self.assertEqual(unchanged_errors(run), {"E0002": 1})

    def test_repair_and_aggregation(self):
        repaired = self.trial(
            dict(source="invalid", tools=[CHECK, TEST]),
            dict(source="invalid", tools=[CHECK]),
            dict(source="still_invalid", tools=[CHECK]),
            dict(source=SOURCE, tools=[CHECK, TEST]),
            dict(submit=True),
        )
        self.assertEqual(repaired["status"], "verified")
        self.assertEqual(repaired["first_verified_turn"], 4)
        self.assertEqual(repaired["turns"], 5)
        self.assertEqual(len(repaired["revisions"]), 3)
        self.assertEqual(repaired["revisions"][0]["diagnostic"], "E0002")
        self.assertEqual(self.contexts[1]["feedback"][0]["error"], "E0002")
        self.assertEqual({tool["name"] for tool in self.contexts[0]["tools"]}, set(TOOLS))
        self.assertNotIn(SOURCE, json.dumps(self.contexts[0]))
        self.assertNotIn("still_invalid", json.dumps(repaired))
        first = self.trial(dict(source=SOURCE, submit=True))
        unfinished = self.trial(dict(source=SOURCE, tools=[TEST]), budget=Budget(turns=1))
        totals = summary([first, repaired, unfinished], 5)
        self.assertEqual(totals["sessions"], 3)
        self.assertEqual(totals["verified_by_turn"], {"1": 1, "3": 1, "5": 2})
        self.assertEqual(totals["first_verified_draft_by_turn"], {"1": 2, "3": 2, "5": 3})
        self.assertEqual(totals["median_turns_completed"], 3)
        self.assertEqual(totals["median_edits_completed"], 1)
        self.assertEqual(totals["median_turns_to_working_draft_completed"], 2.5)
        self.assertEqual(totals["repeated_errors"], {"E0002": 1})
        self.assertEqual(unchanged_errors(repaired), {"E0002": 1})
        self.assertEqual(totals["tool_calls"], {"check": 4, "test": 3})
        self.assertEqual(totals["cost_microusd"], 105)
        self.assertEqual(totals["input_tokens"], 350)
        self.assertEqual(totals["first_draft_verified"], 2)

    def test_regression_and_private_grade(self):
        _, wrong = next(wrong_answers(TASKS))
        run = self.trial(dict(source=SOURCE, tools=[CHECK]),
                         dict(source=wrong, tools=[TEST]), dict(submit=True))
        self.assertEqual(run["first_verified_turn"], 1)
        self.assertEqual(run["status"], "output_mismatch")
        self.assertEqual(self.contexts[2]["feedback"], [dict(error=None, text="ok (1 passed)")])
        self.assertNotIn("output_mismatch", json.dumps(self.contexts[1:]))
        self.assertEqual(summary([run], 20)["verified"], 0)

    def test_distinguishes_author_test_and_plan_errors(self):
        failing_test = SOURCE.replace('| "Travel" | 2.00 |', '| "Travel" | 3.00 |')
        missing_sink = SOURCE.replace(
            "sink out_bad = stdout from receipts.bad |> select(.line, .column, .error_kind)\n", ""
        )
        run = self.trial(dict(source=failing_test, tools=[TEST]),
                         dict(source=missing_sink, tools=[CHECK]),
                         dict(source=SOURCE, submit=True))
        self.assertEqual([r["result"] for r in run["revisions"]], ["test", "plan", "verified"])
        self.assertEqual(run["trace"][0]["calls"][0]["error"], "E0301")

    def test_denials_and_limits(self):
        attempt = dict(name="run", arguments={"file": "job.dana"})
        override = dict(name="check", arguments={"file": "job.dana", "policy": "alternate"})
        run = self.trial("not json", dict(submit=True), dict(tools=[attempt, override]),
                         dict(tools=[CHECK]), budget=Budget(tools=2))
        self.assertEqual(run["status"], "tool_limit")
        self.assertEqual(summary([run], 20)["invalid_actions"], 2)
        self.assertEqual([f["error"] for f in self.contexts[-1]["feedback"]],
                         ["unauthorized", "invalid_arguments"])
        self.assertEqual(run["revisions"], [])
        self.assertEqual(self.trial("bad", budget=Budget(turns=1))["status"], "turn_limit")
        with patch("agent_session.mcp", side_effect=subprocess.TimeoutExpired("test", 1)):
            self.assertEqual(self.trial()["status"], "time_limit")

    def test_unavailable_and_malformed_adapter(self):
        with patch("agent_session.grade_source", side_effect=OSError):
            run = self.trial(dict(source=SOURCE, submit=True))
        self.assertEqual(run["status"], "grader_unavailable")
        result = evaluate(BINARY, TASK, self.guide, lambda *_: {}, Budget())
        self.assertEqual(result["status"], "adapter_unavailable")
        self.assertIsNone(summary([result], 20)["median_turns_completed"])

    def test_all_workflows(self):
        for task in TASKS:
            with self.subTest(task=task.task_id):
                run = evaluate(BINARY, task, self.guide, simulate(task), Budget())
                self.assertEqual(run["status"], "verified")
                self.assertEqual(run["first_verified_turn"], 3)
                self.assertEqual(run["turns"], 4)
                self.assertIsNone(summary([run], 20)["input_tokens"])

    def test_adapter_process(self):
        with tempfile.TemporaryDirectory() as tmp:
            adapter = Path(tmp) / "agent.py"
            report = Path(tmp) / "results.json"
            adapter.write_text(
                "import json, sys\n"
                "request = json.load(sys.stdin)\n"
                "assert len(request['messages']) == 2\n"
                "assert request['max_tokens'] == 4096\n"
                f"source = {SOURCE!r} if request['model'] == 'a' else 'invalid'\n"
                "json.dump(dict(text=json.dumps(dict(source=source, submit=True))), sys.stdout)\n"
            )
            cmd = [sys.executable, "-B", "eval/agent_eval.py", "--adapter", adapter,
                   "--model", "a", "--model", "b", "--repeats", "2", "--task", "T01",
                   "--max-output-tokens", "4096", "--out-json", report]
            subprocess.run(cmd, stdout=subprocess.PIPE, check=True)
            data = json.loads(report.read_text())
            self.assertFalse(data["simulated"])
            self.assertEqual(data["max_tokens"], 4096)
            self.assertEqual(data["models"]["a"]["summary"]["verified"], 2)
            self.assertEqual(data["models"]["b"]["summary"]["terminal_statuses"], {"check": 2})
            self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
            self.assertEqual(json.loads(report.read_text()), data)

    def test_baseline_coverage(self):
        trial = self.trial(dict(source=SOURCE, submit=True))
        runs = [dict(trial, task=t.task_id, repeat=n) for t in TASKS for n in (1, 2, 3)]
        group = dict(sessions=runs, summary=summary(runs, 20))
        report = dict(protocol=PROTOCOL, simulated=False, repeats=3, budget=dict(turns=20),
                      max_tokens=4096, guide_sha256="test", models=dict(a=group, b=group))
        other = dict(report, models=dict(c=group))
        self.assertEqual(inspect_reports([report, other])["a"]["summary"]["verified"], 36)
        for change in (dict(simulated=True), dict(max_tokens=8192), dict(guide_sha256="different"),
                       dict(repeat_feedback=True),
                       dict(repeats=1), dict(models={}), dict(models=dict(a=group))):
            with self.assertRaises(ValueError):
                inspect_reports([report, dict(other, **change)])
        runs[0] = dict(runs[0], status="adapter_unavailable")
        with self.assertRaisesRegex(ValueError, "summary"):
            inspect_reports([report, other])
        group["summary"] = summary(runs, 20)
        self.assertEqual(inspect_reports([report, other])["c"]["unavailable"], 1)
        runs[0] = runs[1]
        with self.assertRaisesRegex(ValueError, "per task"):
            inspect_reports([report, other])

    def test_chat_mapping(self):
        sample = b'{"choices":[{"message":{"content":"answer"}}],"usage":{"prompt_tokens":32}}'
        with patch.dict("os.environ", DANA_EVAL_CHAT_URL="https://example.org/chat"), \
                patch("chat_adapter.HTTPSConnection") as client:
            conn = client.return_value
            response = io.BytesIO(sample)
            response.status = 200
            conn.getresponse.return_value = response
            request = dict(model="mock", messages=[])
            self.assertEqual(complete(request), dict(text="answer", input_tokens=32, output_tokens=None))
            self.assertEqual(json.loads(conn.request.call_args.kwargs["body"]), request)
            conn.close.assert_called_once()

    def test_token_limit_without_text_is_a_model_outcome(self):
        sample = b'{"choices":[{"message":{"content":null},"finish_reason":"length"}],"usage":{"completion_tokens":4096}}'
        with patch.dict("os.environ", DANA_EVAL_CHAT_URL="https://example.org/chat"), \
                patch("chat_adapter.HTTPSConnection") as client:
            response = io.BytesIO(sample)
            response.status = 200
            client.return_value.getresponse.return_value = response
            reply = complete(dict(model="mock", messages=[], max_tokens=4096))
        run = evaluate(BINARY, TASK, self.guide, lambda *_: reply, Budget())
        self.assertEqual(run["status"], "output_token_limit")
        self.assertEqual(run["turns"], 1)
        self.assertEqual(run["trace"][0]["finish_reason"], "length")
        self.assertEqual(summary([run], 20)["output_tokens"], 4096)
        self.assertEqual(run["revisions"], [])


if __name__ == "__main__":
    unittest.main()
