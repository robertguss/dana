from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import mock_open, patch

from agent_eval import TASKS, capture_guide, simulate
from agent_heldout import BUDGET, CASES, FREEZE, MODELS, digest, preflight, run, schedule
from agent_session import evaluate
from heldout_free import complete
from phase5_guide_eval import grade_source
from heldout_report import ARCHIVE, SUPPLEMENT, load, report, study, totals, validate, validate_trace

BINARY = Path("target/debug/dana")


class HeldOutTests(unittest.TestCase):
    def test_references_and_semantic_counterexamples(self):
        preflight(BINARY)

    def test_schedule(self):
        slots = list(schedule())
        expected = Counter((m, f"T{i}", r) for i in range(13, 25) for m in MODELS for r in (1, 2, 3))
        self.assertEqual(Counter((m, t.task_id, r) for m, t, r in slots), expected)
        self.assertEqual(len(set(MODELS)), 3)
        self.assertTrue(set(t.task_id for t in TASKS).isdisjoint(t.task_id for t, _ in CASES))
        for i in range(0, 36, 3):
            self.assertEqual({slots[i + j][0] for j in (0, 36, 72)}, set(MODELS))

    def test_changed_conditions_never_call_provider(self):
        with tempfile.TemporaryDirectory() as work, patch("agent_heldout.adapter_turn") as send:
            binary = Path(work) / "dana"
            binary.write_bytes(b"changed")
            with patch("agent_heldout.capture_guide", return_value=("", "wrong")):
                with self.assertRaisesRegex(ValueError, "frozen protocol"):
                    run(binary, Path(work) / "out")
            send.assert_not_called()

    def test_free_routing(self):
        with patch("heldout_free.HTTPSConnection") as connect, patch("heldout_free.pace", return_value=1), \
                patch("heldout_free.os.environ", {"DANA_EVAL_API_KEY": "mock"}), \
                patch("heldout_free.Path.open", mock_open()):
            with self.assertRaises(ValueError):
                complete(dict(model="paid"))
            connect.assert_not_called()
            response = connect.return_value.getresponse.return_value
            response.status = 200
            body = dict(model=MODELS[0], choices=[dict(message=dict(content="ok"), finish_reason="stop")],
                        usage=dict(prompt_tokens=5, completion_tokens=7, cost=0))
            response.read.return_value = json.dumps(body)
            self.assertEqual(complete(dict(model=MODELS[0]))["cost_microusd"], 0)
            payload = json.loads(connect.return_value.request.call_args.kwargs["body"])
            self.assertEqual(payload["provider"]["max_price"], dict(prompt=0, completion=0, request=0))
            for model, cost in ((MODELS[0], 1), (MODELS[1], 0)):
                body["model"] = model
                body["usage"]["cost"] = cost
                response.read.return_value = json.dumps(body)
                with self.assertRaises(ValueError):
                    complete(dict(model=MODELS[0]))

    def test_repair_and_hidden_mismatch(self):
        guide = capture_guide(BINARY)[0]
        task, wrong = CASES[0]
        scripted = simulate(task)

        def author(messages, timeout):
            return dict(**scripted(messages, timeout), input_tokens=10, output_tokens=2, queue_ms=0,
                        cost_microusd=0)

        def submit_wrong(messages, timeout):
            return dict(text=json.dumps(dict(source=wrong, submit=True)), input_tokens=10,
                        output_tokens=2, cost_microusd=0, queue_ms=0)

        runs = []
        for agent in (author, submit_wrong):
            result = evaluate(BINARY, task, guide, agent, BUDGET)
            result["model"] = "scripted"
            validate_trace(result)
            runs.append(result)
        data = totals(runs)
        self.assertEqual(data["terminal_statuses"], {"verified": 1, "output_mismatch": 1})
        self.assertEqual((data["verified_by_turn"]["3"], data["verified_by_turn"]["5"]), (0, 1))
        self.assertEqual(data["first_verified_draft_by_turn"]["3"], 1)
        self.assertEqual((data["failed_first_drafts"], data["repaired_submissions"]), (2, 1))
        self.assertEqual((data["turns"], data["tools"], data["edits"]), (5, 4, 1))
        self.assertEqual(data["observed_usage"]["output_tokens"], 10)

    def test_missing_service_retains_denominator(self):
        runs = [dict(slot=i, model=m, task=t.task_id, repeat=n, protocol_sha256=digest(FREEZE),
                     status="adapter_unavailable", trace=[], revisions=[], turns=0, author_ms=1,
                     first_verified_turn=None) for i, (m, t, n) in enumerate(schedule(), 1)]
        data = report(runs)["overall"]
        self.assertEqual(data["sessions"], 108)
        self.assertEqual(data["unavailable"], 108)
        self.assertIsNone(data["input_tokens"])
        self.assertEqual(data["observed_usage"]["input_tokens"], 0)
        for invalid in (runs[:-1], runs[:1] + runs[:-1], [dict(runs[0], protocol_sha256="")] + runs[1:]):
            with self.assertRaises(ValueError):
                validate(invalid)

    def test_passing_author_checks_cannot_hide_a_missing_sink(self):
        for task, _ in CASES:
            if task.min_stdout_sinks:
                with self.subTest(task=task.task_id):
                    source = task.reference_solution.replace("sink out = stdout from result\n", "")
                    grade = grade_source(BINARY, task, source)
                    self.assertTrue(grade.check_ok and grade.test_ok and grade.format_idempotent)
                    self.assertFalse(grade.passed)
                    self.assertIn("missing_stdout", grade.plan_failures)
                    self.assertIn("missing_sink", grade.plan_failures)
                    self.assertIsNone(grade.outputs_ok)

    def test_window_counterexamples(self):
        task, _ = CASES[4]
        self.assertEqual(task.task_id, "T17")
        for before, after in (("visits.ok", "visits.ok |> sort(asc(.day))"),
                              ("asc(.day)", "asc(.day), asc(.score)")):
            source = task.reference_solution.replace(before, after)
            self.assertEqual(grade_source(BINARY, task, source).note, "outputs: stdout mismatch")

    def test_published_traces(self):
        runs = load(ARCHIVE)
        extra = load(SUPPLEMENT)
        data = study(runs, extra)
        self.assertEqual(data["all_starts"]["sessions"], len(runs) + len(extra))
        self.assertEqual(data["supplemented"]["overall"]["sessions"], 108)
        with self.assertRaises(ValueError):
            study(runs, extra[:-1])
        with self.assertRaises(ValueError):
            study(runs, [runs[0]] + extra)
        run = next(r for r in runs if r["status"] == "verified")
        for change in (dict(revision=9000), dict(text="unexpected"), dict(cost_microusd=3),
                       dict(finish_reason="other"), dict(queue_ms=10**7)):
            modified = deepcopy(run)
            modified["trace"][0].update(change)
            with self.assertRaises(ValueError):
                validate_trace(modified)
        with self.assertRaises(ValueError):
            validate_trace(dict(run, status="output_mismatch"))


if __name__ == "__main__":
    unittest.main()
