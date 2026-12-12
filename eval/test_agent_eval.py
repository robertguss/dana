import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import agent_checks
import agent_fragments
from agent_baseline import inspect_reports, unchanged_errors
from agent_eval import PROTOCOL, TASKS, Budget, capture_guide, evaluate, simulate, summary
from agent_recovery import compare, parser_change, summarize
from agent_session import EDIT_OPTION, MAX_SOURCE, TOOLS, name_error, parse_action, replace_fragment
from chat_adapter import complete
from phase5_mutations import EDITS, wrong_answers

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

    def test_context_recovery_shares_one_prefix_and_isolates_revisions(self):
        for fresh_first in (False, True):
            contexts = []

            def agent(messages, timeout):
                ctx = json.loads(messages[-1]["content"])
                contexts.append((len(messages), ctx, timeout))
                if ctx["turn"] == 1:
                    action = dict(source="bad_draft", tools=[CHECK, TEST])
                elif ctx["turn"] == 2:
                    action = dict(tools=[CHECK, TEST])
                elif "current_source" in ctx:
                    action = dict(source=SOURCE, submit=True)
                else:
                    self.assertEqual(json.loads(messages[2]["content"])["source"], "bad_draft")
                    self.assertNotIn(SOURCE, json.dumps(messages))
                    action = dict(submit=True)
                return dict(text=json.dumps(action), cost_microusd=17)

            run = compare(BINARY, TASK, self.guide, agent, Budget(turns=3, tools=4), fresh_first)
            self.assertEqual(len(contexts), 4)
            fresh, full = contexts[2:] if fresh_first else reversed(contexts[2:])
            self.assertEqual((fresh[0], full[0]), (2, 6))
            self.assertEqual(run["tools_left"], 0)
            for _, ctx, timeout in (fresh, full):
                self.assertEqual((ctx["turn"], ctx["max_turns"], ctx["tools_left"]), (3, 3, 0))
                self.assertLessEqual(timeout, run["seconds_left"])
                self.assertEqual(ctx["feedback"], contexts[1][1]["feedback"])
            for key in ("task", "request", "guide", "tools", "policy", "lock"):
                self.assertEqual(fresh[1][key], contexts[0][1][key])
            self.assertEqual(fresh[1]["current_source"], "bad_draft")
            self.assertEqual(fresh[1]["last_tools"], ["check", "test"])
            self.assertEqual(run["fresh"]["status"], "verified")
            self.assertEqual(run["full"]["status"], "check")
            self.assertEqual(run["full"]["revisions"], [])
            self.assertEqual(run["fresh"]["first_verified_turn"], 3)
            self.assertEqual(len(run["fresh"]["probe"]), 2)
            self.assertNotIn("bad_draft", json.dumps(run))
            totals = summarize([run])
            self.assertEqual(totals["cost_microusd"], 68)
            self.assertEqual(totals["fresh"]["cleared"], 1)
            self.assertEqual(totals["full"]["next_edits"], 0)

    def test_context_recovery_never_resets_budgets_or_forks_twice(self):
        def agent(messages, timeout):
            return dict(text=json.dumps(dict(source="invalid", tools=[CHECK])))

        def run(turns, tools):
            return compare(BINARY, TASK, self.guide, agent, Budget(turns, tools), True)

        for sample, expected in [(run(4, 4), "turn_limit"), (run(4, 2), "tool_limit")]:
            self.assertEqual(sample["initial"]["turns"], 2)
            for key in ("full", "fresh"):
                self.assertEqual(sample[key]["status"], expected)
                self.assertNotIn("probe", sample[key])
                self.assertEqual(sample[key]["turns"], 2 if expected == "turn_limit" else 1)
        short = run(2, 4)
        self.assertEqual(short["initial"]["status"], "turn_limit")
        self.assertEqual(summarize([short])["pairs"], 0)
        self.assertNotIn("fresh", short)

    def test_context_recovery_without_stall_or_with_unavailable_probe(self):
        completed = compare(BINARY, TASK, self.guide, simulate(TASK), Budget(), False)
        self.assertEqual(completed["initial"]["status"], "verified")
        self.assertNotIn("full", completed)
        actions = iter([dict(source="bad", tools=[CHECK]), dict(tools=[CHECK]),
                        dict(source="different", submit=True), dict(submit=True)])
        with patch("agent_recovery.mcp", side_effect=OSError):
            sample = compare(BINARY, TASK, self.guide, lambda *_: dict(text=json.dumps(next(actions))),
                             Budget(), False)
        totals = summarize([completed, sample])
        self.assertEqual((totals["starts"], totals["pairs"], totals["unavailable"]), (2, 1, 1))
        self.assertEqual(totals["full"]["next_edits"], 1)
        self.assertEqual(totals["full"]["cleared"], 0)

    def test_recovery_distinguishes_a_different_error_from_success(self):
        actions = iter([dict(source="bad", tools=[CHECK]), dict(tools=[CHECK]),
                        dict(source=SOURCE.replace("receipts.ok", "missing.ok"), submit=True),
                        dict(source="still_bad", submit=True)])
        sample = compare(BINARY, TASK, self.guide, lambda *_: dict(text=json.dumps(next(actions))),
                         Budget(), False)
        totals = summarize([sample])
        self.assertEqual(totals["full"]["changed_error"], 1)
        self.assertEqual(totals["fresh"]["changed_error"], 0)
        for key in ("full", "fresh"):
            self.assertEqual(totals[key]["next_edits"], 1)
            self.assertEqual(totals[key]["cleared"], 0)
            self.assertEqual(totals[key]["verified"], 0)

    def test_recovery_cli_alternates_order_and_preserves_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            adapter = Path(tmp) / "agent.py"
            report = Path(tmp) / "results.json"
            adapter.write_text(
                "import json, sys\n"
                "request = json.load(sys.stdin)\n"
                "assert request['max_tokens'] == 4096\n"
                "ctx = json.loads(request['messages'][-1]['content'])\n"
                f"action = dict(source='invalid', tools=[{CHECK!r}])\n"
                f"if ctx['turn'] == 3: action = dict(source={SOURCE!r}, submit=True)\n"
                "json.dump(dict(text=json.dumps(action)), sys.stdout)\n"
            )
            cmd = [sys.executable, "-B", "eval/agent_recovery.py", "--adapter", adapter,
                   "--model", "test", "--repeats", "2", "--task", "T01", "--out-json", report]
            subprocess.run(cmd, stdout=subprocess.PIPE, check=True)
            data = json.loads(report.read_text())
            self.assertEqual([s["fresh_first"] for s in data["starts"]], [True, False])
            self.assertEqual(data["summary"], summarize(data["starts"]))
            self.assertEqual(data["summary"]["fresh"]["verified_by_turn"]["5"], 2)
            self.assertEqual(data["summary"]["full"]["cleared"], 2)
            self.assertNotIn(SOURCE, report.read_text())
            self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
            self.assertEqual(json.loads(report.read_text()), data)

            edit_report = Path(tmp) / "edits.json"
            subprocess.run([*cmd[:-1], edit_report, "--candidate", "edit"], stdout=subprocess.PIPE, check=True)
            data = json.loads(edit_report.read_text())
            self.assertEqual(data["protocol"], "agent-edit-v1")
            self.assertEqual([s["edit_first"] for s in data["starts"]], [True, False])
            self.assertEqual(data["summary"], summarize(data["starts"], "edit"))
            self.assertEqual(data["summary"]["edit"]["used_fragment"], 0)
            self.assertEqual(data["summary"]["edit"]["line_changed"], 2)
            self.assertNotIn("fresh", data["summary"])

    def test_edit_is_opt_in_and_requires_exactly_one_replacement(self):
        action = dict(edit=dict(old="old", new="new"), submit=True)
        self.assertIsNone(parse_action(json.dumps(action), True))
        self.assertIsNone(parse_action(json.dumps(action), False, True))
        for invalid in (dict(action, source=SOURCE), dict(action, path="schema.lock"),
                        dict(action, tools=[CHECK]), dict(action, edit=None),
                        dict(action, edit=[action["edit"]]), dict(action, edit=dict(old="a")),
                        dict(action, edit=dict(old="a", new=0)),
                        dict(action, edit=dict(old="a", new="x", file="dana.policy")),
                        dict(action, edit=dict(old="a", new="\ud800"))):
            self.assertIsNone(parse_action(json.dumps(invalid), True, True))
        duplicate = '{"edit":{"old":"a","old":"b","new":"c"},"submit":true}'
        self.assertIsNone(parse_action(duplicate, True, True))
        self.assertEqual(replace_fragment("é\nx", dict(old="é\n", new="")), ("x", "applied"))
        for source, old, new, reason in [
            ("aaa", "aa", "b", "ambiguous"), ("a b a", "a", "b", "ambiguous"),
            ("abc", "d", "e", "missing"), ("abc", "", "x", "empty_match"),
            ("abc", "b", "b", "unchanged"), ("abc", "abc", " ", "blank_result"),
            ("abc", "a", "é" * (MAX_SOURCE // 2), "oversize"),
        ]:
            self.assertEqual(replace_fragment(source, dict(old=old, new=new)), (None, reason))

    def test_fragment_rejections_are_atomic_and_do_not_spend_tools(self):
        prefix = "aaa_marker "
        actions = iter([
            dict(source=prefix + SOURCE, tools=[CHECK]), dict(tools=[CHECK]),
            dict(edit=dict(old="aa", new=""), tools=[CHECK]),
            dict(edit=dict(old="missing_fragment", new=""), submit=True),
            dict(edit=dict(old=prefix, new=""), tools=[CHECK]), dict(submit=True),
            dict(submit=True),
        ])
        history = []

        def agent(messages, timeout):
            history.append(messages.copy())
            return dict(text=json.dumps(next(actions)))

        run = compare(BINARY, TASK, self.guide, agent, Budget(6, 3), True, candidate="edit")
        self.assertEqual(history[2][1:], history[-1][1:])
        self.assertTrue(history[2][0]["content"].endswith(EDIT_OPTION))
        self.assertNotIn(EDIT_OPTION, history[-1][0]["content"])
        self.assertEqual(run["full"]["status"], "check")
        self.assertEqual(run["edit"]["status"], "verified")
        edits = run["edit"]["trace"]
        self.assertEqual([e.get("edit") for e in edits], ["ambiguous", "missing", "applied", None])
        self.assertEqual([len(e["calls"]) for e in edits], [0, 0, 1, 0])
        self.assertEqual([e["revision"] for e in edits], [1, 1, 2, 2])
        self.assertNotIn("probe", run["edit"])
        self.assertTrue(run["edit"]["later_probe"][0]["line_changed"])
        self.assertFalse(run["edit"]["later_probe"][0]["same_site"])
        self.assertNotIn(prefix, json.dumps(run))
        self.assertNotIn("missing_fragment", json.dumps(run))
        summary_edit = summarize([run], "edit")["edit"]
        self.assertEqual(summary_edit["used_fragment"], 1)
        self.assertEqual(summary_edit["next_edits"], 0)
        self.assertEqual(summary_edit["fragment_outcomes"], {"ambiguous": 1, "missing": 1, "applied": 1})

    def test_edit_fallback_and_tool_budget_before_write(self):
        actions = iter([dict(source="bad", tools=[CHECK]), dict(tools=[CHECK]),
                        dict(submit=True), dict(edit=dict(old="bad", new=SOURCE), tools=[TEST])])
        run = compare(BINARY, TASK, self.guide, lambda *_: dict(text=json.dumps(next(actions))),
                      Budget(3, 2), False, candidate="edit")
        self.assertEqual(run["edit"]["status"], "tool_limit")
        self.assertFalse(run["edit"]["revisions"])
        actions = iter([dict(source="bad", tools=[CHECK]), dict(tools=[CHECK]),
                        dict(source=SOURCE, submit=True), dict(edit=dict(old="bad", new=SOURCE), submit=True)])
        run = compare(BINARY, TASK, self.guide, lambda *_: dict(text=json.dumps(next(actions))),
                      Budget(3, 2), True, candidate="edit")
        self.assertEqual(run["edit"]["status"], "verified")
        self.assertEqual(run["full"]["status"], "turn_limit")
        self.assertEqual(run["full"]["trace"][0]["error"], "invalid_action")

    def test_edits_apply_to_the_latest_draft_and_can_submit(self):
        actions = iter([dict(source="bad_one " + SOURCE, tools=[CHECK]), dict(tools=[CHECK]),
                        dict(submit=True), dict(edit=dict(old="bad_one", new="bad_two"), tools=[CHECK]),
                        dict(edit=dict(old="bad_two ", new=""), submit=True)])
        run = compare(BINARY, TASK, self.guide, lambda *_: dict(text=json.dumps(next(actions))),
                      Budget(4, 3), False, candidate="edit")
        self.assertEqual(run["edit"]["status"], "verified")
        self.assertTrue(run["edit"]["probe"][0]["same_site"])
        totals = summarize([run], "edit")["edit"]
        self.assertEqual(totals["fragment_outcomes"], {"applied": 2})
        self.assertEqual(totals["used_fragment"], 1)
        self.assertEqual(totals["cleared"], 0)
        self.assertEqual(totals["verified"], 1)

    def test_parser_comparison_uses_position_and_message_without_retaining_either(self):
        prior = dict(error="E0002", text="error[E0002]: job.dana:2:3: expected a name\n  2 | wrong")
        before = "one\nwrong"
        after = "one\nnew"
        same = dict(prior, text=prior["text"].replace("wrong", "new"))
        self.assertEqual(parser_change(prior, same, before, after), dict(line_changed=True, same_site=True))
        escaped = dict(prior, text=prior["text"].replace("\n", "\\n"))
        self.assertEqual(parser_change(escaped, same, before, after), dict(line_changed=True, same_site=True))
        for text in (prior["text"].replace("2:3", "2:4"), prior["text"].replace("name", "symbol")):
            self.assertEqual(parser_change(prior, dict(prior, text=text), before, before + "\nextra"),
                             dict(line_changed=False, same_site=False))
        self.assertEqual(parser_change(dict(text="no position"), same, before, after), {})

    def test_interrupted_edit_pair_keeps_trace_but_skips_both_outcomes(self):
        actions = iter([dict(source="bad", tools=[CHECK]), dict(tools=[CHECK]),
                        dict(source=SOURCE, submit=True)])

        def agent(messages, timeout):
            if EDIT_OPTION in messages[0]["content"]:
                return {}
            return dict(text=json.dumps(next(actions)))

        sample = compare(BINARY, TASK, self.guide, agent, Budget(3, 2), False, candidate="edit")
        self.assertEqual(sample["full"]["status"], "verified")
        self.assertEqual(sample["edit"]["status"], "adapter_unavailable")
        totals = summarize([sample], "edit")
        self.assertEqual((totals["pairs"], totals["complete_pairs"], totals["unavailable"]), (1, 0, 1))
        self.assertEqual(totals["full"]["verified"], 0)
        self.assertIsNone(totals["cost_microusd"])

    def test_fragment_repair_restores_reference_programs(self):
        restored = set()
        for task, wrong in wrong_answers(TASKS):
            correct, mistake = EDITS[task.task_id]
            if mistake not in wrong:
                continue
            with self.subTest(task=task.task_id):
                fixed, status = replace_fragment(wrong, dict(old=mistake, new=correct))
                self.assertEqual(status, "applied")
                self.assertEqual(fixed, task.reference_solution)
                restored.add(task.task_id)
        self.assertEqual(restored, {task.task_id for task in TASKS})

    def test_isolated_repairs_verify_and_keep_the_seed_separate(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "repairs.json"
            cmd = [sys.executable, "-B", "eval/agent_fragments.py", "--simulate", "--out-json", path]
            subprocess.run(cmd, check=True, capture_output=True)
            data = json.loads(path.read_text())
            self.assertTrue(data["simulated"])
            self.assertEqual(data["summary"], agent_fragments.summarize(data["runs"]))
            self.assertEqual(data["summary"]["exact_verified"], len(agent_fragments.CASES))
            self.assertEqual(data["summary"]["verified_by_turn"]["1"], len(agent_fragments.CASES))
            for run in data["runs"]:
                self.assertEqual(run["seed"]["turn"], 0)
                self.assertEqual(run["seed"]["result"], agent_fragments.CASES[run["case"]][-1])
                self.assertEqual([v["turn"] for v in run["revisions"]], [1])
                self.assertEqual(run["trace"][0]["edit"], "applied")
            self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
            self.assertEqual(json.loads(path.read_text()), data)
            self.assertEqual(agent_fragments.verify_report(data), data["summary"])
            with self.assertRaisesRegex(ValueError, "duplicated"):
                agent_fragments.verify_report(dict(data, runs=data["runs"][1:] + data["runs"][1:2]))
            with self.assertRaisesRegex(ValueError, "protocol"):
                agent_fragments.verify_report(dict(data, batch_guidance=True))
            with self.assertRaisesRegex(ValueError, "summary"):
                agent_fragments.verify_report(dict(data, summary={}))
            data["runs"][0]["trace"][0]["edit"] = "unchanged"
            with self.assertRaisesRegex(ValueError, "fragment"):
                agent_fragments.verify_report(data)

    def test_repair_rejects_whole_file_and_uses_latest_draft(self):
        def agent(messages, timeout):
            ctx = json.loads(messages[-1]["content"])
            if ctx["turn"] == 1:
                self.assertEqual(ctx["last_tools"], ["check"])
                self.assertEqual(ctx["feedback"][0]["error"], "E0002")
                self.assertNotIn("seed", ctx)
                self.assertNotIn(SOURCE, ctx["current_source"])
                action = dict(edit=dict(old=ctx["current_source"], new=SOURCE), tools=[CHECK])
            elif ctx["turn"] == 2:
                self.assertEqual(ctx["tools_left"], 6)
                action = dict(source=SOURCE, submit=True)
            else:
                self.assertEqual(ctx["tools_left"], 6)
                action = dict(edit=dict(old="fake_file(receipts, {", new="fake_file(receipts, table {"), submit=True)
            return dict(text=json.dumps(action))

        run = agent_fragments.repair(BINARY, self.guide, "file_table", agent)
        self.assertEqual(run["status"], "verified")
        self.assertEqual([e["edit"] for e in run["trace"]], ["whole_file", "whole_file", "applied"])
        self.assertNotIn("receipts", json.dumps(run))
        self.assertEqual(agent_fragments.summarize([run])["verified_by_turn"], {"1": 0, "2": 0, "3": 1})

    def test_fragment_submission_without_edits_still_faces_output_checks(self):
        def agent(messages, timeout):
            ctx = json.loads(messages[-1]["content"])
            self.assertIsNone(ctx["feedback"][0]["error"])
            self.assertNotIn("output_mismatch", messages[-1]["content"])
            return dict(text='{"submit":true}')

        run = agent_fragments.repair(BINARY, self.guide, "pay_filter", agent)
        self.assertEqual(run["status"], "output_mismatch")
        self.assertEqual(run["revisions"], [])
        self.assertEqual(agent_fragments.summarize([run])["applied"], 0)
        lost = agent_fragments.repair(BINARY, self.guide, "total_field", lambda *_: {})
        self.assertEqual(agent_fragments.summarize([run, lost])["unavailable"], 1)

    def test_repaired_draft_still_requires_submission(self):
        prompt = agent_fragments.PROMPT + "\n" + agent_fragments.BATCH

        def agent(messages, timeout):
            self.assertEqual(messages[0]["content"], prompt)
            ctx = json.loads(messages[-1]["content"])
            if ctx["turn"] == 1:
                action = dict(edit=dict(old="sum(.amunt)", new="sum(.amount)"), tools=[CHECK, TEST])
            else:
                action = dict(tools=[CHECK])
            return dict(text=json.dumps(action))

        run = agent_fragments.repair(BINARY, self.guide, "total_field", agent, prompt)
        stats = agent_fragments.summarize([run])
        self.assertEqual(run["status"], "turn_limit")
        self.assertEqual(stats["working_by_turn"]["1"], 1)
        self.assertEqual(stats["verified_by_turn"]["3"], 0)
        self.assertEqual(stats["checked_together"], 1)
        self.assertEqual(stats["tools"], 4)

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

    def test_name_errors_come_only_from_the_first_diagnostic(self):
        header = "check: error[E0101]: T03.dana:14:59: "
        for note in (header + "new reason | unknown column '.sensitive'",
                     "prefix " + header + "unknown source 'sensitive'",
                     header.replace("E0101", "E0002") + "duplicate aggregate name 'sensitive'",
                     header + "bad token\n" + header + "unknown source 'sensitive'"):
            self.assertEqual(name_error(note), "other")

    def test_join_name_errors_are_fixed_labels_and_never_feedback(self):
        task = TASKS[2]
        changes = [
            ("on: .student_id", "on: .sensitive_id", "unknown_column"),
            ("sum(.credits)", "sum(.sensitive)", "unknown_column"),
            ("total_credits: sum", "headcount: sum", "duplicate_aggregate"),
            ("join_many(enrollments", "join_many(sensitive", "unknown_table"),
            ("fake_db(students", "fake_db(sensitive", "unknown_source"),
            ("students |>", "students.ok |>", "database_arm"),
        ]
        actions = iter([dict(source=task.reference_solution.replace(old, new), tools=[CHECK])
                        for old, new, _ in changes] + [dict(source=task.reference_solution, submit=True)])

        def agent(messages, timeout):
            self.assertNotIn("name_error", json.dumps(messages))
            return dict(text=json.dumps(next(actions)))

        run = evaluate(BINARY, task, self.guide, agent, Budget())
        self.assertEqual(run["status"], "verified")
        self.assertEqual([d.get("name_error") for d in run["revisions"]],
                         [label for _, _, label in changes] + [None])
        self.assertNotIn("sensitive", json.dumps(run))
        totals = summary([run], 20)
        self.assertEqual(totals["name_errors"]["unknown_column"], 2)
        self.assertEqual(totals["repeated_name_errors"], {"unknown_column": 1})
        self.assertEqual(totals["repeated_errors"]["E0101"], 5)

    def test_database_fixture_and_tag_failures_are_distinct(self):
        task = TASKS[2]
        bad = task.reference_solution.replace("fake_db(", "fake_file(")
        actions = iter([dict(source=source, tools=[CHECK]) for source in
                        ("tag pii\n" + bad, bad, bad + "\n")] + [dict(source=task.reference_solution, submit=True)])
        run = evaluate(BINARY, task, self.guide, lambda *_: dict(text=json.dumps(next(actions))), Budget())
        self.assertEqual(summary([run], 20)["name_errors"], {"reserved_tag": 1, "fake_file_source": 2})
        self.assertEqual(summary([run], 20)["repeated_name_errors"], {"fake_file_source": 1})
        for revision in run["revisions"][:-1]:
            revision["name_error"] = "other"
        self.assertEqual(summary([run], 20)["repeated_name_errors"], {})

    def test_distinguishes_author_test_and_plan_errors(self):
        failing_test = SOURCE.replace('| "Travel" | 2.00 |', '| "Travel" | 3.00 |')
        missing_sink = SOURCE.replace(
            "sink out_bad = stdout from receipts.bad |> select(.line, .column, .error_kind)\n", ""
        )
        run = self.trial(dict(source=failing_test, tools=[TEST]),
                         dict(source=missing_sink, tools=[CHECK]),
                         dict(source=SOURCE, submit=True))
        self.assertEqual([r["result"] for r in run["revisions"]], ["test", "plan", "verified"])
        self.assertEqual(run["revisions"][1]["plan_failures"],
                         ["requirement_6", "requirement_7", "missing_stdout", "missing_sink"])
        self.assertNotIn("plan_failures", json.dumps(self.contexts))
        self.assertEqual(run["trace"][0]["calls"][0]["error"], "E0301")

    def test_extra_output_has_a_fixed_reason_and_no_source_text(self):
        task = TASKS[3]
        extra = 'sink extra_output = stdout from sales.bad |> select(.line, .column, .error_kind)\n'
        program = task.reference_solution.replace('test "', extra + 'test "')
        run = evaluate(BINARY, task, self.guide,
                       lambda *_: dict(text=json.dumps(dict(source=program, submit=True))), Budget())
        self.assertEqual(run["status"], "plan")
        self.assertEqual(run["revisions"][0]["plan_failures"], ["extra_sink"])
        self.assertNotIn("extra_output", json.dumps(run))
        self.assertEqual(agent_checks.metrics([run])["plan_failures"], {"extra_sink": 1})

    def test_combined_advice_changes_only_the_system_message(self):
        histories = []
        for enabled in (False, True):
            actions = iter([dict(source=SOURCE, tools=[CHECK, TEST]), dict(submit=True)])

            def agent(messages, timeout):
                histories.append(messages.copy())
                return dict(text=json.dumps(next(actions)), queue_ms=0, input_tokens=40, output_tokens=5)

            run = evaluate(BINARY, TASK, self.guide, agent, Budget(), batch_guidance=enabled)
            totals = agent_checks.metrics([run])
            self.assertEqual(totals["verified_by_turn"]["2"], 1)
            self.assertEqual(totals["verified_with_both_checks"], 1)
            self.assertEqual(totals["author_ms_without_queue"], run["author_ms"])
            self.assertEqual(totals["writes_checked_together"], 1)
            self.assertEqual((totals["turns"], totals["tools"], totals["queue_ms"]), (2, 2, 0))
            self.assertEqual((totals["input_tokens"], totals["output_tokens"]), (80, 10))
        self.assertEqual(histories[0][0]["content"], agent_checks.INSTRUCTIONS)
        self.assertEqual(histories[2][0]["content"], agent_checks.INSTRUCTIONS + "\n" + agent_checks.BATCH_INSTRUCTIONS)
        self.assertEqual(histories[1][1:], histories[3][1:])
        self.assertNotIn(EDIT_OPTION, histories[2][0]["content"])
        for bad_queue in (-1, True, 10 ** 9):
            run = evaluate(BINARY, TASK, self.guide, lambda *_: dict(text="{}", queue_ms=bad_queue), Budget())
            self.assertEqual(run["status"], "adapter_unavailable")

    def test_final_check_counts_do_not_transfer_across_revisions(self):
        changed = self.trial(dict(source=SOURCE, tools=[CHECK, TEST]), dict(source=SOURCE + "\n", submit=True))
        separate = self.trial(dict(source=SOURCE, tools=[CHECK]), dict(tools=[TEST]), dict(submit=True))
        totals = agent_checks.metrics([changed, separate])
        self.assertEqual(totals["verified"], 2)
        self.assertEqual(totals["writes_checked_together"], 1)
        self.assertEqual(totals["verified_with_both_checks"], 1)
        self.assertFalse(agent_checks.checked_final_draft(changed))
        self.assertTrue(agent_checks.checked_final_draft(separate))
        self.assertIsNone(totals["author_ms_without_queue"])

    def test_output_limit_keeps_both_starts_in_the_comparison(self):
        failed = evaluate(BINARY, TASK, self.guide,
                          lambda *_: dict(text="", finish_reason="length", output_tokens=4096), Budget())
        passed = self.trial(dict(source=SOURCE, submit=True))
        for enabled in (False, True):
            totals = agent_checks.summarize([dict(failed, batch_guidance=enabled),
                                             dict(passed, batch_guidance=not enabled)])
            winner, loser = ("original", "combined") if enabled else ("combined", "original")
            self.assertEqual(totals["verified_pairs"], {winner: 1})
            self.assertEqual(totals[loser]["sessions"], 1)
            self.assertEqual(totals[loser]["verified_by_turn"]["20"], 0)
            self.assertEqual(totals[loser]["output_tokens"], 4096)
            self.assertEqual(totals[winner]["verified_with_both_checks"], 0)

    def test_candidate_comparison_keeps_the_original_instructions(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "report.json"
            candidate = Path(tmp) / "dana"
            candidate.write_bytes(b"test binary")
            args = ["agent_checks", "--simulate", "--task", "T01", "--out-json", str(output),
                    "--candidate-bin", str(candidate)]
            guides = [("old guide", "a" * 64), ("new guide", "b" * 64)]
            with patch.object(sys, "argv", args), patch("agent_checks.capture_guide", side_effect=guides), \
                    patch("agent_checks.evaluate", return_value=self.trial(dict(source=SOURCE, submit=True))) as run, \
                    patch("builtins.print"):
                self.assertEqual(agent_checks.main(), 0)
            self.assertEqual([(c.args[0], c.args[2], c.kwargs["batch_guidance"]) for c in run.call_args_list],
                             [(candidate, "new guide", False), (BINARY, "old guide", False)])
            report = json.loads(output.read_text())
            self.assertEqual(report["protocol"], "agent-binaries-v1")
            self.assertEqual(report["candidate_guide_sha256"], "b" * 64)
            self.assertEqual(report["models"][0]["summary"]["candidate"]["verified"], 1)
            report["models"][0]["sessions"][0]["batch_guidance"] = True
            with self.assertRaisesRegex(ValueError, "Mixed"):
                agent_checks.verify_report(report)
            del report["candidate_guide_sha256"]
            with self.assertRaisesRegex(ValueError, "digest"):
                agent_checks.verify_report(report)

    def test_combined_comparison_balances_order_and_checks_pair_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "comparison.json"
            command = [sys.executable, "-B", "eval/agent_checks.py", "--simulate",
                       "--task", "T01", "--repeats", "2", "--out-json", path]
            subprocess.run(command, capture_output=True, check=True)
            report = json.loads(path.read_text())
            agent_checks.verify_report(report)
            self.assertTrue(report["simulated"])
            model = report["models"][0]
            runs = model["sessions"]
            self.assertEqual([r["batch_guidance"] for r in runs], [True, False, False, True])
            self.assertEqual(agent_checks.conditions(1, 0, 1), agent_checks.conditions(0, 1, 1))
            self.assertEqual(model["summary"]["verified_pairs"], {"both": 2})
            self.assertIsNone(model["summary"]["original"]["queue_ms"])
            self.assertNotEqual(subprocess.run(command, capture_output=True).returncode, 0)
            self.assertEqual(json.loads(path.read_text()), report)
            model["summary"]["original"]["turns"] += 1
            with self.assertRaisesRegex(ValueError, "summary"):
                agent_checks.verify_report(report)
            model["summary"]["original"]["turns"] -= 1
            runs[0]["trace"][-1]["revision"] -= 1
            with self.assertRaisesRegex(ValueError, "revision"):
                agent_checks.verify_report(report)
            runs[0]["trace"][-1]["revision"] += 1
            runs[0]["status"] = "adapter_unavailable"
            self.assertEqual(agent_checks.summarize(runs)["complete_pairs"], 1)
            with self.assertRaisesRegex(ValueError, "Unavailable"):
                agent_checks.verify_report(report)
            runs.pop()
            with self.assertRaisesRegex(ValueError, "misordered"):
                agent_checks.verify_report(report)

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
