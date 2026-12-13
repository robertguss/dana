from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from output_contract import author_request
from phase5_guide_eval import grade_source

TOOLS = ("check", "explain", "test", "lock_catalog", "column_lineage", "quarantine_stub", "guide")
MAX_SOURCE = 128 * 1024
MAX_REPLY = 256 * 1024
MAX_CONTEXT = 2 * 1024 * 1024
INSTRUCTIONS = """Write a single complete Dana program with offline tests in job.dana.
Return one JSON object per turn. No Markdown. Example actions:
{"tools":[{"name":"lock_catalog","arguments":{}}]}
{"source":"entire replacement program","tools":[{"name":"check","arguments":{"file":"job.dana"}},{"name":"test","arguments":{"file":"job.dana"}}]}
{"submit":true}
Supply source when changing the file. Tools act on the updated file. You can call several
in one turn. Submit with the current or a new source and no tools when finished.
Only these tools are available. There is no live data. Submit within the stated budget."""
BATCH_INSTRUCTIONS = """When writing or revising job.dana, run check and test together in the same turn.
If both pass and the job meets the request, submit on the next turn.
Do not repeat a successful check on unchanged code."""
EDIT_OPTION = """You can also change job.dana by replacing a single fragment instead of supplying source.
Use edit with the exact old text (must occur exactly once) and replacement text, for example:
{"edit":{"old":"wrong fragment","new":"correct fragment"},"tools":[{"name":"check","arguments":{"file":"job.dana"}}]}
Use either edit or source. Include tools or submit as usual. A rejected edit leaves the file unchanged and runs no tools."""


@dataclass(frozen=True)
class Budget:
    turns: int = 20
    tools: int = 40
    seconds: int = 600


class Stop(Exception):
    pass


def remaining(deadline):
    seconds = deadline - time.monotonic()
    if seconds <= 0:
        raise Stop("time_limit")
    return seconds


def adapter_turn(executable, model, messages, timeout, *, max_tokens=None):
    payload = dict(model=model, messages=messages)
    if max_tokens is not None:
        payload["max_tokens"] = max_tokens
    request = json.dumps(payload)
    command = [sys.executable, "-I", executable] if executable.suffix == ".py" else [executable]
    allowed_env = ("PATH", "DANA_EVAL_API_KEY", "DANA_EVAL_CHAT_URL")
    with tempfile.TemporaryDirectory() as work:
        result = subprocess.run(
            command, input=request, cwd=work, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL, timeout=timeout, check=True,
            env={k: os.environ[k] for k in allowed_env if k in os.environ},
        )
    return json.loads(result.stdout)


def mcp(binary, root, deadline, call=None):
    request = dict(jsonrpc="2.0", id=1, method="tools/list" if call is None else "tools/call")
    if call is not None:
        request["params"] = call
    result = subprocess.run(
        [binary, "mcp", "--workspace", root / "workspace", "--policy", root / "dana.policy",
         "--lock", root / "schema.lock"],
        input=json.dumps(request, ensure_ascii=False) + "\n", cwd=root, env={}, text=True,
        capture_output=True, check=True, timeout=remaining(deadline),
    )
    response = json.loads(result.stdout)
    if "error" in response:
        if response["error"]["code"] == -32602:
            return dict(error="invalid_arguments", text="Check the tool schema and use job.dana.")
        raise Stop("tool_unavailable")
    body = response["result"]
    if call is None:
        return [tool for tool in body["tools"] if tool["name"] in TOOLS]
    text = body["content"][0]["text"]
    error = None
    if body["isError"]:
        match = re.match(r"error\[(E\d+)\]", text)
        error = match[1] if match else "tool_error"
    return dict(error=error, text=text)


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate field")
    return fields


def replace_fragment(current, edit):
    old, new = edit["old"], edit["new"]
    if not old:
        return None, "empty_match"
    if old == new:
        return None, "unchanged"
    start = current.find(old)
    if start < 0:
        return None, "missing"
    if current.rfind(old) != start:
        return None, "ambiguous"
    updated = current[:start] + new + current[start + len(old):]
    if not updated.strip():
        return None, "blank_result"
    if len(updated.encode()) > MAX_SOURCE:
        return None, "oversize"
    return updated, "applied"


def parse_action(text, has_source, allow_edit=False):
    try:
        data = json.loads(text, object_pairs_hook=unique_fields if allow_edit else None)
        if not isinstance(data, dict) or data.keys() - {"source", "tools", "submit", "edit"}:
            return None
        edit = data.get("edit")
        if "edit" in data:
            if (not allow_edit or not has_source or "source" in data or not isinstance(edit, dict)
                    or set(edit) != {"old", "new"} or not all(isinstance(v, str) for v in edit.values())):
                return None
            for value in edit.values():
                value.encode()
        source = data.get("source")
        if "source" in data and (not isinstance(source, str) or not source.strip()
                                 or len(source.encode()) > MAX_SOURCE):
            return None
        calls, submit = data.get("tools", []), data.get("submit", False)
        if not isinstance(calls, list) or type(submit) is not bool or bool(calls) == submit:
            return None
        if submit and not (source or has_source):
            return None
        for call in calls:
            if (not isinstance(call, dict) or set(call) != {"name", "arguments"}
                    or not isinstance(call["name"], str) or not isinstance(call["arguments"], dict)):
                return None
        json.dumps(calls, ensure_ascii=False, allow_nan=False).encode()
        return source, calls, submit, edit
    except (ValueError, RecursionError):
        return None


def message(role, content):
    return dict(role=role, content=content)


def elapsed(start):
    return round((time.monotonic() - start) * 1000)


def repeated_calls(event, seen):
    if event["changed"]:
        seen.clear()
    errors = {(c["name"], c["error"]) for c in event["calls"] if c["error"]}
    repeated = seen & errors
    seen.update(errors)
    return repeated


def repeated_diagnostics(event, seen):
    return {(tool, code) for tool, code in repeated_calls(event, seen)
            if tool in TOOLS and re.fullmatch(r"E[0-9]{4}", code)}


def repair_hint(repeated):
    diagnostics = [f"{tool} {code}" for tool, code in sorted(repeated)]
    if diagnostics:
        return (
            f"job.dana is unchanged. The same source produced {', '.join(diagnostics)} again. "
            "Read the diagnostic above and correct the relevant line. Replace the entire file using "
            '{"source":"<complete revised program>","tools":[{"name":"check","arguments":{"file":"job.dana"}}]}. '
            "Calling a tool alone does not edit the file."
        )


@dataclass
class Stall:
    messages: list
    feedback: list
    calls: list
    repeated: set
    tools_left: int
    seconds_left: float


def prepare(root, task):
    (root / "workspace").mkdir()
    job = root / "workspace/job.dana"
    (root / "dana.policy").write_text(task.policy)
    (root / "schema.lock").write_text(task.lock)
    return job


def stdout_check(binary, root, deadline, required):
    result = mcp(binary, root, deadline, dict(name="explain", arguments=dict(file="job.dana")))
    if result["error"]:
        raise Stop("tool_unavailable")
    try:
        sinks = json.loads(result["text"])["sinks"]
        if not isinstance(sinks, list):
            raise ValueError
        count = sum(sink["kind"] == "stdout" for sink in sinks)
    except (ValueError, KeyError, TypeError):
        raise Stop("tool_unavailable") from None
    if count < required:
        return (f"The request requires {required} stdout sink(s). The current plan has {count}. "
                "Add the missing output(s) with a separate sink declaration for each, then check and test.")
    return None


def converse(binary, task, guide, agent, budget, root, trace, drafts, *, repeat_feedback=False,
             pause=False, resume=None, fresh=False, allow_edit=False, repair_prompt=None, batch_guidance=False,
             pause_on_parser=False, stdout_feedback=False):
    deadline = time.monotonic() + (resume.seconds_left if resume else budget.seconds)
    job = prepare(root, task)
    tools = mcp(binary, root, deadline)
    if sorted(t["name"] for t in tools) != sorted(TOOLS):
        raise Stop("tool_unavailable")
    context = dict(task=task.task_id, **author_request(task), policy=task.policy,
                   lock=task.lock, tools=tools, guide=guide)
    instructions = INSTRUCTIONS + ("\n" + BATCH_INSTRUCTIONS if batch_guidance else "")
    messages = [message("system", instructions)]
    tools_left = budget.tools
    if repair_prompt:
        allow_edit = True
        messages = [message("system", repair_prompt)]
        job.write_text(drafts[-1][1])
        check = dict(name="check", arguments=dict(file="job.dana"))
        context.update(current_source=drafts[-1][1], feedback=[mcp(binary, root, deadline, check)],
                       last_tools=["check"])
    elif resume:
        job.write_text(drafts[-1][1])
        tools_left = resume.tools_left
        if fresh:
            context.update(current_source=drafts[-1][1], feedback=resume.feedback,
                           last_tools=[c["name"] for c in trace[-1]["calls"]])
        else:
            messages = resume.messages.copy()
            if allow_edit:
                messages[0] = message("system", INSTRUCTIONS + "\n" + EDIT_OPTION)
            context = dict(feedback=resume.feedback)
    inspected = 0
    seen = set()
    for turn in range(len(trace) + 1, budget.turns + 1):
        context.update(turn=turn, max_turns=budget.turns, tools_left=tools_left)
        messages.append(message("user", json.dumps(context)))
        if len(json.dumps(messages)) > MAX_CONTEXT:
            return "context_limit"
        event = dict(turn=turn, calls=[], revision=len(drafts), changed=False)
        try:
            before = time.monotonic()
            reply = agent(messages, remaining(deadline))
            remaining(deadline)
            event["model_ms"] = elapsed(before)
            if not isinstance(reply, dict) or not isinstance(reply.get("text"), str):
                raise Stop("adapter_unavailable")
            if "queue_ms" in reply:
                if type(reply["queue_ms"]) is not int or not 0 <= reply["queue_ms"] <= event["model_ms"]:
                    raise Stop("adapter_unavailable")
                event["queue_ms"] = reply["queue_ms"]
            for key in ("input_tokens", "output_tokens", "cost_microusd"):
                value = reply.get(key)
                if value is not None and (type(value) is not int or value < 0):
                    raise Stop("adapter_unavailable")
                event[key] = value
            text = reply["text"]
            trace.append(event)
            if reply.get("finish_reason") == "length" and not text:
                event["finish_reason"] = "length"
                return "output_token_limit"
            if len(text.encode()) > MAX_REPLY:
                return "reply_limit"
            action = parse_action(text, bool(drafts), allow_edit)
        except (OSError, ValueError, subprocess.CalledProcessError, RecursionError):
            raise Stop("adapter_unavailable") from None
        messages.append(message("assistant", text))
        if action is None:
            event["error"] = "invalid_action"
            context = dict(error="Invalid action. Send one JSON object with tools or submit.")
            continue
        source, calls, submit, edit = action
        if len(calls) > tools_left:
            return "tool_limit"
        if repair_prompt and (source is not None or (edit and edit["old"] == drafts[-1][1])):
            event["edit"] = "whole_file"
            context = dict(error="File unchanged. Replace only a fragment with edit.")
            continue
        if edit is not None:
            source, event["edit"] = replace_fragment(drafts[-1][1], edit)
            if source is None:
                advice = "Use a unique exact fragment" + ("." if repair_prompt else " or supply the complete source.")
                context = dict(error=f"Edit rejected ({event['edit']}). File unchanged. {advice}")
                continue
        if source is not None and (not drafts or source != drafts[-1][1]):
            job.write_text(source)
            drafts.append((turn, source))
            event.update(revision=len(drafts), changed=True)
        if submit:
            return "submitted"
        feedback = []
        for call in calls:
            name = call["name"]
            before = time.monotonic()
            record = dict(name=name if name in TOOLS else "unauthorized", error="interrupted")
            event["calls"].append(record)
            if name not in TOOLS:
                result = dict(error="unauthorized", text="Use only the listed tools.")
            else:
                result = mcp(binary, root, deadline, call)
            record.update(error=result["error"], ms=elapsed(before))
            tools_left -= 1
            feedback.append(result)
            remaining(deadline)
        context = dict(feedback=feedback)
        if (stdout_feedback and task.min_stdout_sinks and len(drafts) > inspected and turn < budget.turns
                and any(c["name"] in ("check", "test") and not c["error"] for c in event["calls"])):
            hint = stdout_check(binary, root, deadline, task.min_stdout_sinks)
            inspected = len(drafts)
            event["stdout_check"] = "missing" if hint else "satisfied"
            if hint:
                context["destination_feedback"] = hint
        if pause_on_parser and drafts and turn < budget.turns and any(
                c["name"] in ("check", "test") and c["error"] == "E0002" for c in event["calls"]):
            return Stall(messages, feedback, calls, set(), tools_left, remaining(deadline))
        if (pause or repeat_feedback) and drafts and turn < budget.turns:
            repeated = repeated_diagnostics(event, seen)
            if pause and repeated:
                return Stall(messages, feedback, calls, repeated, tools_left, remaining(deadline))
            if repeat_feedback and tools_left and repeated:
                context["repair_hint"] = repair_hint(repeated)
                event["repair_hint"] = True
    return "turn_limit"


def classify(grade):
    if grade.passed and grade.outputs_ok is True:
        return "verified"
    if grade.note == "contract grader unavailable":
        return "grader_unavailable"
    if grade.note.startswith(("check: timeout", "format timeout", "test: timeout", "explain: timeout")):
        return "grader_unavailable"
    if not grade.check_ok:
        return "check"
    if not grade.format_idempotent:
        return "format"
    if not grade.test_ok:
        return "test"
    if not grade.ir_ok:
        return "plan"
    if grade.outputs_ok is None:
        return "grader_unavailable"
    if grade.note.startswith("outputs: execution failed"):
        return "execution"
    return "output_mismatch"


def run_session(binary, task, guide, agent, budget, trace, drafts, **options):
    start = time.monotonic()
    try:
        with tempfile.TemporaryDirectory() as workspace:
            status = converse(binary, task, guide, agent, budget, Path(workspace), trace, drafts, **options)
    except Stop as exc:
        status = str(exc)
    except subprocess.TimeoutExpired:
        status = "time_limit"
    except (OSError, subprocess.CalledProcessError, ValueError):
        status = "tool_unavailable"
    return status, elapsed(start)


def evaluate(binary, task, guide, agent, budget, *, repeat_feedback=False, batch_guidance=False,
             stdout_feedback=False):
    binary = Path(binary).resolve()
    trace, drafts = [], []
    status, author_ms = run_session(binary, task, guide, agent, budget, trace, drafts,
                                    repeat_feedback=repeat_feedback, batch_guidance=batch_guidance,
                                    stdout_feedback=stdout_feedback)
    return score(binary, task, status, author_ms, trace, drafts)


NAME_ERRORS = {
    "unknown column ": "unknown_column",
    "unknown left join key ": "unknown_left_key",
    "unknown right join key ": "unknown_right_key",
    "join column collision ": "join_collision",
    "unknown table reference ": "unknown_table",
    "unknown source ": "unknown_source",
    "unknown schema ": "unknown_schema",
    "unknown variable ": "unknown_variable",
    "unknown helper ": "unknown_helper",
    "undeclared tag ": "undeclared_tag",
    "tag '": "reserved_tag",
    "'untrusted' is not valid in allows list": "untrusted_in_allows",
    "duplicate annotation ": "duplicate_annotation",
    "duplicate tag ": "duplicate_tag",
    "duplicate field ": "duplicate_field",
    "duplicate raw header ": "duplicate_header",
    "unknown parameterized pipeline ": "unknown_pipeline",
    "'.ok'/'.bad' arm requires file source": "non_file_arm",
    "no quarantine arm on source": "no_quarantine_arm",
    "duplicate aggregate name ": "duplicate_aggregate",
    "duplicate top-level declaration ": "duplicate_declaration",
    "duplicate column ": "duplicate_column",
    "duplicate fake binding ": "duplicate_binding",
    "database source ": "database_arm",
    "file source ": "missing_file_arm",
    "fake_db requires db source": "fake_db_source",
    "fake_file requires file source": "fake_file_source",
}


def name_error(note):
    match = re.match(r"check: error\[E0101\]: T[0-9]+\.dana:[0-9]+:[0-9]+: ", note)
    if match:
        for prefix, label in NAME_ERRORS.items():
            if note.startswith(prefix, match.end()):
                return label
    return "other"


PUNCTUATION = {
    "(": "open_paren", ")": "close_paren", "{": "open_brace", "}": "close_brace",
    "[": "open_bracket", "]": "close_bracket", ":": "colon", ",": "comma", ".": "dot",
    "=": "assign", "==": "equality", "->": "arrow", "|>": "pipe", "|": "bar", "---": "separator",
    "?": "optional", "??": "coalesce", ";": "semicolon", '"': "quote",
}
PARSER_ERRORS = {
    **{f"expected '{symbol}'": label for symbol, label in PUNCTUATION.items()},
    **{f"expected '{word}'": word for word in ("allows", "as", "from", "table", "in", "else", "private")},
    "expected expression": "expression",
    "expected field name": "field_name",
    "expected identifier": "identifier",
    "expected parameter name": "parameter_name",
    "expected method name": "method_name",
    "expected pipeline verb": "pipeline_verb",
    "expected scalar type": "scalar_type",
    "expected top-level declaration": "declaration",
    "expected string literal": "string_literal",
    "expected confidentiality tag name": "tag_name",
    "expected schema/connection identifier": "schema_name",
    "table separator width does not match header width": "separator_width",
    "table row width does not match header width": "row_width",
    "test block must contain at least one assertion": "assertion",
}


def parser_error(note, source):
    match = re.match(r"check: error\[E0002\]: T[0-9]+\.dana:([0-9]+):([0-9]+): ", note)
    if not match:
        return dict(expected="other", found="other")
    message = note[match.end():].partition(" | ")[0]
    line, column = int(match[1]), int(match[2])
    lines = source.split("\n")
    found = "other"
    if 1 <= line <= len(lines) and lines[line - 1].isascii() and column > 0:
        rest = lines[line - 1][column - 1:]
        if not rest:
            found = "line_end"
        elif re.match("[A-Za-z_]", rest):
            found = "word"
        elif rest[0].isdigit():
            found = "number"
        else:
            found = next((PUNCTUATION[rest[:n]] for n in (3, 2, 1) if rest[:n] in PUNCTUATION), "other")
    return dict(expected=PARSER_ERRORS.get(message, "other"), found=found)


def score(binary, task, status, author_ms, trace, drafts):
    grades = {}
    revisions = []
    for turn, source in drafts:
        if source not in grades:
            try:
                grade = grade_source(binary, task, source)
                diagnostic = re.match(r"(?:check|test): error\[(E\d+)\]", grade.note)
                grades[source] = dict(result=classify(grade), diagnostic=diagnostic[1] if diagnostic else None)
                if diagnostic and diagnostic[1] == "E0101":
                    grades[source]["name_error"] = name_error(grade.note)
                if diagnostic and diagnostic[1] == "E0002":
                    grades[source]["parser_error"] = parser_error(grade.note, source)
                if grade.stdout_difference:
                    grades[source]["stdout_difference"] = grade.stdout_difference
                if grade.plan_failures:
                    grades[source]["plan_failures"] = list(grade.plan_failures)
            except (OSError, ValueError, subprocess.SubprocessError):
                grades[source] = dict(result="grader_unavailable", diagnostic=None)
        revisions.append(dict(turn=turn, **grades[source]))
    verified = [r["turn"] for r in revisions if r["result"] == "verified"]
    if status == "submitted":
        status = revisions[-1]["result"]
    return dict(task=task.task_id, status=status, turns=len(trace), author_ms=author_ms,
                first_verified_turn=min(verified, default=None), revisions=revisions, trace=trace)
