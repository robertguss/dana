import dataclasses
from typing import Tuple

from output_contract import Output


@dataclasses.dataclass(frozen=True)
class EvalTask:
    task_id: str
    title: str
    prompt: str
    policy: str
    lock: str
    required_explain_substrings: Tuple[str, ...]
    reference_solution: str
    min_stdout_sinks: int = 0
    outputs: tuple[Output, ...] = ()
    structured: bool = True


@dataclasses.dataclass
class GradeResult:
    task_id: str
    check_ok: bool
    format_idempotent: bool
    test_ok: bool
    ir_ok: bool
    passed: bool
    note: str
    outputs_ok: bool | None = None
    plan_failures: Tuple[str, ...] = ()
    stdout_difference: str | None = None
