from collections import Counter
from dataclasses import dataclass
import re


TYPES = {"Int", "Decimal", "Float", "Bool", "Text", "Bytes", "Date", "Timestamp", "Duration"}
FAILURES = {"contract_destination", "contract_columns", "contract_types"}


@dataclass(frozen=True)
class Output:
    role: str
    columns: tuple[tuple[str, str], ...]
    row_order: str
    private_file: str = ""

    def __post_init__(self):
        names = [name for name, _ in self.columns]
        if (not self.role.strip() or not self.row_order.strip() or not names or len(names) != len(set(names))
                or any(not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", name) or ty.removesuffix("?") not in TYPES
                       for name, ty in self.columns)):
            raise ValueError("Expected named, ordered Dana output columns and a row order")
        if self.private_file and not re.fullmatch(r"reports/[A-Za-z0-9_-]+\.(parquet|jsonl)", self.private_file):
            raise ValueError("Expected a private synthetic report path")

    def as_record(self):
        destination = (dict(kind="file", path=self.private_file, private=True)
                       if self.private_file else dict(kind="stdout"))
        return dict(role=self.role, destination=destination, row_order=self.row_order,
                    columns=[dict(name=name, type=ty) for name, ty in self.columns])

    def prose(self):
        destination = f'private file "{self.private_file}"' if self.private_file else "stdout"
        fields = ", ".join(f"{name} ({ty})" for name, ty in self.columns)
        return f" Send {self.role} to {destination} with columns {fields} in that order. Row order is {self.row_order}."


def author_request(task):
    if not task.outputs:
        return dict(request=task.prompt)
    request = task.prompt + " Match each output exactly, including column order and optional types."
    if task.structured:
        return dict(request=request, output_contract=[o.as_record() for o in task.outputs])
    return dict(request=request + "".join(o.prose() for o in task.outputs))


def plan_failure(outputs, explanation):
    expected = [(o.private_file, o.columns) for o in outputs]
    steps = {step["step"]: step["fields"] for step in explanation["plan"]}
    actual = []
    for sink in explanation["sinks"]:
        if sink["kind"] == "stdout":
            path = ""
        elif sink["kind"] == "file" and sink["private"] is True:
            path = sink["target"]
        else:
            return "contract_destination"
        fields = steps[sink["plan"]]
        actual.append((path, tuple((f["name"], f["type"]) for f in fields)))
    if Counter(path for path, _ in actual) != Counter(path for path, _ in expected):
        return "contract_destination"

    def names(entries):
        return Counter((path, tuple(name for name, _ in cols)) for path, cols in entries)

    if names(actual) != names(expected):
        return "contract_columns"
    if Counter(actual) != Counter(expected):
        return "contract_types"
    return None
