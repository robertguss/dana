from dataclasses import dataclass

from phase5_task_model import EvalTask


@dataclass(frozen=True)
class Input:
    name: str
    path: str
    fields: str
    rows: tuple[str, ...]
    key: str = ""
    db: bool = False


def table(header, rows):
    separator = "|".join("---" for _ in header.split("|"))
    return "table {\n" + "".join(f"    |{line}|\n" for line in (header, separator, *rows)) + "  }"


TYPES = {"Int": "bigint", "Text": "text", "Date": "date", "Decimal": "numeric"}


def assignment(task_id, title, inputs, request, requirements, flow, expected, mutation,
               *, report="", rejects=False):
    policy = ""
    lock = "database Campus postgres\n" if any(i.db for i in inputs) else ""
    program = ""
    prompt = "Write a complete Dana v2 job. "
    tests = ""
    plan = []
    for data in inputs:
        name = data.name
        path = f'"{data.path}"'
        address = f"db(Campus, {path})" if data.db else f"file({path})"
        plan.append(address)
        fields = data.fields.split(", ")
        tags = "[pii]" if "[pii]" in data.fields else "[]"
        resource = "db Campus" if data.db else "file"
        policy += f"allow read {resource} {path} {tags}\n"
        kind = "table" if data.db else "file"
        lock += f"{kind} {path} {{\n  row {tags}\n  order {tags}\n"
        names = []
        for field in fields:
            column, ty, *_ = field.split()
            names.append(column.rstrip(":"))
            db_type = TYPES[ty.rstrip("?")] + ("?" if ty.endswith("?") else "")
            label = "[pii]" if "[pii]" in field else "[trusted]" if ty.startswith("Text") else "[]"
            lock += f"  {column} {db_type} {label}\n"
        if data.key:
            fields.append(f"key(.{data.key})")
            lock += f"  {fields[-1]}\n"
        lock += "}\n"
        schema = name.capitalize() + "Row"
        prompt += f"Read {address} ({', '.join(fields)}). "
        program += f"schema {schema} {{\n" + "".join(f"  {f}\n" for f in fields) + "}\n"
        program += f"source {name} = {address} as {schema}\n"
        fake = "fake_db" if data.db else "fake_file"
        tests += f"  {fake}({name}, {table('|'.join(names), data.rows)})\n"
    prompt += request
    program += f"pipeline result = {flow}\n"
    if report:
        path = f'"reports/{report}"'
        policy += f"allow write file {path} [pii]\nallow export file {path} [pii]\n"
        prompt += f" Write to private file {path} with allows [pii]."
        program += f"sink out = file({path}, private: true, allows: [pii]) from result\n"
        plan.append(f"file({path}, private=true")
    else:
        prompt += " Emit to stdout."
        program += "sink out = stdout from result\n"
    if rejects:
        prompt += " Also emit rejected rows to a second stdout with line, column, error_kind in that order."
        program += f"sink rejected = stdout from {inputs[0].name}.bad |> select(.line, .column, .error_kind)\n"
        plan.append(", Bad)")
    prompt += " Include an offline test asserting the result table."
    program += f'test "example" {{\n{tests}  assert table(result) == {table(expected[0], expected[1:])}\n}}\n'
    task = EvalTask(task_id, title, prompt, policy, lock, (*plan, *requirements), program,
                    0 if report else 1 + int(rejects))
    before, after = mutation
    if program.count(before) != 1:
        raise ValueError(task_id)
    return task, program.replace(before, after)


CASES = (
    assignment(
        "T13", "Reorder shortages",
        [Input("stock", "stock.csv", "sku: Text, target: Int, ready: Int, incoming: Int?",
               ('"bolt"|12|5|2', '"nut"|2|3|none'))],
        "Derive shortage as target minus ready minus incoming (missing means zero). Keep positive "
        "shortages only. Output sku, shortage ordered by decreasing shortage then increasing sku.",
        ("derive(", "where(", "sort("),
        "stock.ok |> derive(shortage: .target - .ready - (.incoming ?? 0)) |> where(.shortage > 0) "
        "|> select(.sku, .shortage) |> sort(desc(.shortage), asc(.sku))",
        ("sku|shortage", '"bolt"|5'), ("?? 0", "?? 1"),
    ),
    assignment(
        "T14", "Latest station readings",
        [Input("observations", "meters.csv", "station: Text, revision: Int, reading: Decimal?",
               ('"A"|1|1.25', '"A"|2|none'))],
        "Sort by descending revision, deduplicate by station keeping the latest row even if missing "
        "a reading. Break revision ties by first input row. Return all fields in station ascending order.",
        ("sort(", "dedupe_by("),
        "observations.ok |> sort(desc(.revision)) |> dedupe_by(.station) |> sort(asc(.station))",
        ("station|revision|reading", '"A"|2|none'), ("asc(.station)", "desc(.station)"),
    ),
    assignment(
        "T15", "Unsettled charges",
        [Input("charges", "charges.csv", "account: Int [pii], bill: Int, amount: Decimal",
               ("1|5|2.50", "2|8|3.25")),
         Input("settled", "settled.csv", "account: Int [pii], bill: Int", ("2|8",))],
        "Use an anti join on account and bill to keep charges without a settlement. Summarize "
        "by account as due (sum of amount). Sort ascending by account. Output account, due.",
        ("join(Anti", "summarize(", "sort("),
        "charges.ok |> anti_join(settled.ok, on: .account, .bill) |> group_by(.account) "
        "|> summarize(due: sum(.amount)) |> sort(asc(.account))",
        ("account|due", "1|2.50"), ("on: .account, .bill", "on: .bill"), report="due.parquet",
    ),
    assignment(
        "T16", "Daily temperature pairs",
        [Input("samples", "samples.csv", "site: Text, low: Int?, high: Int?", ('"A"|2|9',))],
        "Use pivot_longer to emit site, metric, value. Emit low then high for each site in input "
        "order, including missing values. Metric is the original field name.",
        ("pivot_longer(",),
        "samples.ok |> pivot_longer([.low, .high], names: metric, values: value)",
        ("site|metric|value", '"A"|"low"|2', '"A"|"high"|9'),
        ("samples.ok", "samples.ok |> sort(asc(.site))"),
    ),
    assignment(
        "T17", "Prior inspection dates",
        [Input("visits", "checks.csv", "unit: Int, day: Date, score: Int",
               ('1|Date("2024-01-01")|5', '1|Date("2024-01-03")|2'))],
        "Use a window with lag of day per unit in ascending day order, stable on ties. Append "
        "previous (optional date) to all original columns. Return rows in original file order.",
        ("window(",),
        "visits.ok |> window(partition_by: [.unit], order_by: [asc(.day)], previous: lag(.day))",
        ("unit|day|score|previous", '1|Date("2024-01-01")|5|none',
         '1|Date("2024-01-03")|2|Date("2024-01-01")'), ("partition_by: [.unit], ", ""),
    ),
    assignment(
        "T18", "Restocking lookup",
        [Input("items", "orders.csv", "item: Int, qty: Int", ("8|3", "9|5")),
         Input("packs", "packs.csv", "item: Int, size: Int", ("8|4",), key="item")],
        "Use a left many-to-one join on item. Output item, qty, units in order of orders. "
        "Units is qty times pack size. Use size 1 if the lookup has no match.",
        ("join(", "derive("),
        "items.ok |> left_join_many_to_one(packs.ok, on: .item) |> derive(units: .qty * (.size ?? 1)) "
        "|> select(.item, .qty, .units)",
        ("item|qty|units", "8|3|12", "9|5|5"), ("items.ok", "items.ok |> dedupe_by(.item)"),
    ),
    assignment(
        "T19", "Late deliveries",
        [Input("shipments", "shipments.csv", "parcel: Int, due: Date, delivered: Date?",
               ('2|Date("2025-01-02")|Date("2025-01-05")', '1|Date("2025-01-01")|none'))],
        "Compute days_late as delivered minus due in days with absent differences defaulting to "
        "zero. Keep only positive delays. Output parcel, days_late in file order.",
        ("derive(", "where("),
        "shipments.ok |> derive(days_late: (.delivered - .due) ?? 0) |> where(.days_late > 0) "
        "|> select(.parcel, .days_late)",
        ("parcel|days_late", "2|3"), ("days_late > 0", "days_late > 1"),
    ),
    assignment(
        "T20", "Application priority",
        [Input("requests", "requests.csv", "applicant: Int [pii], points: Int, bonus: Int?",
               ("7|4|3", "9|5|none"))],
        "Derive total as points plus bonus, default absent bonus to zero. Sort by total "
        "descending then applicant ascending. Limit to three rows. Output applicant, total.",
        ("derive(", "sort(", "limit("),
        "requests.ok |> derive(total: .points + (.bonus ?? 0)) |> sort(desc(.total), asc(.applicant)) "
        "|> limit(3) |> select(.applicant, .total)",
        ("applicant|total", "7|7", "9|5"), ("asc(.applicant)", "desc(.applicant)"), report="top.jsonl",
    ),
    assignment(
        "T21", "Batch yield audit",
        [Input("batches", "yield.csv", "lot: Text, units: Int where .units >= 0, waste: Int",
               ('"AB"|8|3', '"ZZ"|-1|0'))],
        "For accepted batches derive usable as units minus waste. Output lot, usable in input order.",
        ("derive(", "select("),
        "batches.ok |> derive(usable: .units - .waste) |> select(.lot, .usable)",
        ("lot|usable", '"AB"|5'), ("units >= 0", "units > 0"), rejects=True,
    ),
    assignment(
        "T22", "Retained course attempts",
        [Input("attempts", "attempts", "student: Int [pii], course: Int, score: Int",
               ("2|4|55", "2|5|66"), db=True),
         Input("active", "active.csv", "course: Int", ("4",))],
        "Use a semi join to retain attempts for active courses. Group by student and compute "
        "attempt_count (row count) and best (maximum score). Output student, attempt_count, "
        "best sorted by student ascending.",
        ("join(Semi", "summarize(", "sort("),
        "attempts |> semi_join(active.ok, on: .course) |> group_by(.student) "
        "|> summarize(attempt_count: count(), best: max(.score)) |> sort(asc(.student))",
        ("student|attempt_count|best", "2|1|55"), ("max(.score)", "min(.score)"), report="best.parquet",
    ),
    assignment(
        "T23", "Support queue statistics",
        [Input("tickets", "tickets.csv", "team: Text, minutes: Int?, agent: Int",
               ('"S"|10|1', '"S"|20|2'))],
        "Group by team. Compute staff as distinct agent count, typical as median of present "
        "minutes, and total as row count including missing durations. Return team, staff, "
        "typical, total in first team appearance order.",
        ("summarize(",),
        "tickets.ok |> group_by(.team) |> summarize(staff: count_distinct(.agent), "
        "typical: median(.minutes), total: count())",
        ("team|staff|typical|total", '"S"|2|15.0|2'), ("median(.minutes)", "mean(.minutes)"),
    ),
    assignment(
        "T24", "Malformed part codes",
        [Input("parts", "parts.csv", "batch: Int, code: Text, qty: Int", ('1|"A:42"|6', '2|"B:X"|9'))],
        "Split code on colon and parse the second segment with try_parse_int. Use -1 on missing "
        "or failed parse. Keep nonnegative part numbers. Output batch, part, qty in file order.",
        ("derive(", "where("),
        'parts.ok |> derive(part: try_parse_int(.code.split(":", 1)) ?? -1) '
        "|> where(.part >= 0) |> select(.batch, .part, .qty)",
        ("batch|part|qty", "1|42|6"), ("part >= 0", "part > 0"),
    ),
)
