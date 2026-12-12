EDITS = {
    "T01": (".amount >= 0.00", ".amount > 0.00"),
    "T02": (".net > 0.00", ".net >= 0.00"),
    "T03": ("asc(.program)", "desc(.program)"),
    "T04": ("row_number()", "rank()"),
    "T05": ('contains("@")', 'contains(".")'),
    "T06": (".credits >= 3", ".credits >= 2"),
    "T07": ("dedupe_by(.id)", "sort(desc(.kind)) |> dedupe_by(.id)"),
    "T08": ("count_distinct(.person)", "count()"),
    "T09": ("from masked", "from masked |> derive(comment: .comment.trim)"),
    "T10": (".q1 ?? 0.00", ".q1 ?? 1.00"),
    "T11": (".qty > 0", ".qty != 0"),
    "T12": ("bucket(.age, 10)", "bucket(.age, 20)"),
}


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"mutation no longer matches exactly once: {before}")
    return source.replace(before, after)


def wrong_answers(tasks):
    for task in tasks:
        program, tests = task.reference_solution.split('test "', 1)
        yield task, replace_once(program, *EDITS[task.task_id]) + 'test "' + tests
    expenses = tasks[0]
    maximum = replace_once(expenses.reference_solution, "sum(.amount)", "max(.amount)")
    yield expenses, replace_once(maximum, '| "Travel" | 2.00 |', '| "Travel" | 1.25 |')
    quarters = tasks[9]
    difference = replace_once(quarters.reference_solution, ") + (.q2", ") - (.q2")
    yield quarters, replace_once(difference, "| 30.00 |", "| -10.00 |")
