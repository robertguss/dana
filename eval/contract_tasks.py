from dataclasses import replace

from heldout_tasks import Input, assignment
from output_contract import Output


REJECTED = Output("rejections", (("line", "Int"), ("column", "Text"), ("error_kind", "Text")), "source line ascending")


def case(task_id, title, inputs, request, requirements, flow, example, mutation, output, *, rejects=False):
    task, wrong = assignment(task_id, title, inputs, request, requirements, flow, example, mutation,
                             report=output.private_file.removeprefix("reports/"), rejects=rejects)
    outputs = (output, REJECTED) if rejects else (output,)
    return replace(task, outputs=outputs), wrong


CASES = (
    case(
        "T25", "Next maintenance visit",
        [Input("work", "visits.csv", "machine: Int, visited: Date, hours: Int",
               ('4|Date("2026-03-01")|5', '4|Date("2026-03-08")|1'))],
        "Use a lead window to append the next visit date for each machine in ascending visit date "
        "order. Keep ties stable. Include the original columns.",
        ("window(",),
        "work.ok |> window(partition_by: [.machine], order_by: [asc(.visited)], next_visit: lead(.visited))",
        ("machine|visited|hours|next_visit", '4|Date("2026-03-01")|5|Date("2026-03-08")',
         '4|Date("2026-03-08")|1|none'),
        ("partition_by: [.machine], ", ""),
        Output("visits", (("machine", "Int"), ("visited", "Date"), ("hours", "Int"), ("next_visit", "Date?")),
               "original input order"),
    ),
    case(
        "T26", "Cold storage excursions",
        [Input("coolers", "coolers.csv", "zone: Text, reading: Int?", ('"Q"|2', '"Q"|12'))],
        "Summarize by zone. Compute the minimum present reading and count readings strictly above "
        "eight using count_if. Ignore missing readings in both calculations.",
        ("summarize(",),
        "coolers.ok |> group_by(.zone) |> summarize(lowest: min(.reading), hot: count_if((.reading ?? 0) > 8))",
        ("zone|lowest|hot", '"Q"|2|1'), ("> 8", ">= 8"),
        Output("zones", (("zone", "Text"), ("lowest", "Int?"), ("hot", "Int")), "first appearance of each zone"),
    ),
    case(
        "T27", "Returnable containers",
        [Input("dispatch", "dispatch.csv", "route: Int, crate: Int, issued: Int", ("3|6|7", "2|4|1")),
         Input("deposits", "fees.csv", "crate: Int, fee: Int", ("6|2",), key="crate")],
        "Use an inner many-to-one join on crate to find deposits for matching dispatch rows. "
        "Calculate each dispatch deposit as issued times fee. Keep repeated dispatches.",
        ("join(", "derive(", "sort("),
        "dispatch.ok |> join_many_to_one(deposits.ok, on: .crate) |> derive(deposit: .issued * .fee) "
        "|> select(.route, .deposit) |> sort(desc(.deposit), asc(.route))",
        ("route|deposit", "3|14"), ("asc(.route)", "desc(.route)"),
        Output("dispatch deposits", (("route", "Int"), ("deposit", "Int")), "deposit descending then route ascending"),
    ),
    case(
        "T28", "Parcel weight check",
        [Input("parcels", "weights.csv", "barcode: Text, grams: Int where .grams > 0, tare: Int?",
               ('"A"|20|5', '"C"|-1|none'))],
        "For accepted parcels, trim and uppercase the barcode. Compute the net weight by subtracting "
        "tare from grams, using zero when tare is missing.",
        ("derive(",),
        "parcels.ok |> derive(code: .barcode.trim.upper, net_grams: .grams - (.tare ?? 0)) "
        "|> select(.code, .net_grams)",
        ("code|net_grams", '"A"|15'), ("grams > 0", "grams >= 0"),
        Output("accepted parcels", (("code", "Text"), ("net_grams", "Int")), "input order"), rejects=True,
    ),
    case(
        "T29", "Heat standings",
        [Input("racers", "times.csv", "runner: Int [pii], heat: Int, elapsed: Int",
               ("8|2|44", "4|2|55"))],
        "Rank each runner within their heat by ascending elapsed time using a rank window. Equal "
        "times share the first position of the tie. Omit elapsed time from the report.",
        ("window(", "sort("),
        "racers.ok |> window(partition_by: [.heat], order_by: [asc(.elapsed)], place: rank()) "
        "|> select(.heat, .runner, .place) |> sort(asc(.heat), asc(.place), asc(.runner))",
        ("heat|runner|place", "2|8|1", "2|4|2"), ("rank()", "row_number()"),
        Output("standings", (("heat", "Int"), ("runner", "Int"), ("place", "Int")),
               "heat, place, then runner, all ascending", "reports/standings.parquet"),
    ),
    case(
        "T30", "Stockroom transfers",
        [Input("moves", "moves.csv", "origin: Text, depot: Text, boxes: Int where .boxes >= 0",
               ('"X"|"Y"|3', '"X"|"Y"|-1'))],
        "Exclude self-transfers among accepted records. For each origin and depot pair compute "
        "both the shipment count and total boxes. Include zero-box shipments.",
        ("where(", "summarize(", "sort("),
        "moves.ok |> where(.origin != .depot) |> group_by(.depot, .origin) "
        "|> summarize(shipments: count(), boxes_sent: sum(.boxes)) |> sort(asc(.depot), asc(.origin))",
        ("depot|origin|shipments|boxes_sent", '"Y"|"X"|1|3'), ("boxes >= 0", "boxes > 0"),
        Output("transfer totals", (("depot", "Text"), ("origin", "Text"), ("shipments", "Int"),
                                   ("boxes_sent", "Int")), "depot ascending then origin ascending"), rejects=True,
    ),
    case(
        "T31", "Cross-list catalog",
        [Input("local", "local.csv", "section: Int, label: Text, priority: Int", ('2|"Sky"|4',)),
         Input("remote", "remote.csv", "section: Int, label: Text, priority: Int", ('2|"Air"|2',))],
        "Union local then remote. Keep the highest priority row per section, preferring the first "
        "occurrence on ties. Trim the winning label and omit priority.",
        ("union(", "dedupe_by(", "sort("),
        "local.ok |> union(remote.ok) |> sort(desc(.priority)) |> dedupe_by(.section) "
        "|> derive(title: .label.trim) |> select(.section, .title) |> sort(asc(.section))",
        ("section|title", '2|"Sky"'), (".label.trim", ".label"),
        Output("catalog", (("section", "Int"), ("title", "Text")), "section ascending"),
    ),
    case(
        "T32", "Outstanding leave",
        [Input("balances", "leave.csv", "worker: Int [pii], earned: Int, used: Int, carried: Int?",
               ("4|6|3|2", "8|1|2|none"))],
        "Compute remaining days as earned plus carried minus used. Missing carried means zero. "
        "Keep nonnegative balances, replacing the input measures with the balance.",
        ("derive(", "where(", "sort("),
        "balances.ok |> derive(days_left: .earned + (.carried ?? 0) - .used) |> where(.days_left >= 0) "
        "|> select(.worker, .days_left) |> sort(asc(.worker))",
        ("worker|days_left", "4|5"), ("days_left >= 0", "days_left > 0"),
        Output("balances", (("worker", "Int"), ("days_left", "Int")), "worker ascending", "reports/leave.jsonl"),
    ),
)
