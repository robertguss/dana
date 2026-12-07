from typing import Tuple

from phase5_task_model import EvalTask


TASKS_B: Tuple[EvalTask, ...] = (
    EvalTask(
        task_id="T07",
        title="Unauthenticated HTTPS link_header pagination",
        prompt=(
            "Write a complete Dana v2 program reading unauthenticated HTTPS source host \"api.events.example\", "
            "path \"/v1/events\" using paginate: link_header(items: \"items\", max_pages: 10) into schema Event "
            "(id: Int, kind: Text). Deduplicate by .id using dedupe_by(.id), output to stdout, and include a "
            "2-page offline test using fake_https where each page wraps its JSON body in {\"body\": ..., \"link\": ...} "
            "with a valid RFC 8288 next link using query key \"cursor\" on page 1 and null on page 2."
        ),
        policy='allow https "api.events.example" "/v1/events" none query_keys ["cursor"] []\n',
        lock=(
            'https "api.events.example" "/v1/events" {\n'
            "  row []\n"
            "  order []\n"
            "  id: bigint []\n"
            "  kind: text [trusted]\n"
            "}\n"
        ),
        required_explain_substrings=(
            'https("api.events.example", "/v1/events", auth=none)',
            "dedupe_by(",
        ),
        min_stdout_sinks=1,
        reference_solution=(
            "schema Event {\n"
            "  id: Int\n"
            "  kind: Text\n"
            "}\n"
            "source events = https(\n"
            '  host: "api.events.example",\n'
            '  path: "/v1/events",\n'
            '  paginate: link_header(items: "items", max_pages: 10)\n'
            ") as Event\n"
            "pipeline unique_events = events.ok |> dedupe_by(.id)\n"
            "sink out = stdout from unique_events\n"
            'test "two link pages" {\n'
            "  fake_https(events,\n"
            '    "{\\"body\\":{\\"items\\":[{\\"id\\":1,\\"kind\\":\\"open\\"}]},\\"link\\":\\"<https://api.events.example/v1/events?cursor=p2>; rel=\\\\\\"next\\\\\\"\\"}",\n'
            '    "{\\"body\\":{\\"items\\":[{\\"id\\":1,\\"kind\\":\\"dup\\"},{\\"id\\":2,\\"kind\\":\\"close\\"}]},\\"link\\":null}"\n'
            "  )\n"
            "  assert table(unique_events) == table {\n"
            "    | id | kind |\n"
            "    | --- | --- |\n"
            '    | 1 | "open" |\n'
            '    | 2 | "close" |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T08",
        title="Month coarsening and small-group suppression",
        prompt=(
            "Write a complete Dana v2 program reading \"visits.jsonl\" into schema Visit "
            "(person: Int [pii], day: Date [health]). Derive month: coarsen(.day), group by .month, "
            "summarize people: count_distinct(.person), apply suppress_small_groups(min: 5, distinct_by: .person), "
            "and write to private Parquet sink \"reports/monthly_visits.parquet\" with allows [pii, health]. "
            "Include an offline test with 5 distinct people in 2026-01 and two smaller months (2026-02 and 2026-03 "
            "with 1 person each) verifying only 2026-01-01 survives."
        ),
        policy=(
            "min_group_size 5\n"
            'allow read file "visits.jsonl" [pii, health]\n'
            'allow write file "reports/monthly_visits.parquet" [pii, health]\n'
            'allow export file "reports/monthly_visits.parquet" [pii, health]\n'
        ),
        lock=(
            'file "visits.jsonl" {\n'
            "  row [health, pii]\n"
            "  order [health, pii]\n"
            "  person: bigint [pii, person_id]\n"
            "  day: date [health]\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("visits.jsonl")',
            "derive(",
            "summarize(",
            "suppress_small_groups(",
            "min=5, distinct_by=person",
            'file("reports/monthly_visits.parquet", private=true',
        ),
        reference_solution=(
            "schema Visit {\n"
            "  person: Int [pii]\n"
            "  day: Date [health]\n"
            "}\n"
            'source visits = file("visits.jsonl") as Visit\n'
            "pipeline monthly = visits.ok |> derive(month: coarsen(.day)) |> group_by(.month) |> summarize(people: count_distinct(.person)) |> suppress_small_groups(min: 5, distinct_by: .person)\n"
            'sink out = file("reports/monthly_visits.parquet", private: true, allows: [pii, health]) from monthly\n'
            'test "drop small months" {\n'
            "  fake_file(visits, table {\n"
            "    | person | day |\n"
            "    | --- | --- |\n"
            '    | 1 | Date("2026-01-05") |\n'
            '    | 2 | Date("2026-01-06") |\n'
            '    | 3 | Date("2026-01-07") |\n'
            '    | 4 | Date("2026-01-08") |\n'
            '    | 5 | Date("2026-01-09") |\n'
            '    | 6 | Date("2026-02-02") |\n'
            '    | 7 | Date("2026-03-03") |\n'
            "  })\n"
            "  assert table(monthly) == table {\n"
            "    | month | people |\n"
            "    | --- | --- |\n"
            '    | Date("2026-01-01") | 5 |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T09",
        title="Pseudonymization and formula-sanitized private CSV sink",
        prompt=(
            "Write a complete Dana v2 program reading \"notes.jsonl\" into schema Note "
            "(person_id: Int [pii], comment: Text [ferpa, untrusted], key(.person_id)). "
            "Build pipeline masked = notes.ok |> pseudonymize(.person_id, key: secret(\"pseudo_key\"), version: 1) "
            "and write masked to private CSV sink \"reports/notes.csv\" with sanitize_formulas: true and allows [pii, ferpa]. "
            "Also define pipeline row_count = masked |> summarize(n: count()) and write an offline test with "
            "fake_secret(\"pseudo_key\", ...) (at least 32 bytes) and fake_file asserting table(row_count)."
        ),
        policy=(
            'allow read file "notes.jsonl" [pii, ferpa]\n'
            'allow secret "pseudo_key"\n'
            'allow write file "reports/notes.csv" [pii, ferpa]\n'
            'allow export file "reports/notes.csv" [pii, ferpa]\n'
        ),
        lock=(
            'file "notes.jsonl" {\n'
            "  row [ferpa, pii]\n"
            "  order [ferpa, pii]\n"
            "  person_id: bigint [pii, person_id]\n"
            "  comment: text [ferpa, untrusted]\n"
            "  key(.person_id)\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("notes.jsonl")',
            "pseudonymize(",
            "key=pseudo_key, v=1",
            "summarize(",
            'file("reports/notes.csv", private=true, sanitize_formulas=true',
        ),
        reference_solution=(
            "schema Note {\n"
            "  person_id: Int [pii]\n"
            "  comment: Text [ferpa, untrusted]\n"
            "  key(.person_id)\n"
            "}\n"
            'source notes = file("notes.jsonl") as Note\n'
            'pipeline masked = notes.ok |> pseudonymize(.person_id, key: secret("pseudo_key"), version: 1)\n'
            "pipeline row_count = masked |> summarize(n: count())\n"
            'sink out = file("reports/notes.csv", private: true, sanitize_formulas: true, allows: [pii, ferpa]) from masked\n'
            'test "pseudonymize count" {\n'
            '  fake_secret("pseudo_key", "0123456789abcdef0123456789abcdef")\n'
            "  fake_file(notes, table {\n"
            "    | person_id | comment |\n"
            "    | --- | --- |\n"
            '    | 1 | "=SUM(A1:A2)" |\n'
            '    | 2 | "ok" |\n'
            "  })\n"
            "  assert table(row_count) == table {\n"
            "    | n |\n"
            "    | --- |\n"
            "    | 2 |\n"
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T10",
        title="Pivot wider with optional cell default",
        prompt=(
            "Write a complete Dana v2 program reading \"quarters.csv\" with schema Metric "
            "(dept: Text, quarter: Text, revenue: Decimal). Pivot wider with names: .quarter, values: .revenue, "
            "columns: [q1, q2], then derive total: (.q1 ?? 0.00) + (.q2 ?? 0.00). Output to stdout and include "
            "an offline test where one department has both q1 and q2 and another has only q1."
        ),
        policy='allow read file "quarters.csv" []\n',
        lock=(
            'file "quarters.csv" {\n'
            "  row []\n"
            "  order []\n"
            "  dept: text [trusted]\n"
            "  quarter: text [trusted]\n"
            "  revenue: numeric []\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("quarters.csv")',
            "pivot_wider(",
            "[q1,q2]",
            "derive(",
        ),
        min_stdout_sinks=1,
        reference_solution=(
            "schema Metric {\n"
            "  dept: Text\n"
            "  quarter: Text\n"
            "  revenue: Decimal\n"
            "}\n"
            'source raw = file("quarters.csv") as Metric\n'
            "pipeline wide = raw.ok |> pivot_wider(names: .quarter, values: .revenue, columns: [q1, q2]) |> derive(total: (.q1 ?? 0.00) + (.q2 ?? 0.00))\n"
            "sink out = stdout from wide\n"
            'test "pivot quarters" {\n'
            "  fake_file(raw, table {\n"
            "    | dept | quarter | revenue |\n"
            "    | --- | --- | --- |\n"
            '    | "Eng" | "q1" | 10.00 |\n'
            '    | "Eng" | "q2" | 20.00 |\n'
            '    | "Ops" | "q1" | 5.00 |\n'
            "  })\n"
            "  assert table(wide) == table {\n"
            "    | dept | q1 | q2 | total |\n"
            "    | --- | --- | --- | --- |\n"
            '    | "Eng" | 10.00 | 20.00 | 30.00 |\n'
            '    | "Ops" | 5.00 | none | 5.00 |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T11",
        title="Parameterized pipeline, union, distinct, and sort",
        prompt=(
            "Write a complete Dana v2 program reading two CSV files \"north.csv\" and \"south.csv\" "
            "using shared schema Item (name: Text, qty: Int). Define a parameterized pipeline "
            "clean(t: Table(Item)) that derives name: .name.trim and keeps rows where .qty > 0. "
            "Apply clean to north.ok and south.ok, union them, apply distinct, sort ascending by .name and .qty, "
            "and emit to stdout. Include an offline test verifying trimming, filtering, union, and deduplication."
        ),
        policy=(
            'allow read file "north.csv" []\n'
            'allow read file "south.csv" []\n'
        ),
        lock=(
            'file "north.csv" {\n'
            "  row []\n"
            "  order []\n"
            "  name: text [trusted]\n"
            "  qty: bigint []\n"
            "}\n"
            'file "south.csv" {\n'
            "  row []\n"
            "  order []\n"
            "  name: text [trusted]\n"
            "  qty: bigint []\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("north.csv")',
            'file("south.csv")',
            "derive(",
            "where(",
            "union(",
            "distinct(",
            "sort(",
        ),
        min_stdout_sinks=1,
        reference_solution=(
            "schema Item {\n"
            "  name: Text\n"
            "  qty: Int\n"
            "}\n"
            'source north = file("north.csv") as Item\n'
            'source south = file("south.csv") as Item\n'
            "pipeline clean(t: Table(Item)) = t |> derive(name: .name.trim) |> where(.qty > 0)\n"
            "pipeline n_clean = clean(north.ok)\n"
            "pipeline s_clean = clean(south.ok)\n"
            "pipeline combined = n_clean |> union(s_clean) |> distinct |> sort(asc(.name), asc(.qty))\n"
            "sink out = stdout from combined\n"
            'test "union and distinct" {\n'
            "  fake_file(north, table {\n"
            "    | name | qty |\n"
            "    | --- | --- |\n"
            '    | " Pen " | 2 |\n'
            '    | "Zero" | 0 |\n'
            "  })\n"
            "  fake_file(south, table {\n"
            "    | name | qty |\n"
            "    | --- | --- |\n"
            '    | "Pen" | 2 |\n'
            '    | "Book" | 1 |\n'
            "  })\n"
            "  assert table(combined) == table {\n"
            "    | name | qty |\n"
            "    | --- | --- |\n"
            '    | "Book" | 1 |\n'
            '    | "Pen" | 2 |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T12",
        title="Redaction, integer bucketing, and token validation",
        prompt=(
            "Write a complete Dana v2 program reading \"applicants.jsonl\" into schema Applicant "
            "(ssn: Text [pii], age: Int [pii], code: Text [untrusted]). Build a pipeline that derives "
            "age_band: bucket(.age, 10) and clean_code: validate_token(.code), applies redact(.ssn), "
            "and writes to private JSONL sink \"reports/clean.jsonl\" with allows [pii]. "
            "Include an offline test verifying redacted ssn equals \"[REDACTED]\", bucketed age, and validated token."
        ),
        policy=(
            'allow read file "applicants.jsonl" [pii]\n'
            'allow write file "reports/clean.jsonl" [pii]\n'
            'allow export file "reports/clean.jsonl" [pii]\n'
        ),
        lock=(
            'file "applicants.jsonl" {\n'
            "  row [pii]\n"
            "  order [pii]\n"
            "  ssn: text [pii, untrusted]\n"
            "  age: bigint [pii]\n"
            "  code: text [untrusted]\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("applicants.jsonl")',
            "derive(",
            "redact(",
            "[ssn]",
            'file("reports/clean.jsonl", private=true',
        ),
        reference_solution=(
            "schema Applicant {\n"
            "  ssn: Text [pii]\n"
            "  age: Int [pii]\n"
            "  code: Text [untrusted]\n"
            "}\n"
            'source applicants = file("applicants.jsonl") as Applicant\n'
            "pipeline cleaned = applicants.ok |> derive(age_band: bucket(.age, 10), clean_code: validate_token(.code)) |> redact(.ssn)\n"
            'sink out = file("reports/clean.jsonl", private: true, allows: [pii]) from cleaned\n'
            'test "redact bucket validate" {\n'
            "  fake_file(applicants, table {\n"
            "    | ssn | age | code |\n"
            "    | --- | --- | --- |\n"
            '    | "123-45-6789" | 27 | "APP_01" |\n'
            "  })\n"
            "  assert table(cleaned) == table {\n"
            "    | ssn | age | code | age_band | clean_code |\n"
            "    | --- | --- | --- | --- | --- |\n"
            '    | "[REDACTED]" | 27 | "APP_01" | 20 | "APP_01" |\n'
            "  }\n"
            "}\n"
        ),
    ),
)
