from typing import Tuple

from phase5_task_model import EvalTask


TASKS_A: Tuple[EvalTask, ...] = (
    EvalTask(
        task_id="T01",
        title="CSV totals and quarantine",
        prompt=(
            "Write a complete Dana v2 program that reads CSV file \"expenses.csv\" into a schema with "
            "category: Text mapped from raw header \"Category\" and amount: Decimal mapped from raw header "
            "\"Amount\" with constraint .amount >= 0.00. Group accepted rows by .category, compute "
            "total: sum(.amount), and sort ascending by .category. Emit two stdout sinks: one from the "
            "totals pipeline and one from the rejected .bad arm selecting .line, .column, .error_kind. "
            "Include at least one offline test using fake_file that verifies both valid totals and a "
            "rejected negative row."
        ),
        policy='allow read file "expenses.csv" []\n',
        lock=(
            'file "expenses.csv" {\n'
            "  row []\n"
            "  order []\n"
            "  Category: text [trusted]\n"
            "  Amount: numeric []\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("expenses.csv")',
            "summarize(",
            "by=[category]",
            "sort(",
            ", Bad)",
            "select(",
            "[line,column,error_kind]",
        ),
        min_stdout_sinks=2,
        reference_solution=(
            'schema Expense {\n'
            '  category: Text from "Category"\n'
            '  amount: Decimal from "Amount" where .amount >= 0.00\n'
            '}\n'
            'source receipts = file("expenses.csv") as Expense\n'
            'pipeline totals = receipts.ok |> group_by(.category) |> summarize(total: sum(.amount)) |> sort(asc(.category))\n'
            'sink out_totals = stdout from totals\n'
            'sink out_bad = stdout from receipts.bad |> select(.line, .column, .error_kind)\n'
            'test "totals and bad row" {\n'
            '  fake_file(receipts, table {\n'
            '    | category | amount |\n'
            '    | --- | --- |\n'
            '    | "Travel" | 1.25 |\n'
            '    | "Travel" | 0.75 |\n'
            '    | "Travel" | -2.00 |\n'
            '  })\n'
            '  assert table(totals) == table {\n'
            '    | category | total |\n'
            '    | --- | --- |\n'
            '    | "Travel" | 2.00 |\n'
            '  }\n'
            '  assert table(receipts.bad) == table {\n'
            '    | line | column | error_kind |\n'
            '    | --- | --- | --- |\n'
            '    | 3 | "amount" | "constraint" |\n'
            '  }\n'
            '}\n'
        ),
    ),
    EvalTask(
        task_id="T02",
        title="Custom tag, pure helper, optional default and rounding",
        prompt=(
            "Write a complete Dana v2 program that declares custom tag payroll and reads \"pay.csv\" "
            "with schema Pay having emp_id: Int [pii] (key(.emp_id)), gross: Decimal [financial, payroll], "
            "and bonus: Decimal? [financial, payroll]. Define a pure helper fn net_pay(g: Decimal, b: Decimal?) -> Decimal "
            "that computes (g + (b ?? 0.00)).round_to(2). Build a pipeline that derives net: net_pay(.gross, .bonus), "
            "filters where .net > 0.00, and writes to private Parquet sink \"reports/net.parquet\" with appropriate allows. "
            "Include an offline test covering both none and present bonus values."
        ),
        policy=(
            'allow read file "pay.csv" [pii, financial, payroll]\n'
            'allow write file "reports/net.parquet" [pii, financial, payroll]\n'
            'allow export file "reports/net.parquet" [pii, financial, payroll]\n'
        ),
        lock=(
            'file "pay.csv" {\n'
            "  row [financial, payroll, pii]\n"
            "  order [financial, payroll, pii]\n"
            "  emp_id: bigint [pii]\n"
            "  gross: numeric [financial, payroll]\n"
            "  bonus: numeric? [financial, payroll]\n"
            "  key(.emp_id)\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("pay.csv")',
            "payroll",
            "derive(",
            "where(",
            'file("reports/net.parquet", private=true',
        ),
        reference_solution=(
            "tag payroll\n"
            "schema Pay {\n"
            "  emp_id: Int [pii]\n"
            "  gross: Decimal [financial, payroll]\n"
            "  bonus: Decimal? [financial, payroll]\n"
            "  key(.emp_id)\n"
            "}\n"
            "fn net_pay(g: Decimal, b: Decimal?) -> Decimal { (g + (b ?? 0.00)).round_to(2) }\n"
            'source raw = file("pay.csv") as Pay\n'
            "pipeline computed = raw.ok |> derive(net: net_pay(.gross, .bonus)) |> where(.net > 0.00)\n"
            'sink out = file("reports/net.parquet", private: true, allows: [pii, financial, payroll]) from computed\n'
            'test "helper default and rounding" {\n'
            "  fake_file(raw, table {\n"
            "    | emp_id | gross | bonus |\n"
            "    | --- | --- | --- |\n"
            "    | 1 | 100.004 | none |\n"
            "    | 2 | 50.00 | 10.126 |\n"
            "  })\n"
            "  assert table(computed) == table {\n"
            "    | emp_id | gross | bonus | net |\n"
            "    | --- | --- | --- | --- |\n"
            "    | 1 | 100.004 | none | 100.00 |\n"
            "    | 2 | 50.00 | 10.126 | 60.13 |\n"
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T03",
        title="PostgreSQL join_many and grain-safe summary",
        prompt=(
            "Write a complete Dana v2 program reading two PostgreSQL tables from database Campus: "
            "\"students\" (student_id: Int [pii], program: Text [ferpa, untrusted], key(.student_id)) and "
            "\"enrollments\" (enrollment_id: Int [ferpa], student_id: Int [pii], credits: Int [ferpa], key(.enrollment_id)). "
            "Join students with enrollments using join_many on .student_id, group by .program, summarize "
            "headcount: count_distinct(.student_id) and total_credits: sum(.credits), sort ascending by .program, "
            "and write to private Parquet sink \"reports/credits.parquet\". Include an offline test with a student "
            "enrolled in two courses."
        ),
        policy=(
            'allow read db Campus "students" [pii, ferpa]\n'
            'allow read db Campus "enrollments" [pii, ferpa]\n'
            'allow write file "reports/credits.parquet" [pii, ferpa]\n'
            'allow export file "reports/credits.parquet" [pii, ferpa]\n'
        ),
        lock=(
            "database Campus postgres\n"
            'table "enrollments" {\n'
            "  row [ferpa, pii]\n"
            "  order [ferpa, pii]\n"
            "  enrollment_id: bigint [ferpa]\n"
            "  student_id: bigint [pii, person_id]\n"
            "  credits: bigint [ferpa]\n"
            "  key(.enrollment_id)\n"
            "}\n"
            'table "students" {\n'
            "  row [ferpa, pii]\n"
            "  order [ferpa, pii]\n"
            "  student_id: bigint [pii, person_id]\n"
            "  program: text [ferpa, untrusted]\n"
            "  key(.student_id)\n"
            "}\n"
        ),
        required_explain_substrings=(
            'db(Campus, "students")',
            'db(Campus, "enrollments")',
            "join(Many",
            "summarize(",
            "sort(",
            'file("reports/credits.parquet", private=true',
        ),
        reference_solution=(
            "schema Student {\n"
            "  student_id: Int [pii]\n"
            "  program: Text [ferpa, untrusted]\n"
            "  key(.student_id)\n"
            "}\n"
            "schema Enrollment {\n"
            "  enrollment_id: Int [ferpa]\n"
            "  student_id: Int [pii]\n"
            "  credits: Int [ferpa]\n"
            "  key(.enrollment_id)\n"
            "}\n"
            'source students = db(Campus, "students") as Student\n'
            'source enrollments = db(Campus, "enrollments") as Enrollment\n'
            "pipeline summary = students |> join_many(enrollments, on: .student_id) |> group_by(.program) |> summarize(headcount: count_distinct(.student_id), total_credits: sum(.credits)) |> sort(asc(.program))\n"
            'sink out = file("reports/credits.parquet", private: true, allows: [pii, ferpa]) from summary\n'
            'test "multi-enrollment credits" {\n'
            "  fake_db(students, table {\n"
            "    | student_id | program |\n"
            "    | --- | --- |\n"
            '    | 1 | "MDiv" |\n'
            '    | 2 | "MDiv" |\n'
            "  })\n"
            "  fake_db(enrollments, table {\n"
            "    | enrollment_id | student_id | credits |\n"
            "    | --- | --- | --- |\n"
            "    | 10 | 1 | 3 |\n"
            "    | 11 | 1 | 2 |\n"
            "    | 12 | 2 | 4 |\n"
            "  })\n"
            "  assert table(summary) == table {\n"
            "    | program | headcount | total_credits |\n"
            "    | --- | --- | --- |\n"
            '    | "MDiv" | 2 | 9 |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T04",
        title="JSONL partitioned window functions",
        prompt=(
            "Write a complete Dana v2 program reading JSONL file \"sales.jsonl\" with fields "
            "region: Text, day: Date, amount: Decimal. Use a window verb partitioned by [.region] and "
            "ordered by [asc(.day)] to compute seq: row_number() and running: running_sum(.amount). "
            "Sort by asc(.region), asc(.day) and output to stdout. Include an offline test with at least "
            "two regions and multiple days."
        ),
        policy='allow read file "sales.jsonl" []\n',
        lock=(
            'file "sales.jsonl" {\n'
            "  row []\n"
            "  order []\n"
            "  region: text [trusted]\n"
            "  day: date []\n"
            "  amount: numeric []\n"
            "}\n"
        ),
        required_explain_substrings=(
            'file("sales.jsonl")',
            "window(",
            "part=[region]",
            "sort(",
        ),
        min_stdout_sinks=1,
        reference_solution=(
            "schema Sale {\n"
            "  region: Text\n"
            "  day: Date\n"
            "  amount: Decimal\n"
            "}\n"
            'source sales = file("sales.jsonl") as Sale\n'
            "pipeline ranked = sales.ok |> window(partition_by: [.region], order_by: [asc(.day)], seq: row_number(), running: running_sum(.amount)) |> sort(asc(.region), asc(.day))\n"
            "sink out = stdout from ranked\n"
            'test "partitioned running sum" {\n'
            "  fake_file(sales, table {\n"
            "    | region | day | amount |\n"
            "    | --- | --- | --- |\n"
            '    | "East" | Date("2026-01-01") | 10.00 |\n'
            '    | "East" | Date("2026-01-02") | 15.00 |\n'
            '    | "West" | Date("2026-01-01") | 5.00 |\n'
            "  })\n"
            "  assert table(ranked) == table {\n"
            "    | region | day | amount | seq | running |\n"
            "    | --- | --- | --- | --- | --- |\n"
            '    | "East" | Date("2026-01-01") | 10.00 | 1 | 10.00 |\n'
            '    | "East" | Date("2026-01-02") | 15.00 | 2 | 25.00 |\n'
            '    | "West" | Date("2026-01-01") | 5.00 | 1 | 5.00 |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T05",
        title="Paginated HTTPS page_number with anti_join, db_upsert, and quarantine",
        prompt=(
            "Write a complete Dana v2 program syncing roster records from paginated HTTPS endpoint "
            "host \"api.registrar.example\", path \"/v2/roster\", auth bearer(secret(\"reg_token\")), "
            "paginate page_number(param: \"page\", per_page: 100, items: \"items\", has_more: \"has_more\", max_pages: 50), "
            "allows: [pii, ferpa] into schema Roster (person_id: Int [pii], email: Text [pii, untrusted] where .email.contains(\"@\"), "
            "key(.person_id)). Read existing records from db(Campus, \"roster\") as Roster. Build pipeline new_rows = "
            "incoming.ok |> anti_join(existing, on: .person_id) |> derive(email: .email.trim.lower). Write new_rows via "
            "db_upsert(Campus, \"roster\", key: .person_id, allows: [pii, ferpa]) and write incoming.bad to private JSONL sink "
            "\"reports/bad_roster.jsonl\". Include an offline test with fake_secret, two fake_https pages (including one invalid email), "
            "and fake_db."
        ),
        policy=(
            'allow https "api.registrar.example" "/v2/roster" "reg_token" [pii, ferpa]\n'
            'allow read db Campus "roster" [pii, ferpa]\n'
            'allow write db Campus "roster" [pii, ferpa]\n'
            'allow export db Campus "roster" [pii, ferpa]\n'
            'allow write file "reports/bad_roster.jsonl" [pii, ferpa]\n'
            'allow export file "reports/bad_roster.jsonl" [pii, ferpa]\n'
        ),
        lock=(
            "database Campus postgres\n"
            'table "roster" {\n'
            "  row [ferpa, pii]\n"
            "  order [ferpa, pii]\n"
            "  person_id: bigint [pii, person_id]\n"
            "  email: text [pii, untrusted]\n"
            "  key(.person_id)\n"
            "}\n"
            'https "api.registrar.example" "/v2/roster" {\n'
            "  row [ferpa, pii]\n"
            "  order [ferpa, pii]\n"
            "  person_id: bigint [pii, person_id]\n"
            "  email: text [pii, untrusted]\n"
            "  key(.person_id)\n"
            "}\n"
        ),
        required_explain_substrings=(
            'https("api.registrar.example", "/v2/roster", auth=secret("reg_token"))',
            'db(Campus, "roster")',
            "join(Anti",
            "derive(",
            ", Bad)",
            'db_upsert(Campus, "roster"',
            'file("reports/bad_roster.jsonl", private=true',
        ),
        reference_solution=(
            "schema Roster {\n"
            "  person_id: Int [pii]\n"
            '  email: Text [pii, untrusted] where .email.contains("@")\n'
            "  key(.person_id)\n"
            "}\n"
            "source incoming = https(\n"
            '  host: "api.registrar.example",\n'
            '  path: "/v2/roster",\n'
            '  auth: bearer(secret("reg_token")),\n'
            '  paginate: page_number(param: "page", per_page: 100, items: "items", has_more: "has_more", max_pages: 50),\n'
            "  allows: [pii, ferpa]\n"
            ") as Roster\n"
            'source existing = db(Campus, "roster") as Roster\n'
            "pipeline new_rows = incoming.ok |> anti_join(existing, on: .person_id) |> derive(email: .email.trim.lower)\n"
            'sink upsert_roster = db_upsert(Campus, "roster", key: .person_id, allows: [pii, ferpa]) from new_rows\n'
            'sink bad_rows = file("reports/bad_roster.jsonl", private: true, allows: [pii, ferpa]) from incoming.bad\n'
            'test "sync two pages and quarantine invalid" {\n'
            '  fake_secret("reg_token", "tok123")\n'
            "  fake_https(incoming,\n"
            '    "{\\"items\\":[{\\"person_id\\":1,\\"email\\":\\"a@x.edu\\"}],\\"has_more\\":true}",\n'
            '    "{\\"items\\":[{\\"person_id\\":2,\\"email\\":\\" B@X.EDU \\"},{\\"person_id\\":3,\\"email\\":\\"bad\\"}],\\"has_more\\":false}"\n'
            "  )\n"
            "  fake_db(existing, table {\n"
            "    | person_id | email |\n"
            "    | --- | --- |\n"
            '    | 1 | "a@x.edu" |\n'
            "  })\n"
            "  assert table(new_rows) == table {\n"
            "    | person_id | email |\n"
            "    | --- | --- |\n"
            '    | 2 | "b@x.edu" |\n'
            "  }\n"
            "  assert table(incoming.bad) == table {\n"
            "    | line | column | error_kind |\n"
            "    | --- | --- | --- |\n"
            '    | 3 | "email" | "constraint" |\n'
            "  }\n"
            "}\n"
        ),
    ),
    EvalTask(
        task_id="T06",
        title="Unauthenticated HTTPS cursor pagination",
        prompt=(
            "Write a complete Dana v2 program reading unauthenticated HTTPS source host \"api.catalog.example\", "
            "path \"/v1/courses\" using paginate: cursor(param: \"after\", items: \"rows\", next: \"next_cursor\", max_pages: 10) "
            "into schema Course (code: Text, credits: Int, key(.code)). Filter to courses where .credits >= 3, "
            "emit to stdout, and include a 2-page offline test with fake_https where page 1 returns a cursor string "
            "and page 2 returns null."
        ),
        policy='allow https "api.catalog.example" "/v1/courses" none []\n',
        lock=(
            'https "api.catalog.example" "/v1/courses" {\n'
            "  row []\n"
            "  order []\n"
            "  code: text [trusted]\n"
            "  credits: bigint []\n"
            "  key(.code)\n"
            "}\n"
        ),
        required_explain_substrings=(
            'https("api.catalog.example", "/v1/courses", auth=none)',
            "where(",
        ),
        min_stdout_sinks=1,
        reference_solution=(
            "schema Course {\n"
            "  code: Text\n"
            "  credits: Int\n"
            "  key(.code)\n"
            "}\n"
            "source courses = https(\n"
            '  host: "api.catalog.example",\n'
            '  path: "/v1/courses",\n'
            '  paginate: cursor(param: "after", items: "rows", next: "next_cursor", max_pages: 10)\n'
            ") as Course\n"
            "pipeline full_courses = courses.ok |> where(.credits >= 3)\n"
            "sink out = stdout from full_courses\n"
            'test "two cursor pages" {\n'
            "  fake_https(courses,\n"
            '    "{\\"rows\\":[{\\"code\\":\\"CS101\\",\\"credits\\":3}],\\"next_cursor\\":\\"c2\\"}",\n'
            '    "{\\"rows\\":[{\\"code\\":\\"PE100\\",\\"credits\\":1},{\\"code\\":\\"CS201\\",\\"credits\\":4}],\\"next_cursor\\":null}"\n'
            "  )\n"
            "  assert table(full_courses) == table {\n"
            "    | code | credits |\n"
            "    | --- | --- |\n"
            '    | "CS101" | 3 |\n'
            '    | "CS201" | 4 |\n'
            "  }\n"
            "}\n"
        ),
    ),
)
