from dataclasses import dataclass, field
import csv
import hashlib
import hmac
import io
import json
import re
import sqlite3
import subprocess
import tempfile
from pathlib import Path


@dataclass(frozen=True)
class Phase4Task:
    task_id: str
    title: str
    prompt: str
    policy: str
    lock: str
    reference_files: dict[str, str]
    live_inputs: dict[str, str]
    required_explain_substrings: tuple[str, ...]
    mutation_file: str
    mutation_before: str
    mutation_after: str
    default_explain_substrings: tuple[str, ...] = ()
    params: dict[str, str] = field(default_factory=dict)
    sqlite_db_name: str = ""
    sqlite_setup: str = ""
    secrets: dict[str, str] = field(default_factory=dict)
    needs_export: bool = False
    requires_import: bool = False
    expected_stdout: tuple[str, ...] = ()
    expected_text_files: dict[str, tuple[int, str]] = field(default_factory=dict)
    expected_jsonl_files: dict[str, tuple[int, tuple[dict, ...]]] = field(default_factory=dict)
    expected_parquet_path: str = ""
    expected_parquet_rows: tuple[tuple, ...] = ()
    expected_parquet_types: tuple[str, ...] = ()
    expected_parquet_schema: str = ""
    expected_sqlite_query: str = ""
    expected_sqlite_rows: tuple[tuple, ...] = ()
    check_pseudonym_col: int = -1


def parse_csv_bytes(data: bytes) -> list[tuple[str, ...]]:
    return [tuple(row) for row in csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)]


def read_parquet_rows(
    dana_bin: Path, parquet_path: Path, schema_src: str, lock_entry: str, expected_types: tuple[str, ...]
) -> list[tuple[str, ...]]:
    try:
        import pyarrow as pa
        import pyarrow.parquet as pq

        pq_file = pq.ParquetFile(parquet_path)
        table = pq_file.read()
        if expected_types:
            if len(table.schema) != len(expected_types):
                raise RuntimeError("parquet column count mismatch")
            for idx, (field_meta, want_ty) in enumerate(zip(table.schema, expected_types)):
                actual_ty = field_meta.type
                phys_ty = pq_file.schema.column(idx).physical_type
                if want_ty == "text" and not (
                    (pa.types.is_string(actual_ty) or pa.types.is_large_string(actual_ty))
                    and phys_ty == "BYTE_ARRAY"
                ):
                    raise RuntimeError(f"parquet column {field_meta.name} expected text/BYTE_ARRAY, got {actual_ty}/{phys_ty}")
                if want_ty == "int" and not (actual_ty == pa.int64() and phys_ty == "INT64"):
                    raise RuntimeError(f"parquet column {field_meta.name} expected int64/INT64, got {actual_ty}/{phys_ty}")
        pydict = table.to_pydict()
        return [tuple(table.column_names), *(tuple(str(v) for v in row) for row in zip(*pydict.values()))]
    except ImportError:
        pass
    with tempfile.TemporaryDirectory(prefix="dana_pq_verify_") as tmp:
        root = Path(tmp)
        data_dir = root / "data"
        data_dir.mkdir(mode=0o700)
        target = data_dir / "out.parquet"
        target.write_bytes(parquet_path.read_bytes())
        target.chmod(0o600)
        pol = root / "verify.policy"
        lock = root / "verify.lock"
        job = root / "verify.dana"
        pol.write_text('allow read file "out.parquet" []\n', encoding="utf-8")
        lock.write_text(lock_entry, encoding="utf-8")
        job.write_text(schema_src + '\nsource s = file("out.parquet") as VerifyRow\nsink out = stdout from s.ok\n', encoding="utf-8")
        proc = subprocess.run(
            [str(dana_bin.resolve()), "run", str(job), "--policy", str(pol), "--lock", str(lock), "--root", str(data_dir)],
            capture_output=True, timeout=30, env={},
        )
        if proc.returncode != 0:
            raise RuntimeError(f"parquet readback failed: {proc.stderr.decode('utf-8', 'replace')}")
        sections = re.split(rb"(?m)^== [a-zA-Z_][a-zA-Z_0-9]* ==\n", proc.stdout)
        if len(sections) != 2 or sections[0]:
            raise RuntimeError("unexpected parquet readback stdout framing")
        return parse_csv_bytes(sections[1])


def verify_live_outputs(
    task: Phase4Task, dana_bin: Path, stdout_bytes: bytes, data_root: Path,
    db_path: Path | None, ledger_path: Path | None,
) -> str:
    if task.expected_stdout:
        sections = re.split(rb"(?m)^== [a-zA-Z_][a-zA-Z_0-9]* ==\n", stdout_bytes)
        if sections[0]:
            return "stdout framing mismatch"
        if sorted(parse_csv_bytes(s) for s in sections[1:]) != sorted(parse_csv_bytes(s.encode("utf-8")) for s in task.expected_stdout):
            return "stdout mismatch"
    elif stdout_bytes not in (b"", b"ok\n"):
        return f"expected empty or ok stdout, got {stdout_bytes!r}"

    for rel, (want_mode, want_text) in task.expected_text_files.items():
        out_path = data_root / rel
        if not out_path.is_file():
            return f"missing expected output file {rel}"
        if want_mode and (out_path.stat().st_mode & 0o777) != want_mode:
            return f"wrong permissions on {rel}: {oct(out_path.stat().st_mode & 0o777)}"
        if out_path.read_text(encoding="utf-8") != want_text:
            return f"file text mismatch on {rel}"

    for rel, (want_mode, want_records) in task.expected_jsonl_files.items():
        out_path = data_root / rel
        if not out_path.is_file():
            return f"missing expected jsonl file {rel}"
        if want_mode and (out_path.stat().st_mode & 0o777) != want_mode:
            return f"wrong permissions on {rel}: {oct(out_path.stat().st_mode & 0o777)}"
        actual = [json.loads(line) for line in out_path.read_bytes().splitlines() if line.strip()]
        if json.dumps(actual, sort_keys=True) != json.dumps(list(want_records), sort_keys=True):
            return f"jsonl mismatch on {rel}: got {actual!r}"

    if task.expected_parquet_path:
        out_path = data_root / task.expected_parquet_path
        if not out_path.is_file() or (out_path.stat().st_mode & 0o777) != 0o600:
            return f"missing or non-0600 parquet file {task.expected_parquet_path}"
        try:
            rows = read_parquet_rows(
                dana_bin,
                out_path,
                task.expected_parquet_schema,
                task.expected_parquet_rows[0][0],
                task.expected_parquet_types,
            )
        except Exception as exc:
            return f"parquet verification failed: {exc}"
        if not rows or rows[0] != task.expected_parquet_rows[1] or sorted(rows[1:]) != sorted(task.expected_parquet_rows[2:]):
            return f"parquet mismatch: got {rows!r}"

    if task.expected_sqlite_query:
        if db_path is None or not db_path.is_file():
            return "missing sqlite database"
        conn = sqlite3.connect(str(db_path))
        try:
            got_rows = [tuple(r) for r in conn.execute(task.expected_sqlite_query).fetchall()]
        finally:
            conn.close()
        if task.check_pseudonym_col >= 0:
            col = task.check_pseudonym_col
            if len(got_rows) != len(task.expected_sqlite_rows):
                return f"sqlite row count mismatch: {len(got_rows)} != {len(task.expected_sqlite_rows)}"
            seen = {}
            for got, exp in zip(got_rows, task.expected_sqlite_rows):
                for idx, (g_val, e_val) in enumerate(zip(got, exp)):
                    if idx == col:
                        if e_val.startswith("EXISTING:"):
                            if g_val != e_val.removeprefix("EXISTING:"):
                                return f"existing pseudonym overwritten: {g_val!r}"
                        else:
                            if not isinstance(g_val, str) or not re.fullmatch(r"1-[0-9a-f]{64}", g_val):
                                return f"invalid pseudonym format: {g_val!r}"
                            secret_key = task.secrets.get("intake_key", "")
                            preimage = f'(pseudonym 1 "ssn" ((text false) "{e_val}"))\n'.encode("utf-8")
                            want_hash = "1-" + hmac.new(secret_key.encode("utf-8"), preimage, hashlib.sha256).hexdigest()
                            if g_val != want_hash:
                                return f"pseudonym digest mismatch for row: got {g_val!r}, expected {want_hash!r}"
                            if e_val in seen and seen[e_val] != g_val:
                                return "pseudonym not deterministic across identical input"
                            seen[e_val] = g_val
                    elif g_val != e_val:
                        return f"sqlite row mismatch: {got!r} != {exp!r}"
            if len(set(seen.values())) != len(seen):
                return "distinct SSNs collided to same pseudonym"
        elif got_rows != list(task.expected_sqlite_rows):
            return f"sqlite mismatch: got {got_rows!r} != expected {list(task.expected_sqlite_rows)!r}"

    if task.needs_export and ledger_path is not None:
        if not ledger_path.is_file() or (ledger_path.stat().st_mode & 0o777) != 0o600:
            return "missing or non-0600 dana.ledger"
        lines = [json.loads(line) for line in ledger_path.read_text(encoding="utf-8").splitlines() if line.strip()]
        if not any(rec.get("event") == "committed" for rec in lines):
            return "dana.ledger missing committed record"
    return ""


P07_PROBE_SRC = """import "common/rules.dana"
source probe_in = file("invoices.csv") as Invoice
pipeline probe_norm = normalized(probe_in.ok) |> select(.invoice_id, .dept, .net) |> sort(asc(.invoice_id))
sink probe_out = file("reports/invoices.jsonl", private: true, allows: [billing]) from probe_norm
test "probe shared rules" {
  fake_file(probe_in, table {
    | invoice_id | dept | gross | discount |
    | --- | --- | --- | --- |
    | 1 | "IT" | 100.00 | 15.00 |
    | 2 | "HR" | 40.00 | none |
    | 3 | "IT" | 10.00 | 25.00 |
    | 4 | "HR" | 30.00 | 30.00 |
  })
  assert net_amount(50.00, 15.00) == 35.00
  assert net_amount(20.00, none) == 20.00
  assert net_amount(10.00, 25.00) == -15.00
  assert table(probe_norm) == table {
    | invoice_id | dept | net |
    | --- | --- | --- |
    | 1 | "IT" | 85.0 |
    | 2 | "HR" | 40.0 |
    | 4 | "HR" | 0.0 |
  }
}
"""


P07_NORM_ONLY_PROBE_SRC = """import "common/rules.dana"
source probe_in = file("invoices.csv") as Invoice
pipeline probe_norm = normalized(probe_in.ok) |> select(.invoice_id, .dept, .net) |> sort(asc(.invoice_id))
sink probe_out = file("reports/invoices.jsonl", private: true, allows: [billing]) from probe_norm
test "probe normalized depends on net_amount" {
  fake_file(probe_in, table {
    | invoice_id | dept | gross | discount |
    | --- | --- | --- | --- |
    | 1 | "IT" | 100.00 | 15.00 |
    | 2 | "HR" | 40.00 | none |
    | 3 | "IT" | 10.00 | 25.00 |
    | 4 | "HR" | 30.00 | 30.00 |
  })
  assert table(probe_norm) == table {
    | invoice_id | dept | net |
    | --- | --- | --- |
    | 1 | "IT" | 85.0 |
    | 2 | "HR" | 40.0 |
    | 4 | "HR" | 0.0 |
  }
}
"""


def verify_p07_shared_rules(
    dana_bin: Path,
    task: Phase4Task,
    snap_ws: Path,
    pol_p: Path,
    lock_p: Path,
    rules_fmt: str,
    timeout_s: int,
) -> str:
    probe_p = snap_ws / "_p07_probe.dana"
    probe_p.write_text(P07_PROBE_SRC, encoding="utf-8")
    try:
        pr = subprocess.run(
            [str(dana_bin.resolve()), "test", str(probe_p), "--policy", str(pol_p), "--lock", str(lock_p)],
            cwd=snap_ws, capture_output=True, timeout=timeout_s, env={},
        )
    except subprocess.TimeoutExpired:
        return "shared rules probe timed out"
    if pr.returncode != 0:
        return f"shared rules probe failed: {pr.stderr.decode('utf-8', 'replace').strip()[:200]}"

    blocks = rules_fmt.strip().split("\n\n")
    fn_mut_blocks = [
        re.sub(r"\{.*\}", "{ -1.00 }", b, count=1, flags=re.S) if b.startswith("fn net_amount(") else b
        for b in blocks
    ]
    norm_mut_blocks: list[str] = []
    for b in blocks:
        m = re.match(r"^pipeline normalized\(([A-Za-z_][A-Za-z_0-9]*)\s*:", b)
        if m:
            hdr = b.split("=", 1)[0]
            norm_mut_blocks.append(f"{hdr}= {m.group(1)} |> derive(net: -1.00) |> where(false)")
        else:
            norm_mut_blocks.append(b)

    rules_p = snap_ws / "common" / "rules.dana"
    orig_rules = rules_p.read_bytes()
    try:
        probe_p.write_text(P07_NORM_ONLY_PROBE_SRC, encoding="utf-8")
        rules_p.write_text("\n\n".join(fn_mut_blocks) + "\n", encoding="utf-8")
        pr_fn = subprocess.run(
            [str(dana_bin.resolve()), "test", str(probe_p), "--policy", str(pol_p), "--lock", str(lock_p)],
            cwd=snap_ws, capture_output=True, timeout=timeout_s, env={},
        )
        fn_diag = (pr_fn.stderr + pr_fn.stdout).decode("utf-8", "replace")
        if pr_fn.returncode == 0 or "error[E0301]" not in fn_diag or "table mismatch" not in fn_diag:
            return "normalized does not depend on net_amount"

        rules_p.write_text("\n\n".join(norm_mut_blocks) + "\n", encoding="utf-8")
        with tempfile.TemporaryDirectory(prefix="dana_p07_dep_") as dtmp:
            droot = Path(dtmp) / "data"
            droot.mkdir(mode=0o700)
            (droot / "reports").mkdir(mode=0o700)
            for rel, content in task.live_inputs.items():
                dest = droot / rel
                dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                dest.write_text(content, encoding="utf-8")
                dest.chmod(0o600)
            ldir = Path(dtmp) / "ledger"
            ldir.mkdir(mode=0o700)
            lpath = ldir / "dana.ledger"
            dep_run = subprocess.run(
                [
                    str(dana_bin.resolve()), "run", str(snap_ws / "job.dana"),
                    "--policy", str(pol_p), "--lock", str(lock_p), "--root", str(droot),
                    "--allow-export", "--ledger", str(lpath),
                ],
                cwd=snap_ws, capture_output=True, timeout=timeout_s, env={},
            )
            counts_p = droot / "reports/dept_counts.csv"
            details_p = droot / "reports/invoices.jsonl"
            if (
                dep_run.returncode != 0
                or dep_run.stderr
                or not counts_p.is_file()
                or not details_p.is_file()
                or counts_p.read_text(encoding="utf-8") != "dept,invoice_count\n"
                or details_p.read_text(encoding="utf-8").strip() != ""
            ):
                return "job.dana sinks must both depend on common/rules.dana normalized pipeline"
    except subprocess.TimeoutExpired:
        return "shared rules dependency probe timed out"
    finally:
        rules_p.write_bytes(orig_rules)
        probe_p.unlink(missing_ok=True)
    return ""


P01 = Phase4Task(
    task_id="P01",
    title="Parameterized batch receipts with wildcard policy and quarantine",
    prompt=(
        "Author job.dana for a parameterized receipt batch pipeline. Declare compile-time "
        'param batch: Text = "2026-04". Read file("batches/${batch}.csv", extra_columns: quarantine) '
        'with columns category (from "Category", Text) and amount (from "Amount", Decimal, '
        "requiring .amount >= 0.00). For accepted rows, group by category and compute items "
        "(row count) and total (sum of amount), sorted by category ascending, and emit to stdout. "
        "Emit quarantined rows from .bad with columns line, column, error_kind to a second stdout sink. "
        "Include an offline test covering accepted and rejected rows."
    ),
    policy='allow read file "batches/*.csv" []\n',
    lock='file "batches/*.csv" {\n  row []\n  order []\n  Category: text [trusted]\n  Amount: numeric []\n}\n',
    params={"batch": "2026-05"},
    reference_files={
        "job.dana": """param batch: Text = "2026-04"
schema Receipt {
  category: Text from "Category"
  amount: Decimal from "Amount" where .amount >= 0.00
}
source receipts = file("batches/${batch}.csv", extra_columns: quarantine) as Receipt
pipeline totals = receipts.ok |> group_by(.category) |> summarize(items: count(), total: sum(.amount)) |> sort(asc(.category))
sink out_totals = stdout from totals
sink out_bad = stdout from receipts.bad |> select(.line, .column, .error_kind)
test "batch summary and quarantine" {
  fake_file(receipts, table {
    | category | amount |
    | --- | --- |
    | "Books" | 12.50 |
    | "Books" | 7.50 |
    | "Travel" | -1.00 |
  })
  assert table(totals) == table { | category | items | total | | --- | --- | --- | | "Books" | 2 | 20.0 | }
}
"""
    },
    live_inputs={"batches/2026-05.csv": "Category,Amount\nBooks,10.00\nZero,0.00\nBooks,5.50\nBad,-2.00\nExtra,3.00,bonus\n"},
    required_explain_substrings=('file("batches/2026-05.csv"', "extra_columns: quarantine", "summarize(", "sort(", ", Bad)"),
    default_explain_substrings=('file("batches/2026-04.csv"',),
    mutation_file="job.dana", mutation_before=">= 0.00", mutation_after="> 0.00",
    expected_stdout=("category,items,total\nBooks,2,15.5\nZero,1,0.0\n", "line,column,error_kind\n4,amount,constraint\n5,,shape\n"),
)

P02 = Phase4Task(
    task_id="P02",
    title="Untrusted text validation and formula-sanitized CSV export",
    prompt=(
        'Author job.dana to read file("incoming/orders.csv") with untrusted Text columns '
        'sku, raw_qty, and note. Validate sku against pattern "^[A-Z]{2}-[0-9]{4}$" using '
        "validate_pattern, parse raw_qty using try_parse_int defaulting absent values to 0 as qty, "
        "keep only rows with qty > 0, select sku, qty, note in that order, sort by sku ascending, "
        'and write to file("reports/clean_orders.csv", sanitize_formulas: true, allows: []). '
        "Include an offline test asserting the cleaned table."
    ),
    policy='allow read file "incoming/orders.csv" []\nallow write file "reports/clean_orders.csv" []\nallow export file "reports/clean_orders.csv" []\n',
    lock='file "incoming/orders.csv" {\n  row []\n  order []\n  sku: text []\n  raw_qty: text []\n  note: text []\n}\n',
    reference_files={
        "job.dana": """schema RawOrder {
  sku: Text
  raw_qty: Text
  note: Text
}
source orders = file("incoming/orders.csv") as RawOrder
pipeline cleaned = orders.ok
  |> derive(sku: validate_pattern(.sku, "^[A-Z]{2}-[0-9]{4}$"), qty: try_parse_int(.raw_qty) ?? 0)
  |> where(.qty > 0) |> select(.sku, .qty, .note) |> sort(asc(.sku))
sink out = file("reports/clean_orders.csv", sanitize_formulas: true, allows: []) from cleaned
test "validate and parse orders" {
  fake_file(orders, table {
    | sku | raw_qty | note |
    | --- | --- | --- |
    | "AB-1001" | "3" | "ok" |
    | "AB-1002" | "bad" | "skip" |
  })
  assert table(cleaned) == table { | sku | qty | note | | --- | --- | --- | | "AB-1001" | 3 | "ok" | }
}
"""
    },
    live_inputs={"incoming/orders.csv": "sku,raw_qty,note\nZX-2002,4,=CMD()\nAB-1001,2,plain\nCD-3003,notnum,drop\nEF-4004,0,zero\n"},
    required_explain_substrings=('validate_pattern(.sku, "^[A-Z]{2}-[0-9]{4}$")', "try_parse_int(", "sanitize_formulas=true"),
    mutation_file="job.dana", mutation_before=".qty > 0", mutation_after=".qty >= 0",
    expected_text_files={"reports/clean_orders.csv": (0, 'sku,qty,note\nAB-1001,2,"\'plain"\nZX-2002,4,"\'=CMD()"\n')},
)

P03 = Phase4Task(
    task_id="P03",
    title="Nullable join with grain-safe pre-aggregation",
    prompt=(
        "Author job.dana reading three files: students.csv (student_id: Int, dept_id: Int?, "
        "tuition: Decimal, key(.student_id)), depts.csv (dept_id: Int, dept_name: Text, key(.dept_id)), "
        "and enrollments.csv (student_id: Int, credits: Int). Avoid fan-out double counting of tuition "
        "by pre-aggregating enrollments per student_id as student_credits = sum(.credits), then "
        "left-joining students to student totals on student_id and left-joining to depts on dept_id "
        '(nullable to required key). Derive dept as .dept_name ?? "UNASSIGNED" and credits as '
        ".student_credits ?? 0. Group by dept to compute headcount = count(), total_tuition = sum(.tuition), "
        "and total_credits = sum(.credits). Sort by dept ascending and emit to stdout. Include an offline test."
    ),
    policy='allow read file "depts.csv" []\nallow read file "enrollments.csv" []\nallow read file "students.csv" []\n',
    lock=(
        'file "depts.csv" {\n  row []\n  order []\n  dept_id: bigint []\n  dept_name: text [trusted]\n  key(.dept_id)\n}\n'
        'file "enrollments.csv" {\n  row []\n  order []\n  student_id: bigint []\n  credits: bigint []\n}\n'
        'file "students.csv" {\n  row []\n  order []\n  student_id: bigint []\n  dept_id: bigint? []\n  tuition: numeric []\n  key(.student_id)\n}\n'
    ),
    reference_files={
        "job.dana": """schema Student { student_id: Int dept_id: Int? tuition: Decimal key(.student_id) }
schema Dept { dept_id: Int dept_name: Text key(.dept_id) }
schema Enrollment { student_id: Int credits: Int }
source students = file("students.csv") as Student
source depts = file("depts.csv") as Dept
source enrollments = file("enrollments.csv") as Enrollment
pipeline credit_totals = enrollments.ok |> group_by(.student_id) |> summarize(student_credits: sum(.credits))
pipeline report = students.ok
  |> left_join_one(credit_totals, on: .student_id)
  |> left_join_many_to_one(depts.ok, on: .dept_id)
  |> derive(dept: .dept_name ?? "UNASSIGNED", credits: .student_credits ?? 0)
  |> group_by(.dept)
  |> summarize(headcount: count(), total_tuition: sum(.tuition), total_credits: sum(.credits))
  |> sort(asc(.dept))
sink out = stdout from report
test "grain safe nullable join" {
  fake_file(students, table { | student_id | dept_id | tuition | | --- | --- | --- | | 1 | 10 | 100.00 | | 2 | none | 200.00 | })
  fake_file(depts, table { | dept_id | dept_name | | --- | --- | | 10 | "Arts" | })
  fake_file(enrollments, table { | student_id | credits | | --- | --- | | 1 | 3 | | 1 | 4 | })
  assert table(report) == table {
    | dept | headcount | total_tuition | total_credits |
    | --- | --- | --- | --- |
    | "Arts" | 1 | 100.0 | 7 |
    | "UNASSIGNED" | 1 | 200.0 | 0 |
  }
}
"""
    },
    live_inputs={
        "depts.csv": "dept_id,dept_name\n10,History\n20,Math\n",
        "students.csv": "student_id,dept_id,tuition\n1,10,500.00\n2,10,600.00\n3,,400.00\n",
        "enrollments.csv": "student_id,credits\n1,3\n1,4\n2,3\n",
    },
    required_explain_substrings=("join(LeftOne", "join(LeftManyToOne", "summarize(", "sort("),
    mutation_file="job.dana", mutation_before='.dept_name ?? "UNASSIGNED"', mutation_after='.dept_name ?? "UNKNOWN"',
    expected_stdout=("dept,headcount,total_tuition,total_credits\nHistory,2,1100.0,10\nUNASSIGNED,1,400.0,0\n",),
)

P04 = Phase4Task(
    task_id="P04",
    title="Numeric casts, bucketing, month coarsening, and window ranking",
    prompt=(
        "Author job.dana reading metrics.csv (event_id: Int, recorded: Date, score: Decimal, weight: Int). "
        "Derive month = coarsen(.recorded), whole_score = to_int(.score), band = bucket(to_int(.score), 10), "
        "and scaled = to_int(to_float(.weight) * 1.5f). Use a window partitioned by month ordered by "
        "desc(.whole_score), asc(.event_id) to compute rnk = rank() and cum_scaled = running_sum(.scaled). "
        "Select event_id, month, band, whole_score, rnk, cum_scaled sorted by asc(.month), asc(.rnk), "
        "asc(.event_id) and emit to stdout. Include an offline test."
    ),
    policy='allow read file "metrics.csv" []\n',
    lock='file "metrics.csv" {\n  row []\n  order []\n  event_id: bigint []\n  recorded: date []\n  score: numeric []\n  weight: bigint []\n}\n',
    reference_files={
        "job.dana": """schema Metric { event_id: Int recorded: Date score: Decimal weight: Int }
source metrics = file("metrics.csv") as Metric
pipeline ranked = metrics.ok
  |> derive(month: coarsen(.recorded), whole_score: to_int(.score), band: bucket(to_int(.score), 10), scaled: to_int(to_float(.weight) * 1.5f))
  |> window(partition_by: [.month], order_by: [desc(.whole_score), asc(.event_id)], rnk: rank(), cum_scaled: running_sum(.scaled))
  |> select(.event_id, .month, .band, .whole_score, .rnk, .cum_scaled)
  |> sort(asc(.month), asc(.rnk), asc(.event_id))
sink out = stdout from ranked
test "casts bucket and window" {
  fake_file(metrics, table {
    | event_id | recorded | score | weight |
    | --- | --- | --- | --- |
    | 1 | Date("2026-02-14") | 27.9 | 2 |
    | 2 | Date("2026-02-20") | 34.2 | 4 |
  })
  assert table(ranked) == table {
    | event_id | month | band | whole_score | rnk | cum_scaled |
    | --- | --- | --- | --- | --- | --- |
    | 2 | Date("2026-02-01") | 30 | 34 | 1 | 6 |
    | 1 | Date("2026-02-01") | 20 | 27 | 2 | 9 |
  }
}
"""
    },
    live_inputs={"metrics.csv": "event_id,recorded,score,weight\n1,2026-03-05,19.8,2\n2,2026-03-19,25.4,4\n3,2026-04-02,41.9,3\n4,2026-03-22,25.9,2\n"},
    required_explain_substrings=("to_int(", "to_float(", "bucket(", "coarsen(", "window(", "rank()"),
    mutation_file="job.dana", mutation_before="bucket(to_int(.score), 10)", mutation_after="bucket(to_int(.score), 20)",
    expected_stdout=("event_id,month,band,whole_score,rnk,cum_scaled\n2,2026-03-01,20,25,1,6\n4,2026-03-01,20,25,2,9\n1,2026-03-01,10,19,3,12\n3,2026-04-01,40,41,1,4\n",),
)

P05_VERIFY_LOCK = 'file "out.parquet" {\n  row []\n  order []\n  program: text [trusted]\n  headcount: bigint []\n  credits: bigint []\n}\n'

P05 = Phase4Task(
    task_id="P05",
    title="Complementary suppression and shuffle to private Parquet",
    prompt=(
        "Author job.dana reading records.jsonl (person_id: Int [pii], program: Text, credits: Int [ferpa]). "
        "Group by program, summarize headcount = count_distinct(.person_id) and credits = sum(.credits), "
        "apply suppress_small_groups(min: 5, distinct_by: .person_id), then apply shuffle. "
        'Write privately to file("reports/program_credits.parquet", private: true, allows: [pii, ferpa]). '
        "Include an offline test asserting that complementary suppression hides both a small group and "
        "the smallest surviving group when only one group fails the threshold."
    ),
    policy='min_group_size 5\nallow read file "records.jsonl" [ferpa, pii]\nallow write file "reports/program_credits.parquet" [ferpa, pii]\nallow export file "reports/program_credits.parquet" [ferpa, pii]\n',
    lock='file "records.jsonl" {\n  row [ferpa, pii]\n  order [ferpa, pii]\n  person_id: bigint [pii, person_id]\n  program: text [trusted]\n  credits: bigint [ferpa]\n}\n',
    needs_export=True,
    reference_files={
        "job.dana": """schema Record { person_id: Int [pii] program: Text credits: Int [ferpa] }
source records = file("records.jsonl") as Record
pipeline summary = records.ok
  |> group_by(.program)
  |> summarize(headcount: count_distinct(.person_id), credits: sum(.credits))
  |> suppress_small_groups(min: 5, distinct_by: .person_id)
  |> shuffle
sink out = file("reports/program_credits.parquet", private: true, allows: [pii, ferpa]) from summary
test "complementary suppression" {
  fake_file(records, table {
    | person_id | program | credits |
    | --- | --- | --- |
    | 1 | "Small" | 3 |
    | 2 | "Small" | 3 |
    | 3 | "Med" | 3 |
    | 4 | "Med" | 3 |
    | 5 | "Med" | 3 |
    | 6 | "Med" | 3 |
    | 7 | "Med" | 3 |
    | 8 | "Big" | 4 |
    | 9 | "Big" | 4 |
    | 10 | "Big" | 4 |
    | 11 | "Big" | 4 |
    | 12 | "Big" | 4 |
    | 13 | "Big" | 4 |
  })
  assert table(summary) == table { | program | headcount | credits | | --- | --- | --- | | "Big" | 6 | 24 | }
}
"""
    },
    live_inputs={
        "records.jsonl": "\n".join(
            json.dumps({"person_id": pid, "program": prog, "credits": cr})
            for pid, prog, cr in [
                (1, "Small", 2), (2, "Small", 2),
                *[(10 + i, "Alpha", 3) for i in range(5)],
                *[(40 + i, "Keep5", 2) for i in range(5)],
                (20, "KeepC", 2), (20, "KeepC", 2),
                *[(21 + i, "KeepC", 4) for i in range(5)],
                *[(30 + i, "KeepD", 5) for i in range(7)],
            ]
        ) + "\n"
    },
    required_explain_substrings=("suppress_small_groups(", "shuffle(", 'file("reports/program_credits.parquet", private=true'),
    mutation_file="job.dana", mutation_before="min: 5", mutation_after="min: 6",
    expected_parquet_path="reports/program_credits.parquet",
    expected_parquet_schema="schema VerifyRow {\n  program: Text\n  headcount: Int\n  credits: Int\n}",
    expected_parquet_types=("text", "int", "int"),
    expected_parquet_rows=((P05_VERIFY_LOCK,), ("program", "headcount", "credits"), ("Keep5", "5", "10"), ("KeepC", "6", "24"), ("KeepD", "7", "35")),
)

P06 = Phase4Task(
    task_id="P06",
    title="Summarized per-person SQLite upsert",
    prompt=(
        'Author job.dana reading db(Campus, "events") (event_id: Int, person_id: Int [pii], '
        "points: Int, key(.event_id)). Group by person_id and summarize event_count = count() "
        'and total_points = sum(.points). Upsert the result into db_upsert(Campus, "person_totals", '
        "key: .person_id, allows: [pii]). Include an offline test asserting the summarized table."
    ),
    policy='allow read db Campus "events" [pii]\nallow write db Campus "person_totals" [pii]\nallow export db Campus "person_totals" [pii]\n',
    lock=(
        "database Campus sqlite\n"
        'table "events" {\n  row [pii]\n  order [pii]\n  event_id: bigint []\n  person_id: bigint [pii, person_id]\n  points: bigint []\n  key(.event_id)\n}\n'
        'table "person_totals" {\n  row [pii]\n  order [pii]\n  person_id: bigint [pii, person_id]\n  event_count: bigint [pii]\n  total_points: bigint [pii]\n  key(.person_id)\n}\n'
    ),
    sqlite_db_name="Campus",
    sqlite_setup=(
        "CREATE TABLE events (event_id BIGINT PRIMARY KEY NOT NULL, person_id BIGINT NOT NULL, points BIGINT NOT NULL);"
        "CREATE TABLE person_totals (person_id BIGINT PRIMARY KEY NOT NULL, event_count BIGINT NOT NULL, total_points BIGINT NOT NULL);"
        "INSERT INTO events VALUES (1, 10, 5), (2, 10, 7), (3, 20, 4), (4, 20, -1), (5, 10, 3);"
        "INSERT INTO person_totals VALUES (10, 1, 1), (30, 2, 9);"
    ),
    needs_export=True,
    reference_files={
        "job.dana": """schema Event { event_id: Int person_id: Int [pii] points: Int key(.event_id) }
source events = db(Campus, "events") as Event
pipeline totals = events |> group_by(.person_id) |> summarize(event_count: count(), total_points: sum(.points))
sink upsert_totals = db_upsert(Campus, "person_totals", key: .person_id, allows: [pii]) from totals
test "per person summary" {
  fake_db(events, table { | event_id | person_id | points | | --- | --- | --- | | 1 | 10 | 5 | | 2 | 10 | 7 | })
  assert table(totals) == table { | person_id | event_count | total_points | | --- | --- | --- | | 10 | 2 | 12 | }
}
"""
    },
    live_inputs={},
    required_explain_substrings=('db(Campus, "events")', "summarize(", 'db_upsert(Campus, "person_totals"'),
    mutation_file="job.dana", mutation_before="sum(.points)", mutation_after="sum(.points + 1)",
    expected_sqlite_query="SELECT person_id, event_count, total_points FROM person_totals ORDER BY person_id",
    expected_sqlite_rows=((10, 3, 15), (20, 2, 3), (30, 2, 9)),
)

P07 = Phase4Task(
    task_id="P07",
    title="Multi-file import with shared helper, pipeline, and dual private sinks",
    prompt=(
        "Author a two-file Dana job using top-level import. Put shared declarations in "
        "common/rules.dana: custom tag billing, schema Invoice (invoice_id: Int, dept: Text, "
        "gross: Decimal [billing], discount: Decimal? [billing], key(.invoice_id)), pure helper "
        "net_amount(gross: Decimal, discount: Decimal?) -> Decimal returning gross - (discount ?? 0.00), "
        "and parameterized pipeline normalized(t: Table(Invoice)) deriving net = net_amount(.gross, .discount) "
        'and keeping .net >= 0.00. In job.dana, import "common/rules.dana", read file("invoices.csv") '
        "as Invoice, apply normalized(invoices.ok), write department counts (dept, invoice_count = count(), "
        'sorted by dept ascending) to private file("reports/dept_counts.csv", private: true, allows: [billing]), '
        "and write full normalized rows (invoice_id, dept, net, sorted by invoice_id ascending) to private "
        'file("reports/invoices.jsonl", private: true, allows: [billing]). Include an offline test in job.dana.'
    ),
    policy=(
        'allow read file "invoices.csv" [billing]\n'
        'allow write file "reports/dept_counts.csv" [billing]\n'
        'allow export file "reports/dept_counts.csv" [billing]\n'
        'allow write file "reports/invoices.jsonl" [billing]\n'
        'allow export file "reports/invoices.jsonl" [billing]\n'
    ),
    lock='file "invoices.csv" {\n  row []\n  order []\n  invoice_id: bigint []\n  dept: text [trusted]\n  gross: numeric [billing]\n  discount: numeric? [billing]\n  key(.invoice_id)\n}\n',
    needs_export=True,
    requires_import=True,
    reference_files={
        "common/rules.dana": """tag billing
schema Invoice {
  invoice_id: Int
  dept: Text
  gross: Decimal [billing]
  discount: Decimal? [billing]
  key(.invoice_id)
}
fn net_amount(gross: Decimal, discount: Decimal?) -> Decimal { gross - (discount ?? 0.00) }
pipeline normalized(t: Table(Invoice)) = t |> derive(net: net_amount(.gross, .discount)) |> where(.net >= 0.00)
""",
        "job.dana": """import "common/rules.dana"
source invoices = file("invoices.csv") as Invoice
pipeline clean = normalized(invoices.ok)
pipeline dept_counts = clean |> group_by(.dept) |> summarize(invoice_count: count()) |> sort(asc(.dept))
pipeline details = clean |> select(.invoice_id, .dept, .net) |> sort(asc(.invoice_id))
sink out_counts = file("reports/dept_counts.csv", private: true, allows: [billing]) from dept_counts
sink out_details = file("reports/invoices.jsonl", private: true, allows: [billing]) from details
test "imported net calculation" {
  fake_file(invoices, table {
    | invoice_id | dept | gross | discount |
    | --- | --- | --- | --- |
    | 1 | "Ops" | 50.00 | 5.00 |
    | 2 | "Ops" | 20.00 | none |
  })
  assert table(dept_counts) == table { | dept | invoice_count | | --- | --- | | "Ops" | 2 | }
  assert table(details) == table { | invoice_id | dept | net | | --- | --- | --- | | 1 | "Ops" | 45.0 | | 2 | "Ops" | 20.0 | }
}
""",
    },
    live_inputs={"invoices.csv": "invoice_id,dept,gross,discount\n10,IT,100.00,15.00\n11,HR,40.00,\n12,IT,10.00,25.00\n13,HR,30.00,30.00\n"},
    required_explain_substrings=('file("invoices.csv")', "summarize(", 'file("reports/dept_counts.csv", private=true', 'file("reports/invoices.jsonl", private=true'),
    mutation_file="common/rules.dana", mutation_before="gross - (discount ?? 0.00)", mutation_after="gross + (discount ?? 0.00)",
    expected_text_files={"reports/dept_counts.csv": (0o600, "dept,invoice_count\nHR,2\nIT,1\n")},
    expected_jsonl_files={"reports/invoices.jsonl": (0o600, ({"invoice_id": 10, "dept": "IT", "net": 85.0}, {"invoice_id": 11, "dept": "HR", "net": 40.0}, {"invoice_id": 13, "dept": "HR", "net": 0.0}))},
)

P08 = Phase4Task(
    task_id="P08",
    title="Regulated roster sync with pseudonymize, anti-join, upsert, and quarantine",
    prompt=(
        "Author job.dana to sync staging/applicants.jsonl (person_id: Int [pii], ssn: Text [pii], "
        'email: Text [pii] requiring .email.contains("@"), cohort: Text, key(.person_id)) into '
        'SQLite db(Campus, "roster") (person_id: Int [pii], ssn_hash: Text [pii], email: Text [pii], '
        "cohort: Text, key(.person_id)). Keep only valid applicants not already in roster via anti_join "
        'on .person_id, trim and lowercase email, trim cohort, pseudonymize .ssn with key: secret("intake_key"), '
        "version: 1, rename ssn_hash: .ssn, select person_id, ssn_hash, email, cohort, and upsert into "
        'db_upsert(Campus, "roster", key: .person_id, allows: [pii]). Write rejected rows from '
        'incoming.bad to private file("reports/rejected_applicants.jsonl", private: true, allows: [pii]). '
        "Include an offline test using fake_file, fake_db, and fake_secret."
    ),
    policy=(
        'allow read file "staging/applicants.jsonl" [pii]\nallow read db Campus "roster" [pii]\n'
        'allow write db Campus "roster" [pii]\nallow export db Campus "roster" [pii]\n'
        'allow write file "reports/rejected_applicants.jsonl" [pii]\nallow export file "reports/rejected_applicants.jsonl" [pii]\n'
        'allow secret "intake_key"\n'
    ),
    lock=(
        "database Campus sqlite\n"
        'table "roster" {\n  row [pii, untrusted]\n  order [pii, untrusted]\n  person_id: bigint [pii, person_id]\n  ssn_hash: text [pii, trusted]\n  email: text [pii, untrusted]\n  cohort: text [trusted]\n  key(.person_id)\n}\n'
        'file "staging/applicants.jsonl" {\n  row [pii]\n  order [pii]\n  person_id: bigint [pii, person_id]\n  ssn: text [pii, trusted]\n  email: text [pii, untrusted]\n  cohort: text [trusted]\n  key(.person_id)\n}\n'
    ),
    sqlite_db_name="Campus",
    sqlite_setup=(
        "CREATE TABLE roster (person_id BIGINT PRIMARY KEY NOT NULL, ssn_hash TEXT NOT NULL, email TEXT NOT NULL, cohort TEXT NOT NULL);"
        "INSERT INTO roster VALUES (1, '1-existinghash', 'old@example.org', 'Fall');"
    ),
    secrets={"intake_key": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"},
    needs_export=True,
    reference_files={
        "job.dana": """schema Applicant { person_id: Int [pii] ssn: Text [pii] email: Text [pii] where .email.contains("@") cohort: Text key(.person_id) }
schema RosterRow { person_id: Int [pii] ssn_hash: Text [pii] email: Text [pii] cohort: Text key(.person_id) }
source incoming = file("staging/applicants.jsonl") as Applicant
source existing = db(Campus, "roster") as RosterRow
pipeline new_members = incoming.ok
  |> anti_join(existing, on: .person_id)
  |> derive(email: .email.trim.lower, cohort: .cohort.trim)
  |> pseudonymize(.ssn, key: secret("intake_key"), version: 1)
  |> rename(ssn_hash: .ssn)
  |> select(.person_id, .ssn_hash, .email, .cohort)
pipeline new_summary = new_members |> select(.person_id, .email, .cohort)
pipeline bad_rows = incoming.bad
sink sync_roster = db_upsert(Campus, "roster", key: .person_id, allows: [pii]) from new_members
sink audit_bad = file("reports/rejected_applicants.jsonl", private: true, allows: [pii]) from bad_rows
test "regulated intake sync" {
  fake_secret("intake_key", "0123456789abcdef0123456789abcdef")
  fake_db(existing, table { | person_id | ssn_hash | email | cohort | | --- | --- | --- | --- | | 1 | "1-existing" | "old@example.org" | "Fall" | })
  fake_file(incoming, table {
    | person_id | ssn | email | cohort |
    | --- | --- | --- | --- |
    | 1 | "111-11-1111" | "dup@example.org" | "Fall" |
    | 2 | "222-22-2222" | " New@Example.Org " | " Spring " |
    | 3 | "333-33-3333" | "invalid-email" | "Spring" |
  })
  assert table(new_summary) == table { | person_id | email | cohort | | --- | --- | --- | | 2 | "new@example.org" | "Spring" | }
  assert table(bad_rows) == table { | line | column | error_kind | | --- | --- | --- | | 3 | "email" | "constraint" | }
}
"""
    },
    live_inputs={
        "staging/applicants.jsonl": "\n".join([
            json.dumps({"person_id": 1, "ssn": "111-11-1111", "email": "dup@example.org", "cohort": "Fall"}),
            json.dumps({"person_id": 2, "ssn": "222-22-2222", "email": " Alice@Example.Org ", "cohort": " Spring "}),
            json.dumps({"person_id": 3, "ssn": "222-22-2222", "email": "bob@example.org", "cohort": "Fall"}),
            json.dumps({"person_id": 4, "ssn": "444-44-4444", "email": "not-an-email", "cohort": "Fall"}),
            json.dumps({"person_id": 5, "ssn": "555-55-5555", "email": "carol@example.org", "cohort": " Winter "}),
        ]) + "\n"
    },
    required_explain_substrings=("join(Anti", "pseudonymize(", "ssn, key=intake_key, v=1", 'db_upsert(Campus, "roster"', 'file("reports/rejected_applicants.jsonl", private=true'),
    mutation_file="job.dana", mutation_before=".email.trim.lower", mutation_after=".email.trim",
    expected_sqlite_query="SELECT person_id, ssn_hash, email, cohort FROM roster ORDER BY person_id",
    expected_sqlite_rows=(
        (1, "EXISTING:1-existinghash", "old@example.org", "Fall"),
        (2, "222-22-2222", "alice@example.org", "Spring"),
        (3, "222-22-2222", "bob@example.org", "Fall"),
        (5, "555-55-5555", "carol@example.org", "Winter"),
    ),
    check_pseudonym_col=1,
    expected_jsonl_files={"reports/rejected_applicants.jsonl": (0o600, ({"line": 4, "column": "email", "error_kind": "constraint"},))},
)

PHASE4_TASKS: tuple[Phase4Task, ...] = (P01, P02, P03, P04, P05, P06, P07, P08)
