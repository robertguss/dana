from collections import Counter
from contextlib import contextmanager
import csv
import io
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import socket
import subprocess

from phase5_fixtures import FIXTURES, notes_csv


@contextmanager
def campus(tmp, setup, timeout):
    if not setup:
        yield {}, None
        return

    def pg_bin_dir_complete(initdb_path):
        tools = Path(initdb_path).resolve().parent
        return all((tools / tool).is_file() and os.access(tools / tool, os.X_OK)
                   for tool in ("initdb", "pg_ctl", "postgres", "psql"))

    path_initdb = shutil.which("initdb")
    candidates = [
        *([Path(path_initdb)] if path_initdb else []),
        *sorted(Path("/usr/lib/postgresql").glob("*/bin/initdb"), reverse=True),
        *sorted(Path("/opt/homebrew/opt").glob("postgresql*/bin/initdb"), reverse=True),
        *sorted(Path("/usr/local/opt").glob("postgresql*/bin/initdb"), reverse=True),
    ]
    initdb = next((p for p in candidates if pg_bin_dir_complete(p)), None)
    if not initdb:
        raise FileNotFoundError("PostgreSQL initdb is required")
    tools = Path(initdb).resolve().parent
    data = tmp / "pgdata"
    password = secrets.token_hex(24)
    pwfile = tmp / "pgpass"
    pwfile.write_text(password + "\n")
    pwfile.chmod(0o600)
    env = {k: v for k, v in os.environ.items() if k in ("PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH")}

    def pg(tool, *args):
        return subprocess.run(
            [tools / tool, *args], cwd=tmp, capture_output=True, check=True,
            env=env, timeout=timeout, text=True,
        ).stdout

    pg("initdb", "-D", data, "-U", "grader", "--locale=C", "--encoding=UTF8",
       "--auth=scram-sha-256", f"--pwfile={pwfile}")
    pwfile.unlink()
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        port = str(listener.getsockname()[1])
    with (data / "postgresql.conf").open("a") as config:
        config.write(f"\nlisten_addresses = '127.0.0.1'\nport = {port}\nunix_socket_directories = ''\n")

    def query(sql):
        return pg("psql", "-X", "-w", "-At", "-v", "ON_ERROR_STOP=1", "-h", "127.0.0.1",
                  "-p", port, "-U", "grader", "-d", "postgres", "-c", sql)

    try:
        pg("pg_ctl", "-D", data, "-l", tmp / "postgres.log", "-w", "start")
        env["PGPASSWORD"] = password
        query(setup)
        uri = f"postgres://grader:{password}@127.0.0.1:{port}/postgres?sslmode=disable"
        yield {"DANA_DB_Campus": uri}, query
    finally:
        if (data / "postmaster.pid").exists():
            pg("pg_ctl", "-D", data, "-m", "immediate", "-w", "stop")


def report_matches(path, fixture, env):
    if not path.is_file() or path.stat().st_mode & 0o777 != 0o600:
        return False
    if fixture.parquet:
        import pyarrow.parquet as pq

        table = pq.ParquetFile(path).read()
        columns, *rows = fixture.parquet
        if table.column_names != list(columns) or table.num_rows != len(rows):
            return False
        for actual, expected in zip(zip(*table.to_pydict().values()), rows, strict=True):
            if actual != expected or any(type(a) is not type(b) for a, b in zip(actual, expected)):
                return False
        return True
    if fixture.records:
        records = [json.loads(line) for line in path.read_bytes().splitlines()]
        return json.dumps(records, sort_keys=True) == json.dumps(fixture.records, sort_keys=True)
    return path.read_bytes() == notes_csv(env["DANA_SECRET_pseudo_key"])


STDOUT_DIFFERENCES = {"sections", "header", "last_header_only", "row_count", "order", "cells", "serialization", "malformed"}


def stdout_difference(actual, expected):
    def rows(data):
        stream = io.StringIO(data.decode("utf-8"), newline="")
        return [tuple(row) for row in csv.reader(stream, strict=True)]

    actual, expected = Counter(actual), Counter(expected)
    left, right = list((actual - expected).elements()), list((expected - actual).elements())
    if len(left) != 1 or len(right) != 1:
        return "sections"
    try:
        got, want = rows(left[0]), rows(right[0])
    except (UnicodeDecodeError, csv.Error):
        return "malformed"
    if not got or not want or got[0] != want[0]:
        if (got and want and got[0] and want[0] and got[0][:-1] == want[0][:-1]
                and got[1:] == want[1:]):
            return "last_header_only"
        return "header"
    if len(got) != len(want):
        return "row_count"
    if got == want:
        return "serialization"
    if Counter(got[1:]) == Counter(want[1:]):
        return "order"
    return "cells"


def classify_execution_failure(returncode, stderr_bytes):
    decoded = stderr_bytes.decode("utf-8", errors="replace")
    text = decoded.strip()
    raw_first = " ".join(text.splitlines()[0].split()) if text else f"exit={returncode}"
    scrubbed = re.sub(r"/(?:tmp|var|private|home|Users|mnt)/\S+", "<path>", raw_first)
    first = scrubbed[:160]
    low = decoded.lower()
    if returncode == 0 and stderr_bytes:
        kind = "unexpected_stderr"
    elif "code=duplicate" in low or "execution error: duplicate" in low or "duplicate key" in low:
        kind = "duplicate_key"
    elif "code=decode" in low or "execution error: decode" in low:
        kind = "decode_error"
    elif "code=constraint" in low or "execution error: constraint" in low:
        kind = "constraint_error"
    elif "code=arithmetic" in low or "execution error: arithmetic" in low:
        kind = "arithmetic_error"
    elif "export denied" in low or "--allow-export" in low:
        kind = "export_denied"
    elif "decode" in low or "parquet" in low:
        kind = "decode_error"
    elif "constraint" in low:
        kind = "constraint_error"
    else:
        kind = "runtime_error"
    return f"{kind}: {first}"


def check_outputs(dana, task_id, tmp, source, policy, lock, timeout):
    fixture = FIXTURES[task_id]
    root = tmp / "data"
    root.mkdir(mode=0o700)
    reports = root / "reports"
    reports.mkdir(mode=0o700)
    for name, text in fixture.inputs.items():
        path = root / name
        path.parent.mkdir(mode=0o700, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        path.chmod(0o600)
    args = [dana, "run", source, "--policy", policy, "--lock", lock, "--root", root]
    if fixture.report:
        ledger_dir = tmp / "ledger"
        ledger_dir.mkdir(mode=0o700)
        args.extend(["--allow-export", "--ledger", str(ledger_dir / "dana.ledger")])
    with campus(tmp, fixture.setup, timeout) as (env, query):
        if task_id == "T09":
            env["DANA_SECRET_pseudo_key"] = secrets.token_hex(32)
        run = subprocess.run(args, cwd=tmp, capture_output=True, timeout=timeout, env=env)
        if run.returncode or run.stderr:
            detail = classify_execution_failure(run.returncode, run.stderr)
            return f"execution failed ({detail})", None
        if fixture.stdout:
            sections = re.split(rb"(?m)^== [a-zA-Z_][a-zA-Z_0-9]* ==\n", run.stdout)
            expected = [s.encode() for s in fixture.stdout]
            if sections[0]:
                return "stdout mismatch", "sections"
            if sorted(sections[1:]) != sorted(expected):
                return "stdout mismatch", stdout_difference(sections[1:], expected)
        elif run.stdout != b"ok\n":
            return "stdout mismatch", None
        if fixture.report and not report_matches(reports / fixture.report, fixture, env):
            return "report mismatch", None
        if task_id == "T05":
            roster = json.loads(query("SELECT json_agg(roster ORDER BY person_id) FROM roster"))
            changes = query("SELECT action,id FROM changes ORDER BY id")
            if roster != [
                dict(person_id=1, email="original@example.org"),
                dict(person_id=3, email="a@b"),
                dict(person_id=5, email="new@example.org"),
                dict(person_id=7, email="keep@example.org"),
            ] or changes != "INSERT|3\nINSERT|5\n":
                return "database mismatch", None
    return "", None
