from contextlib import contextmanager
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

    candidates = sorted(Path("/usr/lib/postgresql").glob("*/bin/initdb"), reverse=True)
    initdb = shutil.which("initdb") or next(iter(candidates), None)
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
        args.append("--allow-export")
    with campus(tmp, fixture.setup, timeout) as (env, query):
        if task_id == "T09":
            env["DANA_SECRET_pseudo_key"] = secrets.token_hex(32)
        run = subprocess.run(args, cwd=tmp, capture_output=True, timeout=timeout, env=env)
        if run.returncode or run.stderr:
            return "execution failed"
        if fixture.stdout:
            sections = re.split(rb"(?m)^== [a-zA-Z_][a-zA-Z_0-9]* ==\n", run.stdout)
            if sections[0] or sorted(sections[1:]) != sorted(s.encode() for s in fixture.stdout):
                return "stdout mismatch"
        elif run.stdout != b"ok\n":
            return "stdout mismatch"
        if fixture.report and not report_matches(reports / fixture.report, fixture, env):
            return "report mismatch"
        if task_id == "T05":
            roster = json.loads(query("SELECT json_agg(roster ORDER BY person_id) FROM roster"))
            changes = query("SELECT action,id FROM changes ORDER BY id")
            if roster != [
                dict(person_id=1, email="original@example.org"),
                dict(person_id=3, email="a@b"),
                dict(person_id=5, email="new@example.org"),
                dict(person_id=7, email="keep@example.org"),
            ] or changes != "INSERT|3\nINSERT|5\n":
                return "database mismatch"
    return ""
