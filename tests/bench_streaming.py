from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import time

SCALES = [500_000, 1_000_000, 2_000_000, 5_000_000]


def ru_maxrss_to_mib(ru_maxrss: int) -> float:
    if sys.platform == "darwin":
        return ru_maxrss / (1024.0 * 1024.0)
    return ru_maxrss / 1024.0


def run_measured(cmd: list[str], cwd: Path) -> tuple[float, float]:
    t0 = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    _, status, rusage = os.wait4(proc.pid, 0)
    elapsed = time.monotonic() - t0
    stdout_data = proc.stdout.read() if proc.stdout else b""
    stderr_data = proc.stderr.read() if proc.stderr else b""
    if proc.stdout:
        proc.stdout.close()
    if proc.stderr:
        proc.stderr.close()
    exit_code = os.waitstatus_to_exitcode(status)
    if exit_code != 0:
        raise RuntimeError(
            f"command failed ({exit_code}): {' '.join(cmd)}\n"
            f"stdout={stdout_data.decode('utf-8', 'replace')}\n"
            f"stderr={stderr_data.decode('utf-8', 'replace')}"
        )
    return elapsed, ru_maxrss_to_mib(rusage.ru_maxrss)


def generate_csv_files(work: Path) -> dict[int, Path]:
    paths: dict[int, Path] = {}
    template_lines = [
        f"{i},g{i % 10},{(i % 1000) / 100.0:.2f},{'true' if i % 2 == 0 else 'false'},n{i % 20}\n"
        for i in range(10_000)
    ]
    chunk_block = "".join(template_lines).encode("utf-8")
    max_n = max(SCALES)
    full_csv = work / "in_5000000.csv"
    with full_csv.open("wb") as f:
        f.write(b"id,grp,amount,flag,note\n")
        written = 0
        checkpoints = sorted(SCALES)
        writers = {}
        for scale in checkpoints:
            p = work / f"in_{scale}.csv"
            paths[scale] = p
            if scale != max_n:
                wf = p.open("wb")
                wf.write(b"id,grp,amount,flag,note\n")
                writers[scale] = wf
        while written < max_n:
            f.write(chunk_block)
            for scale, wf in writers.items():
                if written < scale:
                    wf.write(chunk_block)
            written += 10_000
        for wf in writers.values():
            wf.close()
    return paths


def count_csv_data_rows(path: Path) -> int:
    total = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            total += chunk.count(b"\n")
    return total - 1


def measure_stateful_jobs(dana_bin: Path, work: Path) -> None:
    policy = work / "groups.policy"
    lock = work / "groups.lock"
    job = work / "groups.dana"
    policy.write_text('allow read file "rows.csv" []\nallow write file "result.csv" []\n')
    lock.write_text(
        'file "rows.csv" {\n row []\n order []\n id: bigint []\n grp: bigint []\n amount: bigint []\n}\n'
    )
    cases = [
        ("projection", "select(.id, .amount)", "id,amount"),
        ("20 groups", "group_by(.grp) |> summarize(total: sum(.amount))", "grp,total"),
        ("unique groups", "group_by(.id) |> summarize(total: sum(.amount))", "id,total"),
        ("window", "window(partition_by: [.grp], order_by: [desc(.id)], rn: row_number())", "id,grp,amount,rn"),
    ]
    print("Stateful workloads (peak RSS observation, exact output required):")
    for n in (50_000, 250_000):
        with (work / "rows.csv").open("w") as rows:
            rows.write("id,grp,amount\n")
            for i in range(n):
                rows.write(f"{i},{i % 20},{i % 100}\n")
        for name, operation, header in cases:
            job.write_text(
                'schema Row { id: Int grp: Int amount: Int }\n'
                'source s = file("rows.csv") as Row\n'
                f'pipeline p = s.ok |> {operation}\n'
                'sink out = file("result.csv") from p\n'
            )
            elapsed, rss = run_measured(
                [str(dana_bin), "run", str(job), "--root", str(work), "--policy", str(policy), "--lock", str(lock)],
                work,
            )
            result = work / "result.csv"
            with result.open() as rows:
                if rows.readline() != header + "\n":
                    raise AssertionError(f"{name}: wrong header")
                for i in range(20 if name == "20 groups" else n):
                    if name == "20 groups":
                        expected = f"{i},{(40 + i) * (n // 20)}"
                    elif name == "window":
                        expected = f"{i},{i % 20},{i % 100},{n // 20 - i // 20}"
                    else:
                        expected = f"{i},{i % 100}"
                    if rows.readline() != expected + "\n":
                        raise AssertionError(f"{name}: wrong output at row {i + 1}")
                if rows.readline():
                    raise AssertionError(f"{name}: extra output")
            result.unlink()
            print(f"{name:>14} {n:>8} rows {elapsed:>7.3f} s {rss:>7.2f} MiB")


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    subprocess.run(
        ["cargo", "build", "--locked", "--release", "-p", "dana-exec", "--bin", "dana"],
        cwd=str(repo),
        check=True,
    )
    dana_bin = repo / "target" / "release" / "dana"
    if not dana_bin.is_file():
        raise RuntimeError(f"missing release binary at {dana_bin}")

    with tempfile.TemporaryDirectory(prefix="dana_bench_") as td:
        work = Path(td).resolve()
        os.chmod(work, 0o700)

        pol_path = work / "bench.policy"
        pol_path.write_text(
            "".join(
                [
                    "".join(
                        f'allow read file "in_{n}.csv" []\n'
                        f'allow read file "in_{n}.parquet" []\n'
                        f'allow write file "in_{n}.parquet" []\n'
                        f'allow write file "out_{n}.csv" []\n'
                        f'allow write file "out_{n}.parquet" []\n'
                        for n in SCALES
                    )
                ]
            ),
            encoding="utf-8",
        )

        lock_entries = []
        for n in SCALES:
            for ext in ("csv", "parquet"):
                lock_entries.append(
                    f'file "in_{n}.{ext}" {{\n'
                    "  row []\n"
                    "  order []\n"
                    "  id: bigint []\n"
                    "  grp: text [trusted]\n"
                    "  amount: numeric []\n"
                    "  flag: boolean []\n"
                    "  note: text [trusted]\n"
                    "}\n"
                )
        lock_entries.sort()
        lock_path = work / "bench.lock"
        lock_path.write_text("".join(lock_entries), encoding="utf-8")

        csv_inputs = generate_csv_files(work)

        csv_results: list[tuple[int, float, float]] = []
        parq_results: list[tuple[int, float, float]] = []

        for n in SCALES:
            ingest_dana = work / f"ingest_{n}.dana"
            ingest_dana.write_text(
                "schema Row {\n"
                "  id: Int\n"
                "  grp: Text\n"
                "  amount: Decimal\n"
                "  flag: Bool\n"
                "  note: Text\n"
                "}\n"
                f'source s = file("in_{n}.csv") as Row\n'
                "pipeline p = s.ok\n"
                f'sink out = file("in_{n}.parquet") from p\n',
                encoding="utf-8",
            )
            subprocess.run(
                [
                    str(dana_bin),
                    "run",
                    "--root",
                    str(work),
                    "--policy",
                    str(pol_path),
                    "--lock",
                    str(lock_path),
                    "--parquet-compression",
                    "zstd",
                    str(ingest_dana),
                ],
                cwd=str(work),
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
            )

            csv_job = work / f"csv_{n}.dana"
            csv_job.write_text(
                "schema Row {\n"
                "  id: Int\n"
                "  grp: Text\n"
                "  amount: Decimal\n"
                "  flag: Bool\n"
                "  note: Text\n"
                "}\n"
                f'source s = file("in_{n}.csv") as Row\n'
                "pipeline p = s.ok\n"
                "  |> where(.flag)\n"
                "  |> derive(doubled: .amount * 2.0)\n"
                "  |> select(.id, .grp, .doubled)\n"
                f'sink out = file("out_{n}.csv") from p\n',
                encoding="utf-8",
            )
            elapsed_csv, rss_csv = run_measured(
                [
                    str(dana_bin),
                    "run",
                    "--root",
                    str(work),
                    "--policy",
                    str(pol_path),
                    "--lock",
                    str(lock_path),
                    str(csv_job),
                ],
                work,
            )
            out_csv = work / f"out_{n}.csv"
            actual_csv_rows = count_csv_data_rows(out_csv)
            if actual_csv_rows != n // 2:
                raise AssertionError(
                    f"CSV row count mismatch at {n}: expected {n // 2}, got {actual_csv_rows}"
                )
            out_csv.unlink()
            csv_inputs[n].unlink()
            csv_results.append((n, elapsed_csv, rss_csv))

            parq_job = work / f"parq_{n}.dana"
            parq_job.write_text(
                "schema Row {\n"
                "  id: Int\n"
                "  grp: Text\n"
                "  amount: Decimal\n"
                "  flag: Bool\n"
                "  note: Text\n"
                "}\n"
                f'source s = file("in_{n}.parquet") as Row\n'
                "pipeline p = s.ok\n"
                "  |> where(.flag)\n"
                "  |> derive(doubled: .amount * 2.0)\n"
                "  |> select(.id, .grp, .doubled)\n"
                f'sink out = file("out_{n}.parquet") from p\n',
                encoding="utf-8",
            )
            elapsed_parq, rss_parq = run_measured(
                [
                    str(dana_bin),
                    "run",
                    "--root",
                    str(work),
                    "--policy",
                    str(pol_path),
                    "--lock",
                    str(lock_path),
                    "--parquet-compression",
                    "zstd",
                    str(parq_job),
                ],
                work,
            )
            out_parq = work / f"out_{n}.parquet"
            if out_parq.stat().st_size < 12:
                raise AssertionError(f"invalid parquet output size at {n}")
            with out_parq.open("rb") as pf:
                if pf.read(4) != b"PAR1":
                    raise AssertionError("missing PAR1 header")
                pf.seek(-4, os.SEEK_END)
                if pf.read(4) != b"PAR1":
                    raise AssertionError("missing PAR1 footer")
            if n == SCALES[-1]:
                if shutil.which("duckdb"):
                    duck = subprocess.run(
                        [
                            "duckdb",
                            ":memory:",
                            "-csv",
                            "-noheader",
                            "-c",
                            f"SELECT count(*) FROM read_parquet('{out_parq}')",
                        ],
                        capture_output=True,
                        text=True,
                        check=True,
                    )
                    if int(duck.stdout.strip()) != n // 2:
                        raise AssertionError(
                            f"DuckDB row count mismatch at {n}: {duck.stdout.strip()}"
                        )
                elif os.environ.get("DANA_REQUIRE_PARQUET_INTEROP") == "1":
                    raise AssertionError(
                        "DANA_REQUIRE_PARQUET_INTEROP=1 requires duckdb on PATH"
                    )
            out_parq.unlink()
            (work / f"in_{n}.parquet").unlink()
            parq_results.append((n, elapsed_parq, rss_parq))

        print("Streaming Peak RSS Benchmark (dana --release):")
        print(f"{'Rows':>10} | {'CSV Time (s)':>12} | {'CSV RSS (MiB)':>14} | {'Parquet Time (s)':>16} | {'Parquet RSS (MiB)':>17}")
        print("-" * 80)
        for (n, tc, rc), (_, tp, rp) in zip(csv_results, parq_results):
            print(f"{n:>10} | {tc:>12.3f} | {rc:>14.2f} | {tp:>16.3f} | {rp:>17.2f}")

        for label, results in [("CSV", csv_results), ("Parquet", parq_results)]:
            rss_vals = [r for _, _, r in results]
            max_r = max(rss_vals)
            min_r = min(rss_vals)
            if max_r > 128.0:
                raise AssertionError(f"{label} peak RSS exceeded 128 MiB: {max_r:.2f} MiB")
            if max_r > max(min_r * 2.5, min_r + 32.0):
                raise AssertionError(
                    f"{label} memory grew super-linearly: min={min_r:.2f} MiB, max={max_r:.2f} MiB"
                )
        measure_stateful_jobs(dana_bin, work)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
