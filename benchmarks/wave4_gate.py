#!/usr/bin/env python3
"""Wave 4 exit gate: a new user's first commands on a generated 1 GB CSV.

Generates deterministic order files under `/tmp/dana-wave4-gate`, runs each command
with the release binary as a child process, records wall time and kernel peak RSS
(`os.wait4`), prints one table and exits non-zero when a criterion is missed.
Standard library only.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


REPO_ROOT = Path(__file__).resolve().parent.parent
DANA_BIN = REPO_ROOT / "target" / "release" / "dana"
TYPED_MODULE = REPO_ROOT / "benchmarks" / "wave4_typed.dana"
TIER_NAMES = ("core-v0.1-lean-verified", "core-v1.0-lean-verified", "surface-checked")
DATA_DIR = Path("/tmp/dana-wave4-gate")
WORK_DIR = DATA_DIR / "work"

HEADER = "order_id,customer_id,region,placed_on,placed_at,amount_cents,unit_price,qty,email,zip,note\n"
REGIONS = ["East", "West", "North", "South", "Central", "Pacific", "Mountain", "Gulf"]
NOTES = ["", "", "", "gift", "rush", "fragile"]
MONTH_DAYS = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
DAYS = [
    f"2025-{month:02d}-{day:02d}"
    for month, days in enumerate(MONTH_DAYS, start=1)
    for day in range(1, days + 1)
]

LARGE_BYTES = 1 << 30
SMALL_BYTES = 10 << 20
WIDEN_ROW = 10_500

Q_TIME_FACTOR = 1.5
Q_MEMORY_FACTOR = 3.0
LIMIT_TIME_FACTOR = 2.0
LIMIT_RUNS = 5
INSTANT_MEMORY_FACTOR = 3.0
WALL_BOUNDS_S = {"peek": 15, "diff": 70, "trace": 20, "twin": 140}

GROUP_QUERY = "|> group_by(.region) |> summarize(n: count())"

PII_READ_MODULE = """module PiiRead

schema GateOrder
  order_id: Int
  customer_id: Int
  region: Text
  placed_on: Date
  placed_at: Timestamp
  amount_cents: Int
  unit_price: Decimal
  qty: Int
  email: Text [pii]
  zip: Text
  note: Text?
end

fn main(files: ReadFiles, console: Console) : Result(Int, Text)
  (orders, _bad) = try files.read_csv("small.csv", as: GateOrder)
  console.print_table(orders |> group_by(.region) |> summarize(rev: sum(.amount_cents)))
  Ok(0)
end
"""

ERROR_MAIN_MODULE = """module ErrMain

fn main(console: Console) : Result(Int, Text)
  Error("boom")
end
"""


def order_row(i: int, qty_text: str | None = None) -> str:
    h = (i * 2654435761) & 0xFFFFFFFF
    customer = h % 250_000
    day = DAYS[(h >> 7) % 365]
    second = (h >> 3) % 86_400
    qty = qty_text if qty_text is not None else str(1 + (h >> 11) % 9)
    return (
        f"{i},{customer},{REGIONS[h % 8]},{day},"
        f"{day}T{second // 3600:02d}:{second // 60 % 60:02d}:{second % 60:02d}Z,"
        f"{100 + h % 99_900},{1 + (h >> 5) % 499}.{(h >> 13) % 100:02d},{qty},"
        f"user{customer}@example.com,{(h >> 9) % 100_000:05d},{NOTES[(h >> 17) % 6]}\n"
    )


def write_orders_csv(path: Path, target_bytes: int, widen_row: int | None = None) -> int:
    rows = 0
    size = len(HEADER)
    with open(path, "w", buffering=1 << 20, newline="") as out:
        out.write(HEADER)
        while size < target_bytes:
            chunk = "".join(
                order_row(i, "2.5" if i == widen_row else None)
                for i in range(rows + 1, rows + 10_001)
            )
            out.write(chunk)
            size += len(chunk)
            rows += 10_000
    return rows


def ensure_fixtures() -> dict[str, Path]:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    wanted = {
        "large": (DATA_DIR / "orders_1gb.csv", LARGE_BYTES, None),
        "small": (DATA_DIR / "orders_10mb.csv", SMALL_BYTES, None),
        "widen": (DATA_DIR / "orders_1gb_widen.csv", LARGE_BYTES, WIDEN_ROW),
    }
    for name, (path, target, widen_row) in wanted.items():
        if path.exists() and path.stat().st_size >= target:
            continue
        started = time.monotonic()
        rows = write_orders_csv(path, target, widen_row)
        print(
            f"[fixture] {name}: {rows:,} rows, {path.stat().st_size / 1e6:,.0f} MB "
            f"in {time.monotonic() - started:.1f}s",
            flush=True,
        )
    return {name: spec[0] for name, spec in wanted.items()}


def prepare_work_dir(fixtures: dict[str, Path]) -> None:
    shutil.rmtree(WORK_DIR, ignore_errors=True)
    WORK_DIR.mkdir(parents=True)
    for name in ("large", "small", "widen"):
        os.symlink(fixtures[name], WORK_DIR / f"{name}.csv")
    with open(fixtures["small"]) as src:
        head = [next(src) for _ in range(2_001)]
    (WORK_DIR / "customers.csv").write_text(
        "customer_id,tier\n" + "".join(f"{i},{'gold' if i % 2 else 'silver'}\n" for i in range(250_000))
    )
    edited = list(head)
    edited[10] = edited[10].replace(",East,", ",West,").replace(",North,", ",South,")
    (WORK_DIR / "before.csv").write_text("".join(head))
    (WORK_DIR / "after.csv").write_text("".join(edited[:1] + edited[1:][::-1]))
    (WORK_DIR / "hdr.csv").write_text("Order ID,amount\n1,5\n2,7\n")
    (WORK_DIR / "pii_read.dana").write_text(PII_READ_MODULE)
    (WORK_DIR / "err_main.dana").write_text(ERROR_MAIN_MODULE)
    shutil.copy(TYPED_MODULE, WORK_DIR / "typed.dana")


def measure(args: list[str]) -> dict:
    out_path = DATA_DIR / "child.out"
    err_path = DATA_DIR / "child.err"
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        started = time.monotonic()
        proc = subprocess.Popen(
            [str(DANA_BIN), *args], cwd=WORK_DIR, stdin=subprocess.DEVNULL, stdout=out, stderr=err
        )
        _, status, usage = os.wait4(proc.pid, 0)
        wall = time.monotonic() - started
    return {
        "args": args,
        "code": os.waitstatus_to_exitcode(status),
        "wall": wall,
        "rss_mb": usage.ru_maxrss / 1024.0,
        "stdout": out_path.read_text(errors="replace"),
        "stderr": err_path.read_text(errors="replace"),
    }


def table_lines(res: dict) -> list[str]:
    return [line for line in res["stdout"].splitlines() if line.startswith("|")]


class Gate:
    def __init__(self) -> None:
        self.rows: list[tuple[str, str, str, str, str]] = []
        self.failed = 0
        self.saw_internal_error = False

    def step(
        self,
        label: str,
        args: list[str],
        code: int = 0,
        has: tuple[str, ...] = (),
        any_of: tuple[str, ...] = (),
        lacks: tuple[str, ...] = (),
        runs: int = 1,
    ) -> dict:
        res = min((measure(args) for _ in range(runs)), key=lambda r: r["wall"])
        text = res["stdout"] + res["stderr"]
        problems = []
        if res["code"] != code:
            problems.append(f"exit {res['code']}, expected {code}")
        problems += [f"missing `{s}`" for s in has if s not in text]
        if any_of and not any(s in text for s in any_of):
            problems.append(f"none of {any_of}")
        problems += [f"unexpected `{s}`" for s in lacks if s in text]
        if "E0301" in text:
            self.saw_internal_error = True
            problems.append("reports E0301")
        res["problems"] = problems
        self.record(label, res, problems)
        return res

    def record(self, label: str, res: dict, problems: list[str]) -> None:
        if problems:
            self.failed += 1
            tail = (res["stderr"] or res["stdout"]).strip().splitlines()[-3:]
            print(f"[miss] {label}: {'; '.join(problems)}\n       " + "\n       ".join(tail), flush=True)
        self.rows.append(
            (
                label,
                "dana " + " ".join(res["args"])[:58],
                f"{res['wall']:.2f}",
                f"{res['rss_mb']:.0f}",
                "pass" if not problems else "MISS",
            )
        )

    def bound(self, label: str, ok: bool, detail: str) -> None:
        if not ok:
            self.failed += 1
        self.rows.append((label, detail[:63], "", "", "pass" if ok else "MISS"))

    def print_table(self) -> None:
        widths = [max(len(r[i]) for r in self.rows + [("step", "command", "wall s", "peak MB", "")]) for i in range(5)]
        for row in [("step", "command", "wall s", "peak MB", "result")] + self.rows:
            print("  ".join(cell.ljust(widths[i]) for i, cell in enumerate(row)).rstrip())


def run_gate() -> int:
    g = Gate()

    typed = g.step("typed baseline", ["run", "typed.dana", "--", "large.csv"], has=("East",))
    instant = g.step("#2 q group, 1 GB", ["q", "large.csv", GROUP_QUERY], has=("East",))
    for label, result in (("typed", typed), ("instant", instant)):
        g.bound(
            f"{label} absolute time",
            result["wall"] < 1.0,
            f"{result['wall']:.3f}s < 1.0s",
        )
        g.bound(
            f"{label} absolute memory",
            result["rss_mb"] < 150.0,
            f"{result['rss_mb']:.2f}MB < 150MB",
        )
    g.bound(
        "q time against typed",
        instant["wall"] <= Q_TIME_FACTOR * typed["wall"],
        f"{instant['wall']:.2f}s <= {Q_TIME_FACTOR} x {typed['wall']:.2f}s",
    )
    g.bound(
        "q memory against typed",
        instant["rss_mb"] <= Q_MEMORY_FACTOR * typed["rss_mb"],
        f"{instant['rss_mb']:.0f}MB <= {Q_MEMORY_FACTOR} x {typed['rss_mb']:.0f}MB",
    )
    g.step("q on a widened column (no bound)", ["q", "widen.csv", GROUP_QUERY], has=("East",))

    small_limit = g.step("#2 limit, 10 MB", ["q", "small.csv", "|> limit(10)"], has=("(10 rows",), runs=LIMIT_RUNS)
    large_limit = g.step("#2 limit, 1 GB", ["q", "large.csv", "|> limit(10)"], has=("(10 rows",), runs=LIMIT_RUNS)
    g.bound(
        "limit stops early",
        large_limit["wall"] <= LIMIT_TIME_FACTOR * small_limit["wall"],
        f"{large_limit['wall'] * 1000:.1f}ms <= {LIMIT_TIME_FACTOR} x {small_limit['wall'] * 1000:.1f}ms (fastest of {LIMIT_RUNS})",
    )

    memory_cap = INSTANT_MEMORY_FACTOR * typed["rss_mb"]
    for name, args in [
        ("peek", ["peek", "large.csv"]),
        ("diff", ["diff", "large.csv", "widen.csv", "--key", "order_id"]),
        ("trace", ["trace", "large.csv", "|> where(.qty > 1) |> group_by(.region) |> summarize(n: count())"]),
        ("twin", ["twin", "large.csv", "-o", "large_twin.sqlite"]),
    ]:
        res = g.step(f"{name}, 1 GB", args)
        g.bound(f"{name} memory", res["rss_mb"] <= memory_cap, f"{res['rss_mb']:.0f}MB <= {memory_cap:.0f}MB")
        g.bound(f"{name} time", res["wall"] <= WALL_BOUNDS_S[name], f"{res['wall']:.1f}s <= {WALL_BOUNDS_S[name]}s")

    g.step("#3 tagged read, public output", ["run", "pii_read.dana"], has=("East",))
    g.step("#3 same on the oracle", ["run", "--oracle", "pii_read.dana"], has=("East",))
    g.step("#4 trace on summarize", ["trace", "small.csv", GROUP_QUERY], has=("| 8 |",))
    g.step(
        "#5 timestamp against text",
        ["q", "small.csv", '|> where(.placed_at > "2026-06-01")'],
        code=1,
        has=("E0201", "2026-06-01T00:00:00Z"),
    )
    g.step("#6 #18 twin to a .csv path", ["twin", "small.csv", "-o", "twin.csv"])
    g.step("#6 twin reads back typed", ["q", "twin.csv", "|> where(days_between(.placed_on, .placed_on) == 0) |> count()"])
    zips = g.step("#6 twin zip keeps its format", ["q", "twin.csv", "|> group_by(.zip) |> summarize(n: count()) |> count()"])
    g.bound("#6 twin zip is not constant", zips["stdout"].strip() not in ("", "0", "1"), f"{zips['stdout'].strip()} distinct zip values")
    keys = g.step("#17 twin keeps a unique key", ["q", "twin.csv", "|> group_by(.order_id) |> summarize(n: count()) |> where(.n > 1) |> count()"])
    g.bound("#17 no duplicate keys", keys["stdout"].strip() == "0", f"{keys['stdout'].strip()} duplicated keys")
    g.step("#7 q with a file only", ["q", "small.csv"], has=("order_id",))
    g.step("#7 trailing table method", ["q", "small.csv", "|> where(.qty > 8) |> count()"])
    g.step(
        "#7 second source",
        ["q", "small.csv", "--with", "customers=customers.csv", "|> join_many_to_one(customers, on: .customer_id) |> limit(3)"],
        has=("tier",),
    )
    g.step("#7 bare file opens peek", ["small.csv"], has=("dana peek",))
    g.step("#8 did you mean", ["q", "small.csv", "|> where(.regoin == \"East\")"], code=1, has=("did you mean `.region`",), lacks=("__query_entry",))
    g.step("#8 single quotes", ["q", "small.csv", "|> where(.region == 'East')"], code=1, has=("double quotes",))
    shown = g.step("#9 query to graduate", ["q", "before.csv", "|> group_by(.region) |> summarize(rev: sum(.amount_cents))", "--graduate", "kept.dana"])
    g.step("#9 graduated script checks", ["check", "kept.dana"], any_of=TIER_NAMES)
    g.step("#9 graduated script tests itself", ["test", "kept.dana"])
    kept = g.step("#9 graduated script runs", ["run", "kept.dana"])
    g.bound("#9 same table as the query", table_lines(shown) != [] and table_lines(shown) == table_lines(kept), "graduated output equals `dana q` output")
    g.step("#10 peek shows ISO dates", ["peek", "small.csv"], has=("2025-",), lacks=("date(",))
    g.step("#11 diff orders keys by type", ["diff", "before.csv", "after.csv", "--key", "order_id"], has=("~ key=10:",))
    g.step(
        "#12 join key wording",
        ["q", "small.csv", "--with", "customers=customers.csv", "|> join_one(customers, on: left.customer_id == right.customer_id)"],
        code=1,
        has=("join key `.customer_id` is on both sides", "on: .customer_id"),
        lacks=("non-key",),
    )
    g.step("#14 main returns Error", ["run", "err_main.dana"], code=1, has=("boom",))
    g.step("#15 export formats", ["q", "small.csv", "|> limit(2)", "--format", "csv"], has=("2025-",), lacks=("date(", "float64("))
    g.step("#16 header that is not a name", ["q", "hdr.csv", "|> limit(1)", "--graduate", "hdr.dana"], code=1, has=("Order ID",))
    g.bound("#16 no script written", not (WORK_DIR / "hdr.dana").exists(), "hdr.dana absent")
    g.step("tier of the typed module", ["check", "typed.dana"], any_of=TIER_NAMES)
    g.step("tier of the tagged read", ["check", "pii_read.dana"], any_of=TIER_NAMES)
    g.bound("no internal error", not g.saw_internal_error, "no command reported E0301")

    print()
    g.print_table()
    print(f"\n{'PASS' if g.failed == 0 else f'{g.failed} MISSED'}")
    return 0 if g.failed == 0 else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures-only", action="store_true")
    args = parser.parse_args()

    fixtures = ensure_fixtures()
    if args.fixtures_only:
        return 0
    if not DANA_BIN.exists():
        print(f"missing {DANA_BIN}; run `cargo build --release` first", file=sys.stderr)
        return 2
    prepare_work_dir(fixtures)
    return run_gate()


if __name__ == "__main__":
    sys.exit(main())
