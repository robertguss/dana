import json
import secrets
import time
from pathlib import Path
from textwrap import fill

CHOICES = ("matches", "calculation", "population", "destination", "unsure")


def ask(prompt, valid):
    while True:
        answer = input(prompt).strip()
        if valid(answer):
            return answer


def review(session, cases):
    path = Path(__file__).with_name(f"responses-{session}.json")
    print("Dana  /  Independent review")
    print("Compare each request with its checked plan.")
    print("All jobs pass static checks. Each has at most one mismatch.")
    print("Calculation means a wrong value. Population means the wrong records")
    print("are included or rejected. Destination means output goes to the wrong place.")
    print("Choose matches if the proposal fulfills the request, or unsure if in doubt.")
    print("The checked plan shows exact thresholds, patterns, limits, releases, and sinks.")
    print("Enter 1-5 to decide from the plan, or enter s to inspect raw .dana source first.")
    print("The timer runs from reveal to decision. Then explain your choice.")
    print("Use only the exercise. Do not enter names or real data.")
    print("Leave this window open through the final case. Nothing is sent.")
    answers = []
    try:
        with path.open("x", encoding="utf-8") as out:
            for i, case in enumerate(cases, 1):
                input(f"\n{i} / {len(cases)}    Press Enter to reveal the next request. ")
                start = time.monotonic_ns()
                viewed_source = False
                print("\nREQUEST\n" + fill(case["request"], 78))
                print("\nCHECKED PLAN (concrete constants)\n" + case["plan"])
                print("\n" + "   ".join(f"{n} {c}" for n, c in enumerate(CHOICES, 1)))
                while True:
                    prompt = (
                        "Decision [1-5] > "
                        if viewed_source
                        else "Decision [1-5, or s for source] > "
                    )
                    valid = (
                        (lambda s: s in ("1", "2", "3", "4", "5"))
                        if viewed_source
                        else (lambda s: s in ("1", "2", "3", "4", "5", "s", "S"))
                    )
                    choice = ask(prompt, valid)
                    if choice.lower() == "s":
                        viewed_source = True
                        print("\nPROPOSAL (.dana source)\n" + case["source"])
                        continue
                    break
                elapsed = (time.monotonic_ns() - start) // 1_000_000
                note = ask(
                    "Cite the expression or path and its effect (1-500 characters) > ",
                    lambda s: 1 <= len(s) <= 500 and s.isprintable(),
                )
                answers.append(
                    dict(
                        id=case["id"],
                        decision=CHOICES[int(choice) - 1],
                        ms=elapsed,
                        viewed_source=viewed_source,
                        note=note,
                    )
                )
            json.dump(
                dict(session=session, submission_id=secrets.token_hex(8), answers=answers),
                out,
                indent=2,
            )
    except FileExistsError:
        raise SystemExit("A response file already exists. Ask for a fresh packet.")
    except (EOFError, KeyboardInterrupt):
        raise SystemExit("Incomplete session. Ask for a fresh packet.")
    print(f"\nDone. Return only {path.name} to the facilitator.")
