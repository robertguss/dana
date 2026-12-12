import json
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
    print("Compare each request with the proposed job and its checked plan.")
    print("All jobs pass static checks. Each has at most one mismatch.")
    print("Calculation means a wrong value. Population means the wrong records")
    print("are included or rejected. Destination means output goes to the wrong place.")
    print("Choose matches if the proposal fulfills the request, or unsure if in doubt.")
    print("Typed placeholders hide constants. Check the source for exact values.")
    print("The timer runs from reveal to decision. Then explain your choice.")
    print("Use only the exercise. Do not enter names or real data.")
    print("Leave this window open through the final case. Nothing is sent.")
    answers = []
    try:
        with path.open("x", encoding="utf-8") as out:
            for i, case in enumerate(cases, 1):
                input(f"\n{i} / {len(cases)}    Press Enter to reveal the next request. ")
                start = time.monotonic_ns()
                print("\nREQUEST\n" + fill(case["request"], 78))
                print("\nPROPOSAL\n" + case["source"])
                print("CHECKED PLAN (excerpt)\n" + case["plan"])
                print("\n" + "   ".join(f"{n} {c}" for n, c in enumerate(CHOICES, 1)))
                choice = ask("Decision [1-5] > ", lambda s: s in ("1", "2", "3", "4", "5"))
                elapsed = (time.monotonic_ns() - start) // 1_000_000
                note = ask("Cite the expression or path and its effect (1-500 characters) > ",
                           lambda s: 1 <= len(s) <= 500 and s.isprintable())
                answers.append(dict(id=case["id"], decision=CHOICES[int(choice) - 1],
                                    ms=elapsed, note=note))
            json.dump(dict(session=session, answers=answers), out, indent=2)
    except FileExistsError:
        raise SystemExit("A response file already exists. Ask for a fresh packet.")
    except (EOFError, KeyboardInterrupt):
        raise SystemExit("Incomplete session. Ask for a fresh packet.")
    print(f"\nDone. Return only {path.name} to the facilitator.")
