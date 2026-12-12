# Can a second person spot the wrong job?

## Facilitator protocol · Phase 1.5

Use a reviewer who understands tabular data and has never seen these cases, the answer key or the example solutions. Record prior Dana experience. Run this exercise **before** the [quickstart](QUICKSTART.md), which teaches some of the same examples. Ask for consent to record decisions, explanations and elapsed time. Use an anonymous session ID and keep all responses private.

### Prepare one packet per person

From a clean checkout with the [build prerequisites](QUICKSTART.md) and Python 3.10+ installed, record the commit and run the following commands.

```sh
git rev-parse HEAD
cargo build --locked -p dana-exec --bin dana
python3 -B eval/review_study.py prepare build/review-01
```

Keep the directory and its key. Give the reviewer **only** a copy of `review.py` in an empty writable directory. Use a new directory for each session. The cases are public in the repository, so someone who has read the generator can only rehearse.

The [generator](../eval/review_study.py) shuffles six proposals based on expenses, enrollment and registrar sync. Each includes the request, synthetic source without author tests and an excerpt from the actual checked plan. The temporary exercise policy permits both possible routing choices. Passing a host permission check alone cannot settle whether a destination matches the request. Generation uses only `dana explain` with the example lock. It never runs a proposed job or modifies the example policy.

### Give the reviewer these instructions

> Run `python3 -I review.py` in a terminal with scrollback. You only need Python 3.10 or later. Review each proposal independently, using just what the program shows. Choose one answer, then cite the expression or path and explain its effect in your own words. Use no real names or records. The clock starts when you reveal a request and stops at your first valid decision. Take breaks between requests. Return the single responses JSON file when done. Tell the facilitator about interruptions, prior exposure or any help you received.

The [runner](../eval/review_runner.py) works offline. It gives no feedback during the trial. An interrupted run leaves an incomplete file and cannot overwrite an earlier response. Record it as incomplete. A retry after exposure counts as practice.

### Score and inspect the evidence

Place the returned file alongside its key. Run this command with exactly one response file in the directory.

```sh
python3 -B eval/review_study.py score build/review-01/key.json build/review-01/responses-*.json
```

The report pairs each answer with the expected explanation and checked digest in presentation order. Review the notes before counting a detection. A correct label alone may be a guess. Require the reviewer to locate the relevant operation or destination and explain the consequence. Retain both the raw score and your judgment. Session and case IDs catch accidental mix-ups. The local clock and responses rely on the participant's cooperation.

Record the following for each first attempt.

- Commit, session ID, prior experience, interruptions, assistance and completion status.
- Verified detections out of three, with decision time in milliseconds for each change. Record which calculation, population or destination mistakes were accepted as matching, assigned another category or marked unsure.
- False alarms among the three matching proposals, uncertainty on controls, median decision time across all six and any correct labels without supporting evidence.
- Time to complete the quickstart from a clean setup, commands that failed, workarounds and any author help. Record this separately from review time.

The milestone calls for an independent reviewer to identify all three changes and complete the quickstart unassisted. Report every miss and investigate the confusing step before trying fresh cases. There is no agreed speed threshold. This small exercise cannot establish comparative speed against SQL or estimate the error rate on unseen workloads. It does not grant export authority or replace adversarial review and human phase approval.

Run `python3 -B eval/review_study.py self-test` after building Dana to rehearse the packet and scoring paths with simulated answers. This is also part of `make check-phase5`. Simulations provide no human trial evidence.
