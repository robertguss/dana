# Phase 1.5C · Which guide changes saved repair turns?

12 December 2026 · Nemotron 3 Ultra · 40 live starts on public synthetic jobs

**Keep both guide changes and the original authoring prompt.** Naming the database test fixture saved six turns across six join jobs. Clarifying built-in tags saved seven turns in a separate comparison. Every submitted program passed both author tools on its final revision and passed the independent grader. Ten payroll sessions ran out of output tokens before submitting.

## Verified submissions and work

Each row covers six starts. Counts are cumulative through the indicated turn. Totals include unfinished sessions. Compare adjacent rows within the same trial.

| Assignment and condition | By turn 3 | By 5 | By 20 | Turns | Tool calls | Drafts |
|---|---:|---:|---:|---:|---:|---:|
| Join fixtures · original guide | 0 | 4 | 6 | 32 | 48 | 22 |
| Join fixtures · name `fake_db` | 1 | 6 | 6 | 26 | 36 | 16 |
| Join tags · guide with `fake_db` | 1 | 5 | 6 | 26 | 31 | 13 |
| Join tags · also explain built-in tags | 4 | 6 | 6 | 19 | 22 | 9 |
| Payroll · original prompt | 1 | 1 | 1 | 14 | 16 | 7 |
| Payroll · explicit checks | 0 | 1 | 1 | 17 | 22 | 8 |

In the [fixture comparison](../eval/results/2026-12-12-agent-join-guide.json), the agent used a file fixture on a database source in all six original starts and none of the revised starts. Four pairs took fewer turns with the new guide and two tied. In the [tag comparison](../eval/results/2026-12-12-agent-tag-guide.json), reserved-tag declarations fell from six starts to one. Five pairs took fewer turns and one tied.

**A repeated code often meant the agent had moved on to a different error.** Across both join comparisons, 13 pairs of adjacent drafts repeated `E0101`. None repeated the same labeled category. For example, fixing a reserved tag could expose a bad fixture binding, then an unknown table. A reminder to retry the previous correction would miss that distinction.

| Assignment and condition | Input tokens | Output tokens | Mean seconds per start | Mean seconds excluding local wait |
|---|---:|---:|---:|---:|
| Join fixtures · original guide | 472,482 | 14,792 | 119.4 | 42.1 |
| Join fixtures · name `fake_db` | 376,737 | 11,539 | 90.7 | 29.2 |
| Join tags · guide with `fake_db` | 375,823 | 11,284 | 91.2 | 28.9 |
| Join tags · also explain built-in tags | 268,819 | 8,158 | 80.9 | 31.0 |
| Payroll · original prompt | 195,796 | 33,006 | 108.4 | 95.2 |
| Payroll · explicit checks | 242,032 | 40,527 | 148.7 | 126.1 |

The provider reported zero cost on all 156 responses, including the four exploratory starts outside these tables. Input tokens include conversation history. Time excludes independent grading. Removing the local queue still leaves provider load, network delay and other concurrent work. Despite fewer turns, the revised tag guide took slightly longer per start after removing local wait.

## Why we changed the guide

The [earlier trial](AGENT-CHECKS.md) recorded 15 `E0101` errors on the join assignment. That code covers many unrelated mistakes. We added fixed labels to the independent grader and ran [four fresh starts](../eval/results/2026-12-12-agent-join-probe.json) on the original guide. All four tried to bind a database source with `fake_file`. The [reference](REFERENCE.md#offline-tests) showed that spelling for files and described database fixtures without giving their name. The first change explicitly gives both spellings and asks for separate bindings on a join.

The four starts each had another `E0101` labeled `other`. We expanded the fixed labels before the paired trials. Earlier traces lack diagnostic text and cannot be relabeled. All six starts that ran first in the fixture comparison tried to declare a reserved tag. We chose that as the second change while the remaining starts were in progress. The new [tag guidance](REFERENCE.md#declarations-and-scalar-expressions) distinguishes built-in confidentiality names, custom tags and the integrity annotation `untrusted`. No compiler behavior, policy or grading rule changed.

## Payroll repeat

The [payroll repeat](../eval/results/2026-12-12-agent-payroll-repeat.json) used the same guide, compiler, model ID, instructions and budgets as the earlier comparison. Both prompts led to one verified submission in six starts. The successes came from different pairs. The original prompt used 14 turns and 16 tool calls. The explicit instruction used 17 turns and 22 calls. **Keep the original prompt.** Three successes in three guided starts in the previous experiment did not predict the result here.

All 12 first drafts produced `E0002`. Ten sessions reached the output limit without submitting. The traces cannot identify which parser expectation was missed or why the response budget ran out. The next payroll experiment should record fixed parser categories, then compare the same faulty drafts with 4,096 and 8,192 response tokens. Keep the diagnostic, context and remaining turns fixed. Count verified submissions, time and tokens so a larger allowance has to justify its cost. This does not resolve the earlier wrong payroll output.

## Method and limits

Each comparison used six pairs of fresh starts on one public synthetic assignment with `nvidia/nemotron-3-ultra-550b-a55b:free`. The [paired runner](EVAL-AGENTS.md#compare-changes-to-the-embedded-guide) alternates which condition goes first. One start in each pair finished before the other began. We dispatched up to six pairs per comparison concurrently, and experiments overlapped. All requests shared a local pacing interval of at least 3.15 seconds. We used 20 turns, 40 tool calls, 600 seconds and a requested 4,096 output tokens per response. Each start had a fresh workspace, full history, whole-file writes and no extra reminders.

The two guide trials used the same original system message in both conditions. Each build provided its own guide, tools and grading. The first trial changed only the paragraph about offline tests. The second used the first revision as its control and changed only the paragraph about tags. Its control starts were new. Compare within each trial. The four exploratory starts are separate. The archive records the hashes of the builds and guides. The fixed labels come from the first independent check diagnostic on each revision. A later error may have been hidden by an earlier one.

These tasks were chosen after seeing earlier failures. One model and six repetitions per condition on a known task cannot establish generality. Provider routing and load may vary. The independent grader checks the specified plan and synthetic data, which cannot guarantee correctness on every input. No results from this study count as held-out evidence.

## Verify the counts offline

The archive omits model replies, identifiers from diagnostics, arguments and source. Recompute counts and check pairing, prompts, budgets and guide continuity from the repository root.

```sh
PYTHONPATH=eval python3 -B - <<'PY'
import json
from pathlib import Path
from agent_checks import verify_report
from agent_eval import summary

def read(suffix):
    return json.loads(Path(f"eval/results/2026-12-12-agent-{suffix}.json").read_text())

probe, = read("join-probe")["models"].values()
assert summary(probe["sessions"], 20) == probe["summary"]
previous = None
for suffix in ("payroll-repeat", "join-guide", "tag-guide"):
    report = read(suffix)
    verify_report(report)
    assert not report["simulated"] and report["repeats"] == 6
    if previous:
        assert previous == report["guide_sha256"]
    previous = report.get("candidate_guide_sha256", report["guide_sha256"])
    print(suffix, report["models"][0]["summary"]["verified_pairs"])
PY
```
