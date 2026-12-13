# Dana roadmap

## Current cycle

The [guarantee ledger](GUARANTEE-LEDGER.md) describes the 0.9.0-alpha implementation. The following milestones track the next cycle. Version targets are provisional. Each boundary needs adversarial review and explicit human approval.

| Milestone | Evidence to collect | Status |
|---|---|---|
| 1.5 · AI authoring effectiveness | Measure [turns to verified completion](EVAL-AGENTS.md), edits, repeated errors and silent wrong answers across models. Improve the guide, tools and diagnostics. Evaluate human oversight separately. | [Live baseline](AGENT-BASELINE.md), [feedback trials](AGENT-FEEDBACK.md), [context recovery](AGENT-RECOVERY.md), [isolated repairs](AGENT-FRAGMENTS.md), [full assignment checks](AGENT-CHECKS.md), [guide trials](AGENT-GUIDE-TRIALS.md) and [payroll repairs](AGENT-LIMITS.md) recorded. [Gemma edit trial](AGENT-EDITS.md) incomplete. [Held-out evaluation](AGENT-HELDOUT.md), [destination follow-ups](AGENT-DESTINATIONS.md) and [output contracts](AGENT-CONTRACTS.md) recorded. Adversarial review and approval pending. |
| 2 · 0.10 · Operate and recover a private job | Reference host deployment, reviewed input and policy versions, persistent classifications, private receipts, release budgets and recovery between destinations. An independent operator completes registrar sync and recovery drills. | Proposed |
| 3 · 0.11 · Composition and parity | Cover combined suppression and shuffle, untrusted file control, observer equivalence and generated differential cases. Publish tested capacity limits. | Proposed |
| 4 · 0.12 beta · Independent value | Held-out tasks across models, comparable restricted SQL and incumbent workflows, timed human review and independent partner use. | Proposed |
| 1.0 decision | External teams repeat, upgrade and recover workflows without maintainer intervention. | Proposed |

### Phase 1.5 work

1. **A · Instrument authoring.** Separate turns, tool calls and edits. Grade drafts independently. Test the loop with scripted agents in CI.
2. **B · Establish the baseline.** Run three model families on the 12 synthetic tasks, three fresh sessions per task. Report verified completion by turn budget and investigate failures. First-draft correctness is descriptive.
3. **C · Reduce wasted turns.** Keep full history and whole-file replacement by default. Use the original prompt and a 4,096-token response limit for comparable runs. The [guide trials](AGENT-GUIDE-TRIALS.md) addressed database fixtures and built-in tags. The [payroll study](AGENT-LIMITS.md) found table width errors. The compiler now marks the offending row and the guide shows multiple columns. Faster repair from the diagnostic alone remains unproven. The cause of the earlier payroll mismatch remains unknown.
4. **D · Check generalization.** The [frozen evaluation](AGENT-HELDOUT.md) verified 51 of 108 original starts. After separate fresh starts for 32 unavailable routes, 59 of 108 verified. Nine missing destinations, two execution failures and two output mismatches passed both author checks in the supplemented results. The [follow-up studies](AGENT-DESTINATIONS.md) support adding a stdout example, stating exact output headers and keeping plan reminders optional. All four original inspection-date requests in the focused retest differed only in the final header field. All four with the exact header verified. The earlier traces cannot establish the same cause. Calibrate Flint’s output limit separately.
5. **E · Check output contracts.** On [eight fresh assignments](AGENT-CONTRACTS.md), precise prose verified 28 of 32 starts and the same requirements as JSON verified 26 of 32. Both formats had a median of three turns on success. The next trial should specify inclusion, exclusion and boundary cases on additional jobs. Keep phase review and human approval open.

Humans control permissions and assess effects. The [timed review](REVIEW-STUDY.md) tests whether a reviewer can identify a changed calculation, population or destination. The [quickstart](QUICKSTART.md) is optional practice. Human programming proficiency is not an authoring criterion.

See the [alpha assessment](plans/2026-12-12-dana-alpha-assessment.md) for the experiments behind this sequence.

## Original 0.8.0 gates

Every row requires its evidence, adversarial review and explicit human approval before the next phase. All six phases are complete and merged on `main` (`0.8.0`, pre-1.0).

| Phase | Deliverable | Required evidence | Status |
|---|---|---|---|
| 0 · Archive and specification | Preserve the original tip on origin as `archive/v0.7` and annotated `v0.7-archive`. Replace implementation with charter, reference, privacy, IR, grammar and three examples. | Clean GCC and Clang `make grammar`, IELR zero conflicts, every example and Dana fence accepted, obsolete imperative forms rejected. Review and sign off before Rust or Lean work. | Complete (PR #39) |
| 1 · Semantics | Fresh zero-crate Rust `src/ir/`, naive row oracle and compact Lean 4 core in `formal/` (aim 3–6k lines). | All four IR theorems without proof holes, assumed results or excluded core cases. Show successful witnesses per operation. Compare canonical bytes from `danacore` and Rust on curated and randomized plans including failures. | Complete (PR #40) |
| 2 · Frontend | Fresh lexer, parser, formatter, resolver, separate type, privacy, integrity, grain and policy checks, table fixtures and offline doubles. Deliver check, format, test and embedded guide. | All examples parse, check, format idempotently and pass offline tests. Pass adversarial privacy, grain and integrity rejections and grammar parity. | Complete (PR #41) |
| 3 · Streaming | Audit and selectively lift only leaf shims, SQLite, delimited, JSON and time code. Build run, pipelined column batches and fresh flat Parquet with real hybrid bit packing, statistics, projection, uncompressed/gzip/zstd. | Lean, oracle and VM agree. Fuzz parsers, test codec interoperability and measure peak RSS on multi-million-row CSV and Parquet at increasing sizes to demonstrate streaming. | Complete (PRs #43–#47; [FFI safety](FFI-SAFETY.md)) |
| 4 · Databases | Audit PostgreSQL, lock verification, schema-sync, infer-schema, parameterized pushdown including multi-row windows, dry-run and explain. | Differential equality across oracle, VM, SQLite and PostgreSQL. Prove paths exercised with plans. Pass preview leak probes. | Complete (PRs #48–#51) |
| 5 · Pilots | MCP firewall, regulated pilots and guide-only AI evaluation. The original pilots included an HTTPS adapter that Phase 0 of the 0.8.1 roadmap removes. | Real WTS-class jobs complete end to end with zero observed privacy leaks and zero external crates. Pre-register a high first-attempt threshold, publish numerator and denominator and meet it. | Complete (PRs #52–#55; [Eval 12/12](EVAL-PHASE5.md)) |

Record exact commands, environments, failures and skipped coverage. A fallback path cannot qualify an unexercised implementation.
