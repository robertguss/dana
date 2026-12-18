# One typed core, wire version 2.1

This is the implementation contract for the shared wire IR in Rust `crates/dana-core/src/ir/` and Lean `formal/`. The frontend lowers to typed IR, and the Core IR checker independently verifies it. The row oracle evaluates the IR directly. SQL planning and the batch VM consume the same representation. The authored frontend maps checker failures to source spans. Live jobs and authored offline fixtures use the same batch executor. Fast paths must preserve logical semantics, including source admission and failure behavior. The [guarantee ledger](GUARANTEE-LEDGER.md) tracks tested parity and remaining gaps.

## Canonical encoding

The following algebra doubles as the exhaustive positional wire schema. Lowercase words in constructor position are literal ASCII atoms. Capitalized metavariables stand for their defined encodings. A vertical bar separates alternatives. `[X]` means a parenthesized ordered sequence of zero or more X, without brackets or a count. `?X` is `()` or `(X)`. Products use exactly the parentheses shown. Names N and arbitrary strings S are double-quoted UTF-8, without normalization. Escape quote and backslash with backslash, C0 and DEL as lowercase four-digit backslash-u escapes, all else verbatim. No alternative escapes. Natural U and signed Z are base ten without plus, leading zeroes or negative zero. B is atom true or false. Hex H is a quoted lowercase even-length hex string. Separate siblings by one ASCII space. No inner padding or other whitespace. Exactly one LF terminates each top-level message. Reject invalid UTF-8, unknown versions, trailing bytes, duplicate bindings, noncanonical encodings and out-of-range values. Compare bytes after decode and re-encode. Sort sets by unsigned lexicographic encoded element bytes and remove duplicates before encoding. Preserve schema, expression, row, sink and argument order. No host debug printing, locations, pointers or caches.

```text
ScalarTy = (Base B)
Base = int | decimal | float | bool | text | bytes | date | timestamp | duration
Value = (ScalarTy Payload)
Payload = none | Z | H | B | S
TagSet = [N]
Trust = trusted | untrusted
Label = (TagSet Trust)
Key = [N]
Grain = ([Key] B)
Risk = current | fanned-out | non-additive
Origin = (U U [N])
ColGrain = (Risk [Origin])
Gen = raw | bucketed | coarsened | rounded
Field = (N ScalarTy Label ColGrain Gen)
TableTy = ([Field] Label Label Grain Label)
SourceTy = (Adapter TableTy ?TableTy)
SinkTy = (Destination TableTy TagSet)
```

Scalar flag means nullable. Absent needs it. Int uses Z, Decimal signed scaled coefficient Z, Float H of eight big-endian IEEE bytes (finite, positive zero only), Bool B, Text S, Bytes H, Date Z days since 1970-01-01, Timestamp Z UTC microseconds since that epoch, Duration Z microseconds. Enforce reference bounds. TagSet, minimal keys, key members and origins are sets here. Operational column lists below retain order. Grain flag is atMostOne. Origin names the introducing plan index, stream identifier (0 on fresh introductions; shifted on the right input of join and union and canonically renumbered to 0..k-1 across output fields), and ordered surviving determinant names (empty if unavailable). Gen records direct generalization provenance (`bucket`, `coarsen`, `.round_to`, or `raw`) so suppression clearance checks in Lean are self-contained. Reconstruct full ancestry and equality witnesses by induction over the checked graph. An empty determinant alone never proves recovery. Table labels after fields are membership, order and outcome in that order. Source tables are accepted and optional quarantine. Sink carries expected input and explicit allows.

## Pure expressions

```text
Expr = (e ScalarTy Label Label ColGrain Term)
Term = (lit Value) | (field N) | (if Expr Expr Expr)
     | (un Unary Expr) | (bin Binary Expr Expr)
     | (ter Ternary Expr Expr Expr)
     | (interpolate S [(Expr S)])
     | (bucket Expr U) | (round Expr U)
Unary = neg | not | trim | lower | upper | len | empty | coarsen
      | year | month | day | hour | dow | to-date
      | abs | floor | ceil | validate-token | (validate-pattern S)
      | to-decimal | to-int | to-float
      | try-parse-int | try-parse-decimal | try-parse-float
      | try-parse-bool | try-parse-date | try-parse-timestamp
Binary = mul | div | mod | add | sub | eq | ne | lt | le | gt | ge
       | and | or | default | contains | starts-with | ends-with
Ternary = replace | slice | split
```

Labels are value and possible failure. Closed expressions use empty row context. Constants start with empty origins, acquiring current row identity when materialized. Inline pure helpers by capture-free substitution with call-by-need argument semantics. Expand parameterized pipelines at actual types. Resolve aliases once. Interpolation stores prefix then expression/suffix pairs. Preserve evaluation order, laziness and optional lifting from the reference. The wire names neg, sub, mul, div, add, eq, ne, lt, le, gt, ge and default denote unary minus, subtraction, multiplication, division, addition, the six comparisons in reference order and optional fallback respectively. There is no separate expression language inside an aggregate, constraint or assertion.

## Typed plans and boundaries

```text
Program = (dana-ir 2.1 TagSet [Source] [Plan] [Sink] [Test])
Source = (N SourceTy [Column] [Key])
Column = (N S ScalarTy Label Risk B ?Expr)
Adapter = (db N S) | (file S ExtraColumns)
ExtraColumns = reject | ignore | quarantine
Destination = stdout | (file S B B) | (db-upsert N S [N])
Sink = (N SinkTy U)
Plan = (p TableTy Op)
Op = (read U Arm)
   | (where U Expr) | (select U [N]) | (drop U [N])
   | (rename U [(N N)]) | (derive U [(N Expr)])
   | (sort U [Order]) | (limit U U) | (distinct U) | (dedupe U [N])
   | (join Kind U U [N]) | (union U U)
   | (summarize U [N] [(N Agg)]) | (window U [N] [Order] [(N Win)])
   | (wider U N N [N]) | (longer U [N] N N)
   | (redact U [N]) | (pseudonymize U N S U)
   | (groups PlanIdx Threshold N Mode) | (cells PlanIdx Threshold N [N])
   | (shuffle U) | (declassify U N S)
PlanIdx = U
Threshold = U
Arm = ok | bad
Order = (asc N) | (desc N)
Kind = one | many-to-one | many | left-one | left-many-to-one | left-many | semi | anti
Agg = (count) | (count-distinct Expr) | (count-if Expr) | (sum Expr)
    | (mean Expr) | (stddev Expr) | (variance Expr) | (min Expr)
    | (max Expr) | (median Expr) | (percentile Expr Z)
Win = (lag Expr) | (lead Expr) | (row-number) | (rank)
    | (running-sum Expr) | (rolling-mean Expr U)
Mode = drop | mask
Test = (S [Fake] [Assertion])
Fake = (rows U [[Expr]]) | (secret S S)
Assertion = (assert Expr) | (equal U [[Expr]])
```

Program tags include built-ins and declared confidentiality names. Source, sink and test lists follow declaration order. Column stores logical name, raw name, scalar type, effective lock+schema label, initial base grain (`current` or `non-additive` from `schema.lock`), host-certified `person_id` flag `B`, and optional constraint. Source table labels include `schema.lock` `row` and `order` floors. Validate those against the pinned host snapshot before invoking either evaluator. Read outcomes include admission failures. Adapter strings follow surface argument order. File destination flags are private then sanitize. Sink final U indexes plan. Read indexes source (DB uses ok). Other leading U / `PlanIdx` operands reference earlier plans, zero-based. Join and union take left then right indices. Rename pairs are new then old. Summarize fuses optional grouping, empty list global. Percentile Z is scaled Decimal. Window stores partition then order. Pivot, release and threshold arguments follow reference order, inserting defaults. Suppression `PlanIdx` points directly to summarize and accesses its input witnesses; `Threshold` is the positive minimum `k`. Fake indices address sources. Equal addresses a plan. Check table headers then encode cells in schema order. Fixtures contain synthetic values only.

Number nodes by first completed visit in depth-first left-to-right traversal of sinks, then assertions, then remaining closed pipelines in declaration order. Share repeated references to the same declaration at the same actual plan indices, including reads per source arm. Emit distinct written operations separately. Check unused templates at declared types. No unresolved parameters on wire. Validate arities, nonempty lists, defaults, names, key evidence, types, labels, origins, approvals and all side conditions by recomputation. Mismatched annotations fail. No trusted caller-supplied proof flags.

Example of an entire closed message (the code block's final newline belongs to it):

```text
(dana-ir 2.1 ("ferpa" "financial" "health" "pii" "secret") () () () (("truth" () ((assert (e (bool false) (() trusted) (() trusted) (current ()) (lit ((bool false) true))))))))
```

## Evaluation and parity

The MAC preimage uses the same tuple encoding and terminating LF, with atom pseudonym, U version, N field and Value. Hash the complete bytes.

Use the [reference](REFERENCE.md) as the denotation of every constructor and [privacy](PRIVACY.md) as its typing and release judgment. Evaluate finite ordered bags, with hidden row identities, contributor multisets and outcome dependencies. Input adapters supply framed records in logical order. Pure admission checks shape, decoded domains, predicates and keys, routing invalid rows per source. A driver may report framing failure separately. Model all pure operators, including errors, actual threshold sets, complementary masking, validated transitions, named releases and interpreted sink intents. Effects are ordered typed requests. Physical execution is separate. Cryptographic primitives take a fixed host interpretation, compared on shared test vectors. Shuffle consumes a supplied bijection of indices checked for exact coverage. No unsupported-case success, blanket failure or proof escape.

Differential envelopes use the same codec. Keep these private to synthetic verification.

```text
Request = (eval 2.1 Program Context Environment [Environment])
Environment = ([Input] [(PlanIdx U [U])] [MacEntry])
MacEntry = (S U N Value H)
Context = (U B B [Grant] [(PlanIdx S TagSet)] [(PlanIdx [N])])
Target = (file S) | (db N S)
Grant = (allow-read Target TagSet)
      | (allow-write Target TagSet)
      | (allow-export Target TagSet)
      | (allow-secret S)
Input = (rows-input U [Record])
Record = (row [Value]) | (invalid S S)
Result = (ok 2.1 [(U [[Value]])] [Intent] [B]) | (error 2.1 Code Label)
Intent = (U [[Value]])
Code = invalid | denied | shape | decode | constraint | duplicate | arithmetic
     | validation | pivot | assertion
```

Context gives effective minimum, manual prohibition, export switch, typed host grants keyed by `Target`, approved releases `(PlanIdx, reason, tags)`, and host-approved genuinely coarser generalized grouping keys `(PlanIdx, [col])` after host verification. The host first verifies `schema.lock` floors, destination permissions, release bindings and credentials against the program. Pass only the resulting effective grants. Sort grants, approvals, coarser-domain entries, shuffle entries and `MacEntry` sets canonically. Each source needs one `rows-input` in index order. A mismatched index yields `invalid`. Invalid gives logical column and shape/decode code. Never supply already accepted constraint verdicts. The first environment supplies live synthetic inputs. Each remaining environment in test order supplies exactly its accessed fake sources in source index order (plus `MacEntry` digests computed by the harness from `Fake.secret` keys) and identity test permutations. Check `rows-input` against evaluated `Fake.rows` fixtures. Environment tails supply: (1) shuffle permutations keyed by `(PlanIdx, bag_length)` mapping each evaluated bag size to a checked bijection `[U]` on `0..n-1` (independent of hidden row counts across compared runs), and (2) keyed PRF digests `MacEntry = (key_name, version, field, typed_value, 32-byte_digest)` independent of row index, rejecting duplicate conflicting keys or missing entries. Production computes MACs privately. Compare deterministic pure results on identical environments. Results list all closed plans in index order, intents by sink index and one conjunction per test. Live execution (`execute_live_program`) and SQL pushdown (`analyze_program`) evaluate only sink-reachable plans (`sink_steps`), whereas `oracle::eval` and Lean evaluate all closed plans. Evaluate only assertion dependencies and their simulated sink projections within each test. First failure wins in check, source, plan, sink, test order, then row and argument order. Map malformed wire to invalid, authority to denied, key collision to duplicate, token failure to validation, invalid pivot to pivot and failed expectation to assertion. Static rejection has bottom outcome when independent of data.

Host approval digest is SHA-256 over the canonical Program message with conservative pre-clearance annotations (all requested release nodes retained, no discretionary subtraction, mandatory constant erasure applied). Compute before checking destination admissibility, then recompute annotations under actual approvals. Require a separate immutable host binding of digest to versions, destinations, credential identities, review budget and policy snapshot. Never hash secrets into agent-visible output.

## Lean 4 proof obligations and coverage

Write Γ ⊢ P : T for successful independent checking under fixed policy, `schema.lock` and primitive contracts. E ⊨ Γ supplies well-formed finite input domains, validated host identities and primitive interpretations. Eval includes rejection and success, with explicit observable projections even on rejection. Require constructive success examples on every constructor and meaningful rejection cases. The four statements below specify the intended obligations. The audited Lean statements define the precise scope of the current proofs.

| Lean theorem | Scope in the current model |
|---|---|
| [`schema_soundness`](../formal/DanaCore/Soundness.lean) | Typed evaluated bags, specified rejection and conforming successful intents under a successful check, compatible test count and successful source preparation. `ExtraColumns` is encoded/parsed on Wire 2.1 only and is not modeled in Lean evaluation or theorems. |
| [`confidentiality`](../formal/DanaCore/Confidentiality.lean), [`released_observer_noninterference`](../formal/DanaCore/Confidentiality.lean), [`coupled_released_observer_noninterference`](../formal/DanaCore/Confidentiality.lean) | Relations between observations and authorized release views, including termination-insensitive non-interference for `observeReleased` over `.ok` runs using per-sink `sinkResidualOutcome` and requiring `ctx.exportEnabled` whenever `jobOutcome` is protected (keeping errors withheld under `jobOutcome`). Premises include prepared sources, low-equivalent inputs and fixed MAC inputs. `released_observer_noninterference` covers deterministic (non-shuffled) releases under `noShuffleOrderClear`; `coupled_released_observer_noninterference` unifies schedule coupling (`shuffle_schedule_coupling_released` + `bag_independent_of_non_ancestor_perms`) with released-observer non-interference under `noShuffleInReleaseAncestors`, proving uniform schedule equivalence for `suppress_small_groups(drop) \|> shuffle() \|> public_file` and other post-release or independent-branch shuffles when all schedules succeed with matching release traces. |
| [`integrity`](../formal/DanaCore/Integrity.lean) | Safety of modeled executions, including integrity discharge for non-null `validate-token`, non-null `validate-pattern`, and non-null `try-parse-*` (discharging the full `Option<T>` domain including parse-failure `none` via generalized `Payload` validation events in `exprValidations`, while nullable `Text?` inputs preserve `Untrusted`). Equality of interpreting behavior assumes trusted control, conforming DB inputs, and matching constraint, validation and plan traces, in addition to the paired-input premises. |
| [`grain_soundness`](../formal/DanaCore/Grain.lean) | Evaluated key uniqueness and singleton bounds, valid contributor history and bounds for checked reductions on live and offline evaluated prefixes with the stated preparation premises. |

1. **Schema and type soundness.** Γ ⊢ P : T ∧ E ⊨ Γ implies Eval(P,E) yields either a specified labeled domain failure or values V with V ⊨ T. At every successful subderivation, each row has exactly the ordered fields, scalar domains and optionality inferred, quarantine has its declared shape and every intent satisfies its destination contract. Prove progress on valid defined inputs, including every pure operator. No stuck or unmodeled outcome.
2. **Confidentiality non-interference modulo release.** For any tag clearance L, define low equality by matching public metadata, hiding tables with R.C ⊈ L, deleting fields with F.C ⊈ L, and comparing remaining sequences when O.C ⊆ L or bags otherwise. Apply equivalent outcome erasure and include visible failure, intent occurrence and rendered transcript. If E₁ ≈L E₂ and the two explicitly authorized release traces visible at L agree, then ObsL(Eval(P,E₁)) = ObsL(Eval(P,E₂)) for deterministic operations, equality in distribution under independent uniform shuffle. Couple by visible bag bijections when order is hidden. Release trace contains only exact approved projections at their release points, never entire inputs or final outputs by fiat. With no approvals it is empty. The agent has **L = ∅**, irrespective of integrity.
3. **Integrity non-interference modulo validation.** Hold trusted input projections, policy and primitive environment equal. Vary all Untrusted payloads, membership and ordering. Every influence path into an interpreting argument or its control must cross an authorized domain validator at that exact position: non-null `validate-token` / `validate-pattern` (requiring validation success) or non-null `try-parse-*` (discharging the full `Option<T>` result domain by recording both parsed values and parse-failure `none` as explicit validation events in `exprValidations`, whereas nullable `Text?` inputs preserve `Untrusted`). Formally, equal ordered validation events (target, canonical `Option<T>` / token result and authorized transition) imply equal interpreting traces (occurrence, target, syntax, interpreted arguments). The interpreting trace consists of interpreting sink intents. Every emitted intent must satisfy the target predicate. Bound data slots are opaque to interpretation. Include rejection and absence of effects. Thus an unvalidated conditional effect cannot pass by validating only its payload. Prove by dependency induction, independently of L.
4. **Semantic grain soundness.** For each successful subplan with evaluated bag Q of indexed occurrences, every inferred key K satisfies ∀i,j∈Q, Qᵢ[K]=Qⱼ[K] ⇒ i=j. Singleton implies |Q|≤1. Equip each measure dependency with the multiset of contributing base occurrence IDs, preserving IDs across aliases and copies (deduplicating within-row operand occurrence merges). Fresh row counts use the counted occurrence domain explicitly. Track per-origin stream IDs (`stream: 0` on fresh introductions, right-shifted and bijectively canonicalized across `join` and `union`), proving pairwise stream alignment (`alignedFields`) on `Current` fields so intra-row expressions with stream-coherent origins (`o₁.plan = o₂.plan ⇒ o₁.stream = o₂.stream`, excluding variable division), disjoint-source `union`, same-source `union |> dedupe_by` on identical certified `(domain, orig_key)` paths, and re-summed `count_if` preserve multiplicity ≤1. For each accepted repetition-sensitive reduction, each actual group or window frame G and each additive origin domain d, let m(d,u,G)=Σᵢ∈G multiplicity(u, lineageᵈ(i)) over contributing nonabsent inputs. Prove ∀u, m(d,u,G)≤1, including recursively combined additive totals. Current certifies this bound over its eligible input bag. FannedOut and NonAdditive supply no such reduction permission. In the join induction a left occurrence contributes exactly its matching right multiplicity (max with one on left extension), symmetrically on matched right, and zero or one on existence filters. Use uniqueness to bound this number, prove partition disjointness, padding exclusion and dedupe recovery on evaluated witnesses. Never replace duplicate lineage across rows with a set before counting. This proves absence of the specified accidental repetition, without claiming business correctness.

Interpretation includes pre-bound sink targets and their interpreting arguments. Data-dependent row batches, private commit status and bound values are data slots only when the adapter cannot reinterpret them. Reject an effect when unvalidated control can select an interpreting sink effect. Trusted approval, adapter isolation and honest validation implementations are explicit premises. Lean does not certify scheduling, machine termination, timing, cryptography, file/wire parsing or OS effects. Differential tests and fuzzing must cover those interfaces where applicable.

## Live source admission

A live PostgreSQL SQL group first verifies and admits every source used by the group in
the same `REPEATABLE READ READ ONLY` transaction. SQLite sources execute directly in a
single streaming pass through the columnar VM (no SQLite SQL pushdown or split-radix workarounds).
PostgreSQL tables whose columns are all domain-total (or backed by validated `pg_constraint`
`CHECK` finite proofs) with no schema `where` predicates and lock-verified keys satisfy admission
in O(1) via catalog verification. PostgreSQL tables with `numeric`, `double`/`real`, `date`,
`timestamptz`, or `timestamp` columns (without catalog `CHECK` proofs, schema `where` predicates,
or `interval` columns) admit via a single zero-transfer `SELECT 1 FROM <table> WHERE (<bad_domain_preds>) LIMIT 1`
query inside the snapshot rather than transferring full table rows to Rust. Successful admissions
are reused by later groups in that snapshot. The filter, join or reduction inside the pushed
statement cannot substitute for source admission.

The Parquet source reader decodes each declared column incrementally page-by-page
via `ColumnChunkCursor` in `O(cols × 1 page)` memory (plus per-column dictionaries when present) and sends every declared row through
admission before projecting the accepted output. Live scans apply predicates in
the VM and do not currently wire row-group statistics pruning into live reads. Catalog verification and Parquet metadata
checks alone do not establish that the values are admissible.

Parameterized SQL pushdown omits `ROW_NUMBER()` and `AS MATERIALIZED` barriers on
non-fallible pipelines (`Read -> (Where|Select|Drop|Rename|Derive|Sort|Limit)* ->
(ungrouped Summarize)?`), defers `ROW_NUMBER()` past non-fallible filters when
ordering is needed, restricts `AS MATERIALIZED` to CTEs feeding fallible per-row
expressions over filters (or non-root fallible steps), emits PostgreSQL
`CAST(... AS BIGINT)` only on integer arithmetic/sum expressions rather than base
reads, and uses B-tree-indexable `=`/`IS NULL`/`AND`/`OR` predicates when safe.
In the VM, exact `Float` `sum`, `mean`, and `rolling_mean` use a fixed-size
288-byte Kulisch superaccumulator (`[u64; 36]`) with single nearest-even rounding
matching `Numbers.lean`. Aggregate and window state store the accumulator in
a `Box`. Eligible single-consumer
joins build the right index first in memory and stream the left input in `O(right)` memory;
and `Limit` cancels upstream streaming early (`PushFlow::Done`) only when provably
sound (disabled on all file sources and on first SQLite scans; on eligible PostgreSQL queries, `PushFlow::Done` skips Rust decoding while still draining remaining `DataRow` frames to `ReadyForQuery`).

PostgreSQL `bpchar` (`char(n)`) is rejected. PostgreSQL `db_upsert` rejects
physical column types that can silently narrow Dana domains (`integer`,
`smallint`, `real`, `text(n)`, `timestamptz(p)` with `p < 6`, and
`numeric(p, s)` with `s < 18` or `p - s < 21`) both statically during check and
at upsert start.

SQLite connections bound to the same canonical path share a read snapshot.
Runtime preflight rejects multiple write sinks targeting one physical SQLite
file, including aliases. It also rejects distinct paths to the same file
because SQLite's journal path depends on the filename. A single read-and-upsert
job verifies schema and row constraints during the read pass and defers its
write transaction until the read session has closed.

## Compiler resource bounds

The lexer caps input at 131,072 tokens and the parser caps syntax trees at
65,536 AST nodes. The resolver limits a program to 4,096 top-level declarations
and walks the helper and pipeline dependency graphs with explicit stacks. During
lowering, an explicit work stack expands pipelines up to depth 64 and 4,096
pipeline calls, and caps emitted plans at 16,384 nodes. Expanded helper
arguments carry both node counts and payload byte sizes, charging the cost of
constructing and copying expression nodes and payloads before allocation. The
expression budget is 16,384 nodes and 1 MiB of payload bytes, and the shared
lowering budget is 262,144 nodes and 8 MiB of payload bytes, including work on
discarded arguments and template checks. Syntactic expression parse depth is bounded at 32 (`MAX_PARSE_DEPTH`, with
iterative `let`/`if` parsing), and expanded expression depth is bounded at 40 (`MAX_EXPR_DEPTH`). The formatter writes expressions in O(N) streaming
order, and the live VM collapses unary pipelines iteratively with a depth-32
materialization boundary for nested branching consumers.

The `dana mcp` CLI runs `check`, `explain`, `test`, and `column_lineage` in a
fresh worker for each request (and serves `lock_catalog` and `guide` directly
from startup metadata). The broker opens the workspace file and sends its bytes
along with the policy and lock snapshots read at startup, capped at 16 MiB
combined. The broker rejects `--root`, `--db`, `--secret-file`,
`--allow-export`, and `--allow-preview`, and does not expose `dry_run`. The
worker takes no data paths or credential bindings and runs with a stripped
environment that retains only minimal loader and locale variables (`PATH`,
`LD_LIBRARY_PATH`, `DYLD_LIBRARY_PATH`, `DYLD_FALLBACK_LIBRARY_PATH`, `TZ`,
`LC_ALL`, `LANG`). On Linux the launcher applies a fail-closed 512 MiB
virtual-memory cap (`ulimit -v`); on non-Linux hosts the broker supervises
worker RSS via `/bin/ps` with a cleared environment and fails closed if RSS
exceeds 512 MiB or monitoring fails.
The broker enforces a five-second wall-clock limit, caps worker output at 4 MiB,
and caps every JSON-RPC response line below 1 MiB. Worker failures return a fixed
JSON-RPC error.

These worker bounds cover the MCP broker CLI. The in-process library interface
performs compilation in the caller's process.
