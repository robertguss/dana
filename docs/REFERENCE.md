# Dana v2 language reference

This is the language specification for the embedded guide. [Privacy](PRIVACY.md) defines mandatory label and multiplicity checks. [Core](CORE-IR.md) defines evaluator interchange. The [examples](../examples/) are complete programs with synthetic fixtures.

## File and tokens

A nonempty file contains declarations in any order. Names are unique within the file, fields within a schema, parameters within a signature and test titles within a file. Resolve references statically. Reject cycles including indirect calls and unused cyclic declarations. Braces delimit bodies. Space, tab, LF and CR separate tokens and have no other significance outside strings. No comments or semicolons.

Decode strictly as UTF-8 without normalization. Reject C0 except those three whitespace controls, DEL, C1, BOM, bidi controls, zero-width format controls and invisible selectors anywhere. Exact additional forbidden hex ranges are AD, 034F, 061C, 115F–1160, 17B4–17B5, 180B–180F, 200B–200F, 2028–202E, 2060–206F, 3164, FE00–FE0F, FEFF, FFA0, FFF0–FFFB, 1BCA0–1BCA3, 1D173–1D17A and E0000–E0FFF. Identifiers match ASCII `[A-Za-z_][A-Za-z_0-9]*`. Case matters. Only structural keywords (`tag`, `schema`, `source`, `pipeline`, `fn`, `sink`, `test`, `import`, `param`, `if`, `else`, `let`, `in`, `and`, `or`, `not`, `true`, `false`, `none`, `as`, `from`, `where`, `assert`, `table`) and built-in type names (`Int`, `Decimal`, `Float`, `Bool`, `Text`, `Bytes`, `Date`, `Timestamp`, `Duration`, `Table`) are globally reserved; built-in scalar functions (`bucket`, `coarsen`, `to_decimal`, `to_int`, `to_float`, `validate_token`, `validate_pattern`, `try_parse_*`) are also excluded from `param`, `let`, and `fn` names and always parse as built-ins in call position; other built-in verbs, aggregates, option keys and methods are contextual and valid as schema fields, `.col` selectors, named outputs and table headers (`untrusted` is rejected in `tag` and `allows` positions). Longest tokens win, including `---` in tables.

Double quotes enclose single-line Text. Raw ASCII control characters (including tab `0x09`, LF and CR) are rejected inside strings; escape only quote, backslash, n, r, t and dollar with backslash. In expressions `${expr}` inserts canonical scalar display (Text unchanged, absent spelled none, other values as reference literals). Nesting is legal. All metadata strings, including paths and test titles, are literal only.

## Values

| Type | Domain and spelling |
|---|---|
| Int | Signed 64-bit decimal digits with optional unary minus. No leading zeros except zero. |
| Decimal | Exact coefficient with magnitude at most 2^127−1, unit 10^-18. A decimal point and 1–18 fractional digits distinguish `2.00`. |
| Float | Finite binary64, integer or fractional digits suffixed `f`, e.g. `1.5f`. Round nearest even, normalize negative zero. |
| Bool, Text, Bytes | `true`, `false`, Unicode scalar sequences, `Bytes("00ff")` (even lowercase hex). |
| Date | `Date("2026-12-05")`, real proleptic Gregorian YYYY-MM-DD, years 0001–9999. |
| Timestamp | `Timestamp("2026-12-05T12:00:00Z")`, same dates, UTC, 00–23 hours, 00–59 minutes and seconds, optional 1–6 fractional second digits before Z. |
| Duration | `Duration("PT1.25S")`, optional leading minus before PT, whole seconds and optional 1–6 fractional digits, signed 64-bit microseconds. |

A single type suffix `?` admits `none`. Infer its base from context or reject. Lift required values into optional positions only. No nested optional, implicit numeric mixing (including Int plus Decimal), or Float to Decimal conversion. `to_decimal(i)` accepts Int; `to_int(x)` truncates Decimal or finite Float toward zero into Int (failing on overflow); `to_float(x)` converts Int or Decimal to finite nearest-even Float (normalizing `-0.0`, failing on overflow). Check range after unary literal sign. Overflow, invalid typed payloads, nonfinite results and division by zero fail, with protected diagnostics. Decimal operations use exact intermediates and round once to scale 18, nearest even. Display minimal digits retaining one fractional digit on Decimal, shortest round-tripping Float with expanded exponent and suffix, minimal fractional time digits and lowercase hex.

## Declarations and scalar expressions

```dana
tag payroll
schema Pay {
  id: Int [pii]
  amount: Decimal? from "Gross Pay" [financial, payroll] where (.amount ?? 0.00) >= 0.00
  key(.id)
}
fn amount_or_zero(x: Decimal?) -> Decimal { x ?? 0.00 }
source wages = file("pay.csv.gz") as Pay
pipeline normalize(t: Table(Pay)) = t |> derive(amount: amount_or_zero(.amount))
pipeline cleaned = normalize(wages.ok)
sink ledger = file("pay.parquet", private: true, allows: [pii, financial, payroll]) from cleaned
test "defaults" { assert amount_or_zero(none) == 0.00 }
```

Use the built-in confidentiality tags `pii`, `ferpa`, `health`, `financial` and `secret` directly in annotations and `allows`. Never declare them with `tag`. Declare only new confidentiality names, such as `tag payroll` above. The integrity annotation `untrusted` cannot appear in a tag declaration or an `allows` list. An omitted list adds no labels. Reject duplicate annotations. Each schema has at least one field. Optional clauses appear in order as above. Match exact raw headers (default field name), rejecting duplicates, missing or extra fields. Decode the whole row before testing each required Bool predicate in declaration order. Each trailing key lists one or more distinct required fields, unique jointly across accepted records. Check violations before effects and abort on duplicates. Multiple keys are independent promises.

Top-level `import "rel/path.dana"` loads reusable local modules confined to the workspace root (the entry file's directory on CLI or `--workspace` on `dana mcp`). Paths must be safe relative `.dana` paths without `..`, absolute roots, backslashes or symlinks (`O_NOFOLLOW`). Cycles are rejected and diamond imports deduplicate by canonical file identity. Imported modules may declare only `import`, `tag`, `schema`, `fn`, `pipeline` and `param`; `source`, `sink` and `test` are rejected outside the entry file so external effects remain auditable in one file.

Top-level `param name: ScalarTy` and `param name: ScalarTy = literal` declare compile-time scalar parameters (signed numeric literals, `true`/`false`, `none` for optional types, quoted strings and typed scalar literals; never dynamic database table names or identifiers). `file("...")` source and sink paths may interpolate required `Text`, `Int`, or `Date` `param` names as `${name}` inside single path segments (substituting only `[A-Za-z0-9._-]+`, rejecting `.`, `..`, `/`, `\`, `*`, NUL, control characters, and empty values) and resolve to concrete canonical relative paths before Core IR emission, policy matching, and digesting. Supply or override values via repeatable `--param NAME=VALUE` using bare canonical scalar spelling (`none` for optional types, decimal/int/float without `f`, `YYYY-MM-DD`, UTC ISO timestamps, `[-]PT...S`, lowercase hex bytes, UTF-8 text). Bound parameter values fold to typed IR literals at check time and are cryptographically bound into the plan digest. Missing required parameters, duplicate declarations, unknown `--param` names and type mismatches are rejected.

A helper has zero or more typed scalar parameters and exactly one expression of its declared result type. Bare names denote parameters, top-level `param` values, or lexically enclosing `let` bindings (inner `fn` parameters and `let` bindings shadow outer names). Dot names read a field of the current row where bound. No implicit captures across helpers. Local `let name = expr in expr` binds an immutable subexpression lexically without semicolons (folded via capture-free substitution under static node and byte budgets). Everywhere uses this same precedence, tightest first.

| Layer | Forms and associativity |
|---|---|
| Primary | literals, parameters, `.field`, calls, parentheses, interpolation, `if cond { a } else if cond2 { b } else { c }` |
| Postfix | methods chain left |
| Prefix | unary `-` (parenthesize nested negation, e.g. `-(-x)`), right-nesting `not` |
| Product | `*`, `/`, `%`, left |
| Sum | `+`, `-`, left |
| Comparison | `== != < <= > >=`, exactly one per comparison |
| Conjunction | `and`, left |
| Disjunction | `or`, left |
| Default / Let | `??` (right), `let x = e1 in e2` (right; parenthesize on the left of `??` or inside tighter operators) |

Arithmetic needs equal numeric types and preserves them (integer division and `%` remainder truncate toward zero; `%` applies to Int and Decimal with `i64::MIN % -1 == 0`). Temporal arithmetic supports `Date + Int` and `Date - Int` yielding Date (exact day offsets, failing on out-of-range dates), `Date - Date` yielding Int, `Timestamp + Duration` and `Timestamp - Duration` yielding Timestamp, `Timestamp - Timestamp` yielding Duration, `Duration + Duration` and `Duration - Duration` yielding Duration, and unary `-` on Duration (checked signed 64-bit microseconds). Ordered comparisons use scalar order, false first, unsigned bytes and Unicode scalar order. Equality compares like types including absence (two absent equal). Other strict operations lift absence without evaluating the primitive. Boolean connectives require required Bool and short-circuit left first. Conditional evaluates only the chosen branch, requiring Bool and compatible branches. Default requires optional left and evaluates the like-base right only on absence, taking its optionality. Static dependencies include all branches.

Numeric methods are `.abs` (Int, Decimal, Float; Int fails on `i64::MIN`, Float normalizes `-0.0`), `.floor` and `.ceil` (Decimal and Float returning the same type; Decimal fails on `2^127` overflow, Float normalizes `-0.0`), and Decimal `.round_to(n)` (nearest even at literal scale 0–18). Temporal methods are `.year`, `.month`, `.day`, `.dow` (ISO `1=Mon..7=Sun`) on Date and Timestamp, plus `.hour` (`0..23`) and `.date` on Timestamp. Text methods are `.trim` (ASCII space, tab, CR, LF at edges), `.lower` and `.upper` (ASCII), `.len` (Unicode scalar count as Int), `.empty`, `.contains(text)`, `.starts_with(text)`, `.ends_with(text)`, `.replace(old, new)` (unchanged when `old == ""`), `.slice(start, len)` (clamped Unicode scalar indices, `""` when `len <= 0`), and `.split(sep, idx)` (0-based segment yielding `Text?`, returning `none` when `sep == ""`, `idx < 0`, or out of range). `validate_token(text)` checks the entire ASCII token against `[A-Za-z0-9_]{1,64}` or fails. `validate_pattern(text, "pattern")` validates the entire string against a compile-time-checked bounded linear-time NFA (Thompson simulation; supports literals, `.`, character classes, `|`, grouping `(...)`, `?`, `*`, `+`, `{m,n}`, optional `^`/`$`, bounded to ≤128 pattern bytes, ≤256 NFA states, ≤16 nesting depth, ≤64 repeat count, ≤1024 compilation steps; no backreferences or lookaround), failing with `validation` on mismatch and discharging untrusted trust only on non-null `Text` inputs (never clearing confidentiality tags). `try_parse_int`, `try_parse_decimal`, `try_parse_float`, `try_parse_bool`, `try_parse_date`, and `try_parse_timestamp` accept `Text` or `Text?`, parse canonical bare scalar syntax (returning `none` on failure; numeric parsers accept `"-0"` / `"-0.0"` normalized to zero and `try_parse_float` accepts exponent leading zeros such as `"1e01"`, while rejecting `+` prefixes, whitespace, and multi-digit leading zeros on whole parts), and discharge untrusted input trust to their operand's failure trust only on non-null `Text` inputs (nullable `Text?` inputs preserve `Untrusted`; confidentiality tags are never cleared). `bucket(i, width)` floors Int to a positive integer multiple grid (lower endpoint). `coarsen(date)` yields the first day of its month. Clearance is specified separately.

## Sources and destinations

```dana
schema Entry { id: Int key(.id) }
source local = db(Store, "entries") as Entry
source incoming = file("staging/entries.jsonl") as Entry
pipeline additions = incoming.ok |> anti_join(local, on: .id)
sink write_new = db_upsert(Store, "entries", key: .id, allows: []) from additions
```

DB reads yield a table directly (from tables, partitioned tables, views or materialized views), may project any nonempty subset of locked columns, abort on invalid records and order by first locked key ascending (otherwise all fields in schema order). File reads accept an optional `extra_columns: reject|ignore|quarantine` mode (default `reject`; `ignore` drops undeclared columns or unprojected Parquet subtrees while retaining full admission of declared fields, and `quarantine` routes rows with extra columns to `.bad` as `shape` errors) and require `.ok` or `.bad`. Preserve input order. Quarantine is exactly `line: Int` (one-based logical record, excluding header), `column: Text` (logical field or empty on record failure), `error_kind: Text` (shape, decode or constraint). Report first failure in that priority then schema order. No raw payload. Abort on broken framing, transport failure or uncertain completeness.

File extensions select UTF-8 CSV/TSV (header, doubled quotes, LF or CRLF, unquoted empty means absent, quote empty Text), optionally .gz or .zst, .json (object array), .jsonl (one object per line) or .parquet (flat declared columns; uncompressed/gzip/zstd read+write; snappy, BYTE_STREAM_SPLIT, and DELTA_* read-only; PLAIN and RLE/PLAIN dictionary across DataPage V1/V2; signed INT8..INT64 and unsigned UINT8..UINT64 with checked `i64::try_from` routing values `> i64::MAX` to decode error; UTC and naive timestamps interpreted as UTC with non-integral sub-microsecond nanoseconds routed to decode error). JSON rejects duplicate keys, uses null, booleans, exact number tokens and strings including hex and ISO payloads. Match Parquet logical types losslessly. Reject unsupported encodings. Output uses logical headers.

Every sink consumes a flow after `from`. For a pipeline named `result`, write `sink out = stdout from result`. Bare stdout is always filtered. File options in order are optional `private: true`, `sanitize_formulas: true`, `allows: [...]` (defaults false, false, empty). Write atomically within approved root without following symlinks. Require private parent 0700 and file 0600 on sensitive writes, inaccessible to agent. Sanitization applies only to delimited output. DB upsert names one or more comma-separated key columns after `key:`, then optional allows. Require a matching locked unique key, input grain covering that key, and a compatible destination including labels. Reject read-only views, materialized views, narrowing column types, and unprojected non-nullable target columns without defaults. Verify input uniqueness before writing. Bind values, insert or replace non-key fields transactionally. Preflight all sinks, execute in declaration order against one materialized logical input snapshot. Atomicity is per destination.

## Relational algebra

Bare pipeline declarations bind a flow directly. Parameterized declarations list one or more named Table(Schema) inputs in parentheses. A flow begins with a table reference or positional pipeline application to references. Append verbs with `|>`. Typed pipeline parameters require matching ordered schema and keys, retaining stronger actual labels and grain. Evaluate once logically per binding. Tables are ordered bags. Preserve order unless specified. Reject unknown or duplicate column names. Absent values compare equal in grouping and sort last in either direction.

| Verb | Effect |
|---|---|
| `where(e)` | Keep true rows, required Bool. |
| `select(.a,.b)`, `drop(.a)` | Project in listed order or remove listed fields. Require nonempty result. |
| `rename(new: .old)`, `derive(x: e,y: e)` | Simultaneous renames in place or expressions on original row, replacing in place and appending new names in listed order. |
| `sort(asc(.a),desc(.b))`, `limit(n)` | Stable lexicographic sort or first nonnegative literal n rows. |
| `distinct`, `dedupe_by(.a,.b)` | First occurrence per whole row or listed tuple. |
| `union(other)` | Concatenate identical ordered names and scalar types, joining labels. |
| `join_one(b,on: .id)`, `join_many_to_one`, `join_many` | Equal same-named, same-base tuples (comma list; `T` and `T?` are join-compatible, with absent values never matching and output keys non-null on inner joins when either side is non-null). Require checked uniqueness on both, right, left respectively. A covered unique key or singleton proves uniqueness. Reject otherwise at check time. Emit matching pairs in left then right order. Keep left fields and append right nonkeys. Rename collisions first. |
| `left_join_one`, `left_join_many_to_one`, `left_join_many` | Same checks, also emit unmatched left once with optional right fields absent. |
| `semi_join`, `anti_join` | Same arguments, retain left once on existence or absence of a match, no uniqueness requirement. |
| `group_by(.a,.b) |> summarize(n: count())` | Adjacent pair. One row per observed tuple in first occurrence order, keys then named aggregates. Bare summarize makes one global row even on empty input. |
| `window(partition_by: [.a], order_by: [asc(.b)], r: rank())` | Optional partition list, mandatory ordering list. Stable ties. Append simultaneous named results, restoring input order. |
| `pivot_wider(names: .kind, values: .v, columns: [a,b])` | Group by remaining fields in first occurrence order. Map required Text names to fixed optional identifier columns (pre-derive identifier keys if raw values contain spaces or leading digits). Reject unknown or duplicate cells. |
| `pivot_longer([.a,.b], names: kind, values: v)` | Per row emit remaining fields plus Text field name and like-typed value, including absence, in list order. |

Named aggregate arguments evaluate per input row. Ignore absent observations. `count()`, `count_distinct(e)`, `count_if(e)` count rows, distinct present values or true values as Int. Numeric `sum(e)` yields same type and typed zero on empty. `min(e)`, `max(e)` preserve base. Numeric `mean(e)`, `variance(e)`, `stddev(e)`, `median(e)`, `percentile(e,0.95)` yield Decimal on exact inputs and Float otherwise. Use sample variance and its square root, linear interpolation at decimal p times (n−1) in ascending zero-based order, median p=0.5, reject p outside [0,1]. Compute mathematical result on exact represented inputs then round once. All except counts and sum are optional, absent on empty or insufficient sample (variance and deviation need two).

Windows use one-based Int `row_number()` and `rank()` (first peer position), optional adjacent `lag(e)` and `lead(e)` with absent boundaries, inclusive prefix `running_sum(e)` and trailing `rolling_mean(e,n)` over at most n rows including current, positive literal n. Aggregate rules apply.

Audited verbs are `redact(.a,.b)`, `pseudonymize(.id,key: secret("k"),version: 1)`, `suppress_small_groups(min: 5,distinct_by: .id)` (optional trailing `mode: drop` or `mode: mask`), `suppress_small_cells(min: 5,distinct_by: .id,columns: [.n])`, `shuffle` and `declassify(.a,reason: "ticket")`. See [exact release conditions](PRIVACY.md).

For example, the distinct-person check below resolves the identifier against the input to summarize. The report stays protected unless the host separately approves a release.

```dana
schema Visit {
  person: Int [pii]
  day: Date [health]
}
source visits = file("visits.jsonl") as Visit
pipeline monthly = visits.ok
  |> derive(month: coarsen(.day))
  |> group_by(.month)
  |> summarize(people: count_distinct(.person))
  |> suppress_small_groups(min: 5, distinct_by: .person)
sink internal = file("monthly.parquet", private: true, allows: [pii, health]) from monthly
```

## Offline tests

```dana
schema Item {
  price: Decimal
  note: Text?
}
source purchases = file("items.csv") as Item
pipeline total = purchases.ok |> summarize(cost: sum(.price))
test "two purchases" {
  fake_file(purchases, table {
    | price | note |
    | --- | --- |
    | 2.50 | none |
    | 1.25 | "gift" |
  })
  assert table(total) == table { | cost | | --- | | 3.75 | }
  assert true
}
```

Give every row one cell per header, including optional columns. Write `none` for a missing optional value. Adjacent cells share a single `|` and each row starts and ends with `|`.

Before the first assertion, bind each accessed source exactly once. Use `fake_file(purchases, table { ... })` for a file source and `fake_db(orders, table { ... })` for a database source. The first argument is the declared source name. Use logical headers and pre-constraint rows. For a join, bind both sources separately. Bind each used pseudonymization key with `fake_secret("name","value")`. No live fallback. Simulate reachable sinks in memory, fixed test randomness, no writes. Require closed required Bool assertions or exact ordered table equality against a literal typed by the actual schema. Each pipe-bounded header, separator (one triple dash per column) and zero or more expression rows has identical positive width. Whitespace can wrap rows. Fail on missing fixtures or mismatches, reporting exact assertion spans and bounded synthetic scalar diffs (up to 10 differing rows) on all schemas since test fixtures are 100% author-supplied synthetic literals.

## Host contracts

[Example policy](../examples/dana.policy) is UTF-8, one directive per line, blank lines ignored. Use literal strings, identifiers and comma-separated bracket lists as above. Keywords are contextual in these two host files. Grammar below uses vertical bars as alternatives and angle brackets as metavariables.

```text
min_group_size <positive integer>
forbid manual_declassify
allow read|write|export <target> [<tags>]
allow release "<plan digest>" sink <sink_name> plan <plan_idx> "<reason>" [coarser [<col>, ...]] [<tags>]
allow release "<plan digest>" plan <plan_idx> "<reason>" [coarser [<col>, ...]] [<tags>]
allow secret "<name>"
release_budget <target> <positive integer>
release_budget stdout <positive integer>
<target> = file "<relative path>" | db <connection> "<table>"
```

Choose exactly one of read, write and export after allow in the target rule. Lists may be empty. Reject malformed or duplicate directives per action and target (release keyed by digest, target, and reason; `release_budget` keyed by target). Release approvals must target `sink <sink_name> plan <plan_idx>` for every consuming sink of a sink-reachable release node (if a release node feeds multiple sinks, all consuming sinks must carry matching approvals); bare `plan <plan_idx>` is accepted only for unattached/test-only plans. `release_budget` bounds cumulative cross-run executions targeting a destination across `dana.ledger` (intersecting policies take the minimum budget). File paths in `allow read|write|export file "..."` and `schema.lock` `file "..."` entries may use single-segment `*` wildcards (never crossing `/`); exact matches take precedence over wildcard matches, and multiple matching wildcards fail closed as ambiguous (across every intersected policy layer independently). `release_budget file "..."` also supports single-segment `*` wildcards and enforces every matching exact and wildcard budget cumulatively across `dana.ledger` (each wildcard counts runs across all concrete paths it matches, and intersecting policies enforce every budget from every layer taking the minimum on identical targets). Host restrictions intersect every grant. Denials win, thresholds take the maximum (floor and default 5). Missing grants deny. A read grant bounds the complete effective input tag union. Filtered stdout needs no grant. Pseudonymization keys require allow secret. Release is bound to the canonical checked plan SHA-256 before approval, including input identities and destination; optional `coarser [...]` explicitly approves genuinely coarser generalized grouping keys for suppression clearance. See privacy rules on source lock floors, approval and export.

[Example lock](../examples/schema.lock) is the host-owned resource classification and schema snapshot covering `database Name postgres|sqlite` sections (`table "..."` entries sorted by quoted name, covering tables, partitioned tables, views and materialized views), `file "<relative path>"` entries. Every entry uses braces with mandatory `row [<tags>[, untrusted]]` and `order [<tags>[, untrusted]]` confidentiality and integrity floors (defaulting `trusted`; `untrusted` appears last when set, and persisted `db_upsert`/locked file sinks cannot lower `row`/`order` trust or launder untrusted control flow across jobs), physical column declarations (`name: native_type [?] [<attrs>]`), and trailing `key(...)` tuples. Column attribute lists carry confidentiality tags plus optional independent host attributes `trusted` (affirmative override for external Text/Bytes, which otherwise default `untrusted`), `untrusted`, `person_id` (certified non-null person identifier for `distinct_by`), and `non_additive` (marks a base measure non-additive for grain checking). Native spellings are bigint/integer/smallint (Int), numeric (Decimal exact domain), double/real (Float), boolean, text, blob/bytea, date, timestamptz and duration_us in matching domains only, plus PostgreSQL-only `uuid` (Text canonical lowercase 8-4-4-4-12; narrowing on `db_upsert`), `bpchar` / `bpchar(length)` (PostgreSQL `CHAR(n)` fixed-width character mapped to Text; narrowing on `db_upsert`), and `timestamp` / `timestamp(precision)` (naive timestamp interpreted as UTC in Timestamp; precision `< 6` narrows on `db_upsert`). PostgreSQL locks record declared modifiers as `numeric(precision,scale)`, `text(length)`, `bpchar(length)`, `timestamptz(precision)` and `timestamp(precision)` when present. PostgreSQL URIs support `sslmode` (`disable|prefer|require|verify-ca|verify-full`, default `verify-full`), `sslrootcert`, mTLS `sslcert` + `0600` `sslkey`, `channel_binding` (`disable|prefer|require`, default `prefer`), `password_file`, `search_path`, `connect_timeout`, and `io_timeout`. A PostgreSQL upsert target must be able to represent the full declared Dana domain. A `real` or `uuid` target cannot store arbitrary Dana Float or Text values losslessly. SQLite requires enforced lossless storage and runtime checks. Reject ambiguous mappings. Sort lock labels by byte spelling with host attributes last. Sort database sections, file entries, and key tuples by encoded name sequence. The host pins connection, namespace, root path, and physical mapping including precision and constraints. Compare live database catalog types, nullability and unique keys by column name against the reviewed snapshot before read or write in the same snapshot; partial locks may omit unused or unsupported columns on read, while `db_upsert` additionally rejects views and unprojected non-nullable columns without defaults. `schema-sync` skips unsupported or generated columns with a notice (failing only if no supported columns remain) and monotonically preserves existing projected column subsets and classification floors on matched entries during merge. Drift or missing lock entry aborts. Lock labels and floors are host minimums; schema annotations may only strengthen them. Never silently refresh. Push down only parameterized operations with proven equivalent ordering, checks, arithmetic and labels, omitting unnecessary `ROW_NUMBER()`, `AS MATERIALIZED`, and read-side `CAST` barriers so native B-tree indexes fire on primary keys while preserving fallible-expression and admission semantics.

In [the examples](../examples/), [examples/schema.lock](../examples/schema.lock) and [examples/dana.policy](../examples/dana.policy) completely specify all host floors, trusted overrides (`expenses.csv`'s `category`), certified `person_id` keys (`student_id`), and permissions. Neither checked-in sample file grants authority by itself until installed by the host broker. Public expenses need only its lock/policy read mount and filtered stdout. The two regulated jobs require host export enablement even though their offline tests need none.

## Command surface

Use `dana COMMAND FILE` unless specified. `check`, `run`, `dry-run`, `explain` and `test` accept repeatable `--param NAME=VALUE` bindings. Failures exit nonzero and render sanitized filename, `line:col`, source line excerpts and `^^^` carets where applicable. All rendering follows the same privacy rules.

| Command | Contract |
|---|---|
| check | Resolve, type and policy check offline against approved metadata. |
| run | Check then execute. Only host-authorized run accepts `--allow-export` (requiring `--ledger PATH` or `DANA_LEDGER` pointing to an owner-only `0600` ledger in a `0700` directory; reporting credential-redacted preflight/commit diagnostics and structured `stage + step/sink + error code` without raw cell values on failure; unapproved protected runs stay fail-closed). Supports `--max-memory-mb N` / `DANA_MAX_MEMORY_MB` (default 512 MiB fail-closed global VM/admission/sink memory cap; conflicting CLI and env values fail closed), `--resume RUN_ID`, `--idempotency-key KEY`, `--expected-policy-sha256 HEX`, `--expected-lock-sha256 HEX`, and `--input-manifest PATH`. |
| dry-run | Check and preview changes with zero writes. Bare `dry-run` stays fail-closed on protected jobs (`dry-run: protected transcript withheld`); supports `--max-memory-mb N` / `DANA_MAX_MEMORY_MB` and `--allow-preview` (human CLI only, forbidden on `dana mcp` and other subcommands) for readable previews and real read-only `db_upsert` insert/update/unchanged diffs (redacting `"secret"` and wrapping both incoming and existing DB `before` untrusted text/bytes in `[UNTRUSTED_TEXT:sha256:...:len=N]` handles). |
| explain | Show checked dependencies, labels, keys, releases and pushdown decisions without live values; default mode masks scalar expression literals (including `validate_pattern` regexes, interpolations, `bucket`/`round_to`, `percentile`/`rolling_mean`, and `limit` counts) while retaining structural release audit metadata (credential-scrubbed `declassify` reasons, `min`, `key`/`v`) and parameterized SQL pushdown frame templates (`ROWS BETWEEN ... PRECEDING`), and failed `explain` diagnostics omit source excerpts. Pass `--json` for a structured JSON `ExplainReport` (`"constants": "masked" \| "concrete"`), and pass `--show-constants` (human CLI only, forbidden on `dana mcp` and other subcommands; emits `constants: concrete` in text output) to render concrete sanitized and credential-scrubbed program constants for human review without test fixtures or live values. |
| ledger | Inspect private execution ledger status (`dana ledger status [--ledger PATH] [--json]`): committed, failed, and in-progress runs, per-sink progress, and cross-run `release_budget` usage without exposing raw data. |
| test | Run isolated synthetic fixtures with exact assertion spans and full bounded synthetic diffs. |
| format | Print deterministic equivalent source, idempotently. |
| schema-sync | Propose lock from approved DB catalog (`--db`) and/or CSV/TSV/Parquet file headers/footers (`--root DIR --file REL \| --dir REL`), reading zero data rows and requiring independent human installation. |
| infer-schema | Propose schema from authorized metadata without samples or lowering floors. |
| guide | No file. Print embedded reference. |

`dana mcp` is a separate zero-live-data stdio interface that explicitly rejects `--root`, `--db`, `--secret-file`, `--allow-export`, `--allow-preview`, `--show-constants`, `--max-memory-mb`, `--ledger`, `--resume`, `--idempotency-key`, `--expected-policy-sha256`, `--expected-lock-sha256`, `--input-manifest`, `DANA_LEDGER`, and `DANA_MAX_MEMORY_MB`, removes `dry_run`, accepts optional JSON-object MCP `_meta` on request params (`initialize`, `ping`, `tools/list`, `tools/call`; rejecting `null` or non-object `_meta`), annotates all 6 tools as strictly read-only/closed-world (`readOnlyHint: true`, `destructiveHint: false`, `idempotentHint: true`, `openWorldHint: false`), and exposes exactly 6 read-only/synthetic tools (`additionalProperties: false`): `check` (`{ file, params? }`), JSON `explain` (`{ file, params? }`, always `"constants": "masked"`), `test` (`{ file, params? }`), `lock_catalog` (`{ kind?, database?, name? }`), `column_lineage` (`{ file, sink?, plan?, params? }`) and `guide` (`{}`). Constrain paths to approved workspace inputs (blocking symlinks, post-startup host-file inode rotation and Unix `nlink > 1` hardlinks), prohibit policy changes and export escalation, and apply the [agent firewall](PRIVACY.md) to every result and error. See [DEPLOYMENT.md](DEPLOYMENT.md) for reference Linux `systemd` OS isolation (`dana-agent` vs `dana-host`).
