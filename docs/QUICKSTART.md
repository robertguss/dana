# Review your first Dana job

Try this in a new shell from the repository root with the sample metadata and invented data only. No database, model, credentials or production policy are needed. Allow about ten minutes with the build tools installed.

## Build and test

Use Rust with edition 2024 support, a C compiler, `ar`, `pkg-config`, OpenSSL 3, zlib and zstd development libraries. SQLite is vendored. On Ubuntu the native packages are `build-essential pkg-config libssl-dev zlib1g-dev libzstd-dev`.

```sh
cargo build --locked -p dana-exec --bin dana
dana=./target/debug/dana
"$dana" --version
"$dana" check examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
"$dana" test examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
```

Look for a digest and `ok (1 passed)`. The [expenses program](../examples/expenses.dana) supplies invented rows inside its test. It can run that test before the CSV exists.

## Review the effects

```sh
"$dana" explain examples/expenses.dana --policy examples/dana.policy --lock examples/schema.lock
"$dana" explain examples/enrollment_report.dana --policy examples/dana.policy --lock examples/schema.lock
```

Find the sources, constraints, calculations, release approvals and sinks. Expenses reads one file and prints totals and rejected-row metadata. In enrollment, find `headcount = count_distinct(.student_id)` and `credits = sum(.credits)`. The join can repeat students. The private report still requires host export authorization. Neither explanation reads live rows.

`explain --json` exposes source `constraints` and per-step `logic` for filters, derivations, sorts, summaries and windows. These display the checked expression structure. Scalar payloads, including bound parameters, appear as typed placeholders. Compare source, parameters, policy and lock before approving a changed digest. Two different constants can have the same placeholder.

## Run synthetic data

```sh
scratch=$(mktemp -d)
printf 'Category,Amount\nRail,1.25\nBooks,0.00\nRail,3.30\nRail,-1.00\n' > "$scratch/expenses.csv"
"$dana" run examples/expenses.dana --root "$scratch" --policy examples/dana.policy --lock examples/schema.lock
```

Expect the zero-value group, exact decimal total and a rejection on logical row four.

```text
== report ==
category,total
Books,0.0
Rail,4.55
== rejected ==
line,column,error_kind
4,amount,constraint
```

## Catch a wrong calculation

```sh
sed 's/sum(.credits)/sum(.credits + 1)/' examples/enrollment_report.dana > "$scratch/changed.dana"
"$dana" explain "$scratch/changed.dana" --policy examples/dana.policy --lock examples/schema.lock
"$dana" test "$scratch/changed.dana" --policy examples/dana.policy --lock examples/schema.lock
```

The last command should fail with E0301. The explanation now shows `sum((.credits + <Int>))`. The test reports 23 credits where 17 were expected. The calculation added one credit per enrollment. The five distinct students are unchanged.

Remove the two scratch files when finished.

```sh
rm "$scratch/expenses.csv" "$scratch/changed.dana"
rmdir "$scratch"
```

The [evaluation protocol](EVAL-PHASE5.md) describes how to check programs against separate host-owned fixtures. The [guarantee ledger](GUARANTEE-LEDGER.md) explains which decisions still require a trusted host and human review.
