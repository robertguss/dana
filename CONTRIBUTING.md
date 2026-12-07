# Contributing

Keep changes focused and describe the behavior and evidence in the pull request. Read
[AGENTS.md](AGENTS.md) and the [charter](docs/CHARTER.md) for the repository rules.

Run `make clean && make grammar CC=gcc`, `make clean && make grammar CC=clang`,
`make formal`, `make oracle`, and `make frontend`. Report failures and skipped checks.
CI requires PostgreSQL server binaries, DuckDB, and PyArrow. With no PostgreSQL server
binaries locally, the SQLite portions of the database suites still run.
