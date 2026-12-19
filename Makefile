BISON ?= $(or $(firstword $(wildcard /opt/homebrew/opt/bison/bin/bison /usr/local/opt/bison/bin/bison)),bison)

.PHONY: grammar clean
grammar:
	mkdir -p build/grammar
	$(BISON) -Wall -Werror -d -o build/grammar/parser.c grammar/dana.y
	$(CC) -std=c17 -Wall -Wextra -Werror -O2 -Igrammar -Ibuild/grammar build/grammar/parser.c grammar/lexer.c grammar/main.c -o build/grammar/parse
	python3 -B grammar/check.py

clean:
	rm -rf build/grammar build/truth.ir build/fmt1.dana build/fmt2.dana

.PHONY: lean-bin formal check-env oracle frontend vopr check-phase1 check-phase2 check-phase3 check-phase4 check-phase5 check-all-strict
check-env:
	@if [ "$${DANA_REQUIRE_BISON:-0}" != "1" ] && [ ! -x build/grammar/parse ]; then \
		echo "WARNING: build/grammar/parse missing and DANA_REQUIRE_BISON!=1 (Bison parity test will skip)"; \
	fi
	@if [ "$${DANA_REQUIRE_POSTGRES:-0}" != "1" ]; then \
		pg_found=0; \
		old_ifs="$$IFS"; IFS=:; \
		for d in $$PATH; do \
			if [ -f "$$d/initdb" ] && [ -x "$$d/initdb" ] && [ -f "$$d/pg_ctl" ] && [ -x "$$d/pg_ctl" ] && [ -f "$$d/postgres" ] && [ -x "$$d/postgres" ]; then \
				pg_found=1; \
				break; \
			fi; \
		done; \
		IFS="$$old_ifs"; \
		if [ "$$pg_found" != "1" ]; then \
			for d in /usr/lib/postgresql/*/bin /opt/homebrew/opt/postgresql*/bin /usr/local/opt/postgresql*/bin /Applications/Postgres.app/Contents/Versions/latest/bin; do \
				if [ -f "$$d/initdb" ] && [ -x "$$d/initdb" ] && [ -f "$$d/pg_ctl" ] && [ -x "$$d/pg_ctl" ] && [ -f "$$d/postgres" ] && [ -x "$$d/postgres" ]; then \
					pg_found=1; \
					break; \
				fi; \
			done; \
		fi; \
		if [ "$$pg_found" != "1" ]; then \
			echo "WARNING: PostgreSQL server binaries (initdb/pg_ctl/postgres) missing and DANA_REQUIRE_POSTGRES!=1 (PostgreSQL tests will skip silently)"; \
		fi; \
	fi
	@if [ "$${DANA_REQUIRE_PARQUET_INTEROP:-0}" != "1" ] && { ! command -v duckdb >/dev/null 2>&1 || ! python3 -c "import pyarrow.parquet" >/dev/null 2>&1; }; then \
		echo "WARNING: duckdb or pyarrow.parquet missing and DANA_REQUIRE_PARQUET_INTEROP!=1 (external Parquet interop tests will skip silently)"; \
	fi
lean-bin:
	cd formal && lake build DanaCore danacore

formal: lean-bin
	cd formal && lake build DanaCore.Tests
	cd formal && lake env lean DanaCore/Tests.lean > .lake/axioms.txt
	cat formal/.lake/axioms.txt
	mkdir -p build
	awk '/^\(dana-ir 2.1 / {print; exit}' docs/CORE-IR.md > build/truth.ir
	formal/.lake/build/bin/danacore check build/truth.ir
	formal/.lake/build/bin/danacore fmt build/truth.ir | cmp build/truth.ir -
	formal/.lake/build/bin/danacore witnesses formal/DanaCore/witnesses.sexpr
	python3 -B tests/audit_formal.py

oracle: lean-bin check-env
	python3 -B tests/audit_sources.py
	cargo fmt --all -- --check
	cargo clippy --workspace --locked --all-targets -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps
	cargo test --workspace --locked --all-targets

frontend: grammar
	cargo build --locked -p dana-exec --bin dana
	DANA_REQUIRE_BISON=1 cargo test --locked -p dana-core --test frontend_grammar
	mkdir -p build
	./target/debug/dana guide > /dev/null
	set -e; for f in examples/expenses.dana examples/enrollment_report.dana examples/registrar_sync.dana; do \
		./target/debug/dana check "$$f" --policy examples/dana.policy --lock examples/schema.lock; \
		./target/debug/dana test "$$f" --policy examples/dana.policy --lock examples/schema.lock; \
		./target/debug/dana format "$$f" > build/fmt1.dana; \
		./target/debug/dana format build/fmt1.dana > build/fmt2.dana; \
		cmp build/fmt1.dana build/fmt2.dana; \
	done
	rm -f build/fmt1.dana build/fmt2.dana

check-phase1: grammar formal oracle

check-phase2: grammar formal oracle frontend

check-phase3: lean-bin check-env
	python3 -B tests/audit_sources.py
	cargo fmt --all -- --check
	cargo clippy --workspace --locked --all-targets -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps
	cargo test --locked -p dana-exec --test adapter_smoke
	cargo test --locked -p dana-exec --test codec_interop
	cargo test --locked -p dana-exec --test fuzz_parsers
	cargo test --locked -p dana-exec --test vm_differential
	cargo test --locked -p dana-exec --test run_e2e
	python3 -B tests/bench_streaming.py

check-phase4: lean-bin check-env
	python3 -B tests/audit_sources.py
	cargo fmt --all -- --check
	cargo clippy --workspace --locked --all-targets -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps
	cargo test --locked -p dana-exec --test postgres_driver
	cargo test --locked -p dana-exec --test postgres_security
	cargo test --locked -p dana-exec --test db_differential
	cargo test --locked -p dana-exec --test schema_tools
	cargo test --locked -p dana-exec --test preview_leaks

check-phase5: lean-bin check-env
	python3 -B tests/audit_sources.py
	cargo fmt --all -- --check
	cargo clippy --workspace --locked --all-targets -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps
	cargo build --locked -p dana-exec --bin dana
	cargo test --locked -p dana-exec --test mcp_firewall
	cargo test --locked -p dana-exec --test pilots_wts
	python3 -B eval/phase5_guide_eval.py --dana-bin ./target/debug/dana --self-test
	python3 -B eval/mcp_eval.py --dana-bin ./target/debug/dana --self-test
	python3 -B eval/review_study.py --dana-bin ./target/debug/dana self-test

vopr: lean-bin
	python3 -B tests/audit_sources.py
	cargo build --locked -p dana-exec --bin dana-vopr
	./target/debug/dana-vopr --seed 1 --seeds 40 --suite all --require-lean

check-all-strict:
	DANA_REQUIRE_BISON=1 DANA_REQUIRE_POSTGRES=1 DANA_REQUIRE_PARQUET_INTEROP=1 $(MAKE) grammar formal oracle frontend vopr check-phase3 check-phase4 check-phase5
