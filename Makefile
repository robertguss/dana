BISON ?= $(or $(firstword $(wildcard /opt/homebrew/opt/bison/bin/bison /usr/local/opt/bison/bin/bison)),bison)

.PHONY: grammar clean
grammar:
	mkdir -p build/grammar
	$(BISON) -Wall -Werror -d -o build/grammar/parser.c grammar/dana.y
	$(CC) -std=c17 -Wall -Wextra -Werror -O2 -Igrammar -Ibuild/grammar build/grammar/parser.c grammar/lexer.c grammar/main.c -o build/grammar/parse
	python3 grammar/check.py

clean:
	rm -rf build/grammar

.PHONY: lean-bin formal oracle frontend check-phase1 check-phase2
lean-bin:
	cd formal && lake build DanaCore danacore

formal: lean-bin
	cd formal && lake build DanaCore.Tests
	cd formal && lake env lean DanaCore/Tests.lean > .lake/axioms.txt
	cat formal/.lake/axioms.txt
	mkdir -p build
	awk '/^\(dana-ir 2.0 / {print; exit}' docs/CORE-IR.md > build/truth.ir
	formal/.lake/build/bin/danacore check build/truth.ir
	formal/.lake/build/bin/danacore fmt build/truth.ir | cmp build/truth.ir -
	python3 tests/audit_formal.py

oracle: lean-bin
	python3 tests/audit_sources.py
	cargo fmt --all -- --check
	cargo clippy --all-targets -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
	cargo test --all-targets

frontend:
	cargo build --bin dana
	./target/debug/dana guide > /dev/null
	for f in examples/expenses.dana examples/enrollment_report.dana examples/registrar_sync.dana; do \
		./target/debug/dana check "$$f" --policy examples/dana.policy --lock examples/schema.lock; \
		./target/debug/dana test "$$f" --policy examples/dana.policy --lock examples/schema.lock; \
		./target/debug/dana format "$$f" > /dev/null; \
		./target/debug/dana fake "$$f" --rows 2 --seed 7 > /dev/null; \
	done

check-phase1: grammar formal oracle

check-phase2: grammar formal oracle frontend
