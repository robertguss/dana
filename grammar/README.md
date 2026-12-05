# Syntax gate

Run `make clean && make grammar CC=gcc`, then repeat with `CC=clang`. Use GNU Bison 3.8+, Python 3.8+ and C17. Override `BISON` to select a modern binary. On macOS check `gcc --version` and also run the installed GNU compiler by its versioned name.

Bison warnings are fatal. The IELR grammar has no precedence directives. The lexer validates the entire byte stream before scanning and tracks nested interpolation braces. Pipe boundaries delimit table rows independent of line wrapping. Run `build/grammar/parse < examples/expenses.dana` to recognize one file.

The gate requires nonempty positive and negative suites and independently parses each Dana fence in the reference and root README. Rejections must exit 1. Fixtures may be fragments with unresolved names. Generated parser files stay under ignored build output.

This gate checks syntax. Table widths must agree. Name resolution, typed literal payloads, policy and lock validation, evaluation and proof obligations belong to later phases.
