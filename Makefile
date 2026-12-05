BISON ?= $(or $(firstword $(wildcard /opt/homebrew/opt/bison/bin/bison /usr/local/opt/bison/bin/bison)),bison)

.PHONY: grammar clean
grammar:
	mkdir -p build/grammar
	$(BISON) -Wall -Werror -d -o build/grammar/parser.c grammar/dana.y
	$(CC) -std=c17 -Wall -Wextra -Werror -O2 -Igrammar -Ibuild/grammar build/grammar/parser.c grammar/lexer.c grammar/main.c -o build/grammar/parse
	python3 grammar/check.py

clean:
	rm -rf build/grammar
