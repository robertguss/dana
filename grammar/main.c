#include "lexer.h"
#include "parser.h"

int main(void) {
    if (!load()) return 1;
    return yyparse();
}
