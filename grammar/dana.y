%{
#include "lexer.h"
%}
%define lr.type ielr
%define parse.error detailed
%expect 0
%token ALLOWS AND ANTI_JOIN ARROW AS ASC ASSERT AUTH BAD BEARER BOOL BUCKET BYTES COALESCE
%token COARSEN COLUMNS CONTAINS COUNT COUNT_DISTINCT COUNT_IF CURSOR DASH DATE DB DB_UPSERT
%token DEC DECIMAL DECLASSIFY DEDUPE_BY DERIVE DESC DISTINCT DISTINCT_BY DROP DURATION ELSE
%token EMPTY EQ FAKE_DB FAKE_FILE FAKE_HTTPS FAKE_SECRET FALSE FILEKW FINISH FLOAT FN FROM
%token GE GROUP_BY HAS_MORE HOST HTTPS ID IF INT ITEMS JOIN_MANY JOIN_MANY_TO_ONE JOIN_ONE
%token KEY LAG LE LEAD LEFT_JOIN_MANY LEFT_JOIN_MANY_TO_ONE LEFT_JOIN_ONE LIMIT LINK_HEADER
%token LOWER MASK MAX MAX_PAGES MEAN MEDIAN MIDDLE MIN MODE NAMES NE NEXT NONE NOT OK ON OR
%token ORDER_BY PAGE_NUMBER PAGINATE PARAM PARTITION_BY PATH PERCENTILE PER_PAGE PIPE
%token PIPELINE PIVOT_LONGER PIVOT_WIDER POS PRIVATE PSEUDONYMIZE RANK REAL REASON REDACT
%token RENAME ROLLING_MEAN ROUND_TO ROW_NUMBER RUNNING_SUM SANITIZE_FORMULAS SCHEMA SECRET
%token SELECT SEMI_JOIN SHUFFLE SINK SORT SOURCE START STDDEV STDOUT STR SUM SUMMARIZE
%token SUPPRESS_SMALL_CELLS SUPPRESS_SMALL_GROUPS TABLE TABLETYPE TAG TEST TEXT TIMESTAMP
%token TO_DECIMAL TRIM TRUE UNION UNTRUSTED VALIDATE_TOKEN VALUES VARIANCE VERSION WHERE
%token WINDOW ZERO
%%
program: declaration | program declaration;
declaration:
    TAG ID
  | SCHEMA ID '{' fields keys '}'
  | SOURCE ID '=' input AS ID
  | PIPELINE ID params '=' flow
  | FN ID '(' arguments ')' ARROW type '{' expr '}'
  | SINK ID '=' output FROM flow
  | TEST STR '{' fixtures assertions '}';
fields: field | fields field;
field: ID ':' type alias labels constraint;
alias: %empty | FROM STR;
labels: %empty | '[' tags ']';
tags: tag | tags ',' tag;
tag: ID | SECRET | UNTRUSTED;
constraint: %empty | WHERE expr;
keys: %empty | keys KEY '(' cols ')';
type: base | base '?';
base: INT | DECIMAL | FLOAT | BOOL | TEXT | BYTES | DATE | TIMESTAMP | DURATION;
params: %empty | '(' tables ')';
tables: param | tables ',' param;
param: ID ':' TABLETYPE '(' ID ')';
arguments: %empty | args;
args: ID ':' type | args ',' ID ':' type;
input:
    DB '(' ID ',' STR ')'
  | FILEKW '(' STR ')'
  | HTTPS '(' HOST ':' STR ',' PATH ':' STR ',' AUTH ':' BEARER '(' secret ')' ','
      PAGINATE ':' pages allows ')';
secret: SECRET '(' STR ')';
pages:
    PAGE_NUMBER '(' PARAM ':' STR ',' PER_PAGE ':' POS ',' ITEMS ':' STR ',' HAS_MORE ':' STR cap ')'
  | CURSOR '(' PARAM ':' STR ',' ITEMS ':' STR ',' NEXT ':' STR cap ')'
  | LINK_HEADER '(' ITEMS ':' STR cap ')';
cap: ',' MAX_PAGES ':' POS;
allows: %empty | ',' ALLOWS ':' '[' permissions ']';
permissions: %empty | clearances;
clearances: clearance | clearances ',' clearance;
clearance: ID | SECRET;
output:
    STDOUT
  | FILEKW '(' STR file_options ')'
  | DB_UPSERT '(' ID ',' STR ',' KEY ':' col extra_keys ')';
extra_keys: %empty | ',' col extra_keys | ',' ALLOWS ':' '[' permissions ']';
file_options: %empty | ',' PRIVATE ':' boolean after_private | ',' SANITIZE_FORMULAS ':' boolean allows | ',' ALLOWS ':' '[' permissions ']';
after_private: allows | ',' SANITIZE_FORMULAS ':' boolean allows;
flow: ref | flow PIPE verb;
ref: ID | ID '.' OK | ID '.' BAD | ID '(' refs ')';
refs: ref | refs ',' ref;
col: '.' ID;
cols: col | cols ',' col;
bindings: ID ':' expr | bindings ',' ID ':' expr;
renames: ID ':' col | renames ',' ID ':' col;
orders: order | orders ',' order;
order: ASC '(' col ')' | DESC '(' col ')';
natural: ZERO | POS;
verb:
    WHERE '(' expr ')'
  | SELECT '(' cols ')' | DROP '(' cols ')' | RENAME '(' renames ')'
  | DERIVE '(' bindings ')' | SORT '(' orders ')' | LIMIT '(' natural ')'
  | DISTINCT | DEDUPE_BY '(' cols ')'
  | join '(' ref ',' ON ':' cols ')' | UNION '(' ref ')'
  | grouping SUMMARIZE '(' aggregates ')'
  | WINDOW '(' partition ORDER_BY ':' '[' orders ']' ',' windows ')'
  | PIVOT_WIDER '(' NAMES ':' col ',' VALUES ':' col ',' COLUMNS ':' '[' ids ']' ')'
  | PIVOT_LONGER '(' '[' cols ']' ',' NAMES ':' ID ',' VALUES ':' ID ')'
  | REDACT '(' cols ')' | PSEUDONYMIZE '(' col ',' KEY ':' secret ',' VERSION ':' POS ')'
  | SUPPRESS_SMALL_GROUPS '(' threshold mode ')'
  | SUPPRESS_SMALL_CELLS '(' threshold ',' COLUMNS ':' '[' cols ']' ')'
  | SHUFFLE | DECLASSIFY '(' col ',' REASON ':' STR ')';
ids: ID | ids ',' ID;
threshold: MIN ':' POS ',' DISTINCT_BY ':' col;
mode: %empty | ',' MODE ':' DROP | ',' MODE ':' MASK;
join: JOIN_ONE | JOIN_MANY_TO_ONE | JOIN_MANY | LEFT_JOIN_ONE | LEFT_JOIN_MANY_TO_ONE
    | LEFT_JOIN_MANY | SEMI_JOIN | ANTI_JOIN;
grouping: %empty | GROUP_BY '(' cols ')' PIPE;
aggregates: ID ':' agg | aggregates ',' ID ':' agg;
agg: COUNT '(' ')' | unaryagg '(' expr ')' | PERCENTILE '(' expr ',' DEC ')';
unaryagg: COUNT_DISTINCT | COUNT_IF | SUM | MEAN | STDDEV | VARIANCE | MIN | MAX | MEDIAN;
partition: %empty | PARTITION_BY ':' '[' cols ']' ',';
windows: ID ':' win | windows ',' ID ':' win;
win: LAG '(' expr ')' | LEAD '(' expr ')' | ROW_NUMBER '(' ')' | RANK '(' ')'
   | RUNNING_SUM '(' expr ')' | ROLLING_MEAN '(' expr ',' POS ')';
expr: disj | disj COALESCE expr;
disj: conj | disj OR conj;
conj: comparison | conj AND comparison;
comparison: add | add cmp add;
cmp: EQ | NE | '<' | '>' | LE | GE;
add: product | add '+' product | add '-' product;
product: unary | product '*' unary | product '/' unary;
unary: postfix | '-' unary | NOT unary;
postfix: primary | postfix '.' method;
method: TRIM | LOWER | EMPTY | CONTAINS '(' expr ')' | ROUND_TO '(' natural ')';
primary:
    literal | ID | col | ID '(' expressions ')' | '(' expr ')'
  | IF expr '{' expr '}' ELSE '{' expr '}'
  | START expr segments FINISH
  | BUCKET '(' expr ',' POS ')' | COARSEN '(' expr ')'
  | VALIDATE_TOKEN '(' expr ')' | TO_DECIMAL '(' expr ')';
segments: %empty | segments MIDDLE expr;
expressions: %empty | exprs;
exprs: expr | exprs ',' expr;
boolean: TRUE | FALSE;
literal: natural | DEC | REAL | STR | boolean | NONE | DATE '(' STR ')' | TIMESTAMP '(' STR ')'
       | DURATION '(' STR ')' | BYTES '(' STR ')';
fixtures: %empty | fixtures fixture;
fixture:
    FAKE_DB '(' ID ',' table ')' | FAKE_FILE '(' ID ',' table ')'
  | FAKE_HTTPS '(' ID ',' STR more_pages ')' | FAKE_SECRET '(' STR ',' STR ')';
more_pages: %empty | more_pages ',' STR;
assertions: assertion | assertions assertion;
assertion: ASSERT expr | ASSERT TABLE '(' ref ')' EQ table;
table: TABLE '{' table_rows '}';
table_rows:
    '|' headers '|' '|' separators '|' {
        if ($2 != $5) { yyerror("separator width"); YYABORT; }
        $$ = $2;
    }
  | table_rows '|' cells '|' {
        if ($1 != $3) { yyerror("row width"); YYABORT; }
        $$ = $1;
    };
headers: ID { $$ = 1; } | headers '|' ID { $$ = $1 + 1; };
separators: DASH { $$ = 1; } | separators '|' DASH { $$ = $1 + 1; };
cells: expr { $$ = 1; } | cells '|' expr { $$ = $1 + 1; };
