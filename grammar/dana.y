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
%token SELECT SEMI_JOIN SHUFFLE SINGLE SINK SORT SOURCE START STDDEV STDOUT STR SUM SUMMARIZE
%token SUPPRESS_SMALL_CELLS SUPPRESS_SMALL_GROUPS TABLE TABLETYPE TAG TEST TEXT TIMESTAMP
%token TO_DECIMAL TRIM TRUE UNION UNTRUSTED VALIDATE_TOKEN VALUES VARIANCE VERSION WHERE
%token WINDOW ZERO
%%
program: declaration | program declaration;
declaration:
    TAG conf_name
  | SCHEMA ID '{' schema_body '}'
  | SOURCE name '=' input AS ID
  | PIPELINE name params '=' flow
  | FN name '(' arguments ')' ARROW type '{' expr '}'
  | SINK name '=' output FROM flow
  | TEST STR '{' fixtures assertions '}';
name: conf_name | UNTRUSTED;
conf_name: non_key_name | KEY;
non_key_name:
    ID | ALLOWS | ANTI_JOIN | ASC | AUTH | BAD | BEARER | BUCKET | COARSEN | COLUMNS
  | CONTAINS | COUNT | COUNT_DISTINCT | COUNT_IF | CURSOR | DB | DB_UPSERT | DECLASSIFY
  | DEDUPE_BY | DERIVE | DESC | DISTINCT | DISTINCT_BY | DROP | EMPTY | FAKE_DB | FAKE_FILE
  | FAKE_HTTPS | FAKE_SECRET | FILEKW | GROUP_BY | HAS_MORE | HOST | HTTPS | ITEMS | JOIN_MANY
  | JOIN_MANY_TO_ONE | JOIN_ONE | LAG | LEAD | LEFT_JOIN_MANY | LEFT_JOIN_MANY_TO_ONE
  | LEFT_JOIN_ONE | LIMIT | LINK_HEADER | LOWER | MASK | MAX | MAX_PAGES | MEAN | MEDIAN | MIN
  | MODE | NAMES | NEXT | OK | ON | ORDER_BY | PAGE_NUMBER | PAGINATE | PARAM | PARTITION_BY
  | PATH | PERCENTILE | PER_PAGE | PIVOT_LONGER | PIVOT_WIDER | PRIVATE | PSEUDONYMIZE | RANK
  | REASON | REDACT | RENAME | ROLLING_MEAN | ROUND_TO | ROW_NUMBER | RUNNING_SUM
  | SANITIZE_FORMULAS | SECRET | SELECT | SEMI_JOIN | SHUFFLE | SINGLE | SORT | STDDEV | STDOUT
  | SUM | SUMMARIZE | SUPPRESS_SMALL_CELLS | SUPPRESS_SMALL_GROUPS | TO_DECIMAL | TRIM | UNION
  | VALIDATE_TOKEN | VALUES | VARIANCE | VERSION | WINDOW;
field_no_key_name: non_key_name | UNTRUSTED;
var_name:
    ID | ALLOWS | ANTI_JOIN | ASC | AUTH | BAD | BEARER | COLUMNS | CONTAINS | COUNT
  | COUNT_DISTINCT | COUNT_IF | CURSOR | DB | DB_UPSERT | DECLASSIFY | DEDUPE_BY | DERIVE
  | DESC | DISTINCT | DISTINCT_BY | DROP | EMPTY | FAKE_DB | FAKE_FILE | FAKE_HTTPS
  | FAKE_SECRET | FILEKW | GROUP_BY | HAS_MORE | HOST | HTTPS | ITEMS | JOIN_MANY
  | JOIN_MANY_TO_ONE | JOIN_ONE | KEY | LAG | LEAD | LEFT_JOIN_MANY | LEFT_JOIN_MANY_TO_ONE
  | LEFT_JOIN_ONE | LIMIT | LINK_HEADER | LOWER | MASK | MAX | MAX_PAGES | MEAN | MEDIAN | MIN
  | MODE | NAMES | NEXT | OK | ON | ORDER_BY | PAGE_NUMBER | PAGINATE | PARAM | PARTITION_BY
  | PATH | PERCENTILE | PER_PAGE | PIVOT_LONGER | PIVOT_WIDER | PRIVATE | PSEUDONYMIZE | RANK
  | REASON | REDACT | RENAME | ROLLING_MEAN | ROUND_TO | ROW_NUMBER | RUNNING_SUM
  | SANITIZE_FORMULAS | SECRET | SELECT | SEMI_JOIN | SHUFFLE | SINGLE | SORT | STDDEV | STDOUT
  | SUM | SUMMARIZE | SUPPRESS_SMALL_CELLS | SUPPRESS_SMALL_GROUPS | TRIM | UNION | UNTRUSTED
  | VALUES | VARIANCE | VERSION | WINDOW;
schema_body:
    field_no_key_name ':' type alias labels constraint schema_tail
  | KEY ':' type alias labels constraint schema_tail;
schema_tail:
    %empty
  | field_no_key_name ':' type alias labels constraint schema_tail
  | KEY ':' type alias labels constraint schema_tail
  | KEY '(' cols ')' keys;
alias: %empty | FROM STR;
labels: %empty | '[' tags ']';
tags: name | tags ',' name;
constraint: %empty | WHERE expr;
keys: %empty | KEY '(' cols ')' keys;
type: base | base '?';
base: INT | DECIMAL | FLOAT | BOOL | TEXT | BYTES | DATE | TIMESTAMP | DURATION;
params: %empty | '(' tables ')';
tables: param | tables ',' param;
param: name ':' TABLETYPE '(' ID ')';
arguments: %empty | args;
args: var_name ':' type | args ',' var_name ':' type;
input:
    DB '(' ID ',' STR ')'
  | FILEKW '(' STR ')'
  | HTTPS '(' HOST ':' STR ',' PATH ':' STR ',' https_tail ')';
https_tail:
    AUTH ':' BEARER '(' secret ')' ',' PAGINATE ':' pages allows
  | PAGINATE ':' pages allows;
secret: SECRET '(' STR ')';
pages:
    SINGLE '(' ITEMS ':' STR ')'
  | PAGE_NUMBER '(' PARAM ':' STR ',' PER_PAGE ':' POS ',' ITEMS ':' STR ',' HAS_MORE ':' STR cap ')'
  | CURSOR '(' PARAM ':' STR ',' ITEMS ':' STR ',' NEXT ':' STR cap ')'
  | LINK_HEADER '(' ITEMS ':' STR cap ')';
cap: ',' MAX_PAGES ':' POS;
allows: %empty | ',' ALLOWS ':' '[' permissions ']';
permissions: %empty | clearances;
clearances: clearance | clearances ',' clearance;
clearance: conf_name;
output:
    STDOUT
  | FILEKW '(' STR file_options ')'
  | DB_UPSERT '(' ID ',' STR ',' KEY ':' col extra_keys ')';
extra_keys: %empty | ',' col extra_keys | ',' ALLOWS ':' '[' permissions ']';
file_options: %empty | ',' PRIVATE ':' boolean after_private | ',' SANITIZE_FORMULAS ':' boolean allows | ',' ALLOWS ':' '[' permissions ']';
after_private: allows | ',' SANITIZE_FORMULAS ':' boolean allows;
flow: ref | flow PIPE verb;
ref: name | name '.' OK | name '.' BAD | name '(' refs ')';
refs: ref | refs ',' ref;
col: '.' name;
cols: col | cols ',' col;
bindings: name ':' expr | bindings ',' name ':' expr;
renames: name ':' col | renames ',' name ':' col;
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
  | PIVOT_LONGER '(' '[' cols ']' ',' NAMES ':' name ',' VALUES ':' name ')'
  | REDACT '(' cols ')' | PSEUDONYMIZE '(' col ',' KEY ':' secret ',' VERSION ':' POS ')'
  | SUPPRESS_SMALL_GROUPS '(' threshold mode ')'
  | SUPPRESS_SMALL_CELLS '(' threshold ',' COLUMNS ':' '[' cols ']' ')'
  | SHUFFLE | DECLASSIFY '(' col ',' REASON ':' STR ')';
ids: name | ids ',' name;
threshold: MIN ':' POS ',' DISTINCT_BY ':' col;
mode: %empty | ',' MODE ':' DROP | ',' MODE ':' MASK;
join: JOIN_ONE | JOIN_MANY_TO_ONE | JOIN_MANY | LEFT_JOIN_ONE | LEFT_JOIN_MANY_TO_ONE
    | LEFT_JOIN_MANY | SEMI_JOIN | ANTI_JOIN;
grouping: %empty | GROUP_BY '(' cols ')' PIPE;
aggregates: name ':' agg | aggregates ',' name ':' agg;
agg: COUNT '(' ')' | unaryagg '(' expr ')' | PERCENTILE '(' expr ',' DEC ')';
unaryagg: COUNT_DISTINCT | COUNT_IF | SUM | MEAN | STDDEV | VARIANCE | MIN | MAX | MEDIAN;
partition: %empty | PARTITION_BY ':' '[' cols ']' ',';
windows: name ':' win | windows ',' name ':' win;
win: LAG '(' expr ')' | LEAD '(' expr ')' | ROW_NUMBER '(' ')' | RANK '(' ')'
   | RUNNING_SUM '(' expr ')' | ROLLING_MEAN '(' expr ',' POS ')';
expr: disj | disj COALESCE expr;
disj: conj | disj OR conj;
conj: comparison | conj AND comparison;
comparison: add | add cmp add;
cmp: EQ | NE | '<' | '>' | LE | GE;
add: product | add '+' product | add '-' product;
product: unary | product '*' unary | product '/' unary;
unary: postfix | '-' postfix | NOT unary;
postfix: primary | postfix '.' method;
method: TRIM | LOWER | EMPTY | CONTAINS '(' expr ')' | ROUND_TO '(' natural ')';
primary:
    literal | var_name | col | var_name '(' expressions ')' | '(' expr ')'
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
    FAKE_DB '(' name ',' table ')' | FAKE_FILE '(' name ',' table ')'
  | FAKE_HTTPS '(' name ',' STR more_pages ')' | FAKE_SECRET '(' STR ',' STR ')';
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
headers: name { $$ = 1; } | headers '|' name { $$ = $1 + 1; };
separators: DASH { $$ = 1; } | separators '|' DASH { $$ = $1 + 1; };
cells: expr { $$ = 1; } | cells '|' expr { $$ = $1 + 1; };
