%{
#include "lexer.h"
%}
%define lr.type ielr
%define parse.error detailed
%expect 0
%token ABS ALLOWS AND ANTI_JOIN ARROW AS ASC ASSERT BAD BOOL BUCKET BYTES CEIL COALESCE
%token COARSEN COLUMNS CONTAINS COUNT COUNT_DISTINCT COUNT_IF DASH DATE DATE_PART DAY DB DB_UPSERT
%token DEC DECIMAL DECLASSIFY DEDUPE_BY DERIVE DESC DISTINCT DISTINCT_BY DOW DROP DURATION ELSE
%token EMPTY ENDS_WITH EQ EXTRA_COLUMNS FAKE_DB FAKE_FILE FAKE_SECRET FALSE FILEKW FINISH FLOAT FLOOR FN FROM
%token GE GROUP_BY HOUR ID IF IGNORE IMPORT IN INT JOIN_MANY JOIN_MANY_TO_ONE JOIN_ONE
%token KEY LAG LE LEAD LEFT_JOIN_MANY LEFT_JOIN_MANY_TO_ONE LEFT_JOIN_ONE LEN LET LIMIT
%token LOWER MASK MAX MEAN MEDIAN MIDDLE MIN MODE MONTH NAMES NE NONE NOT OK ON OR
%token ORDER_BY PARAM PARTITION_BY PERCENTILE PIPE
%token PIPELINE PIVOT_LONGER PIVOT_WIDER POS PRIVATE PSEUDONYMIZE QUARANTINE RANK REAL REASON REDACT REJECT
%token RENAME REPLACE ROLLING_MEAN ROUND_TO ROW_NUMBER RUNNING_SUM SANITIZE_FORMULAS SCHEMA SECRET
%token SELECT SEMI_JOIN SHUFFLE SINK SLICE SORT SOURCE SPLIT START STARTS_WITH STDDEV STDOUT STR SUM SUMMARIZE
%token SUPPRESS_SMALL_CELLS SUPPRESS_SMALL_GROUPS TABLE TABLETYPE TAG TEST TEXT TIMESTAMP
%token TO_DECIMAL TO_FLOAT TO_INT TRIM TRUE TRY_PARSE_BOOL TRY_PARSE_DATE TRY_PARSE_DECIMAL TRY_PARSE_FLOAT
%token TRY_PARSE_INT TRY_PARSE_TIMESTAMP UNION UNTRUSTED UPPER VALIDATE_PATTERN VALIDATE_TOKEN VALUES VARIANCE VERSION WHERE
%token WINDOW YEAR ZERO
%%
program: declaration | program declaration;
declaration:
    TAG conf_name
  | SCHEMA ID '{' schema_body '}'
  | SOURCE name '=' input AS ID
  | PIPELINE name table_params '=' flow
  | FN var_name '(' arguments ')' ARROW type '{' expr '}'
  | SINK name '=' output FROM flow
  | TEST STR '{' fixtures assertions '}'
  | PARAM var_name ':' type param_default
  | IMPORT STR;
param_default: %empty | '=' signed_literal;
signed_literal: literal | '-' natural | '-' DEC | '-' REAL;
name: conf_name | UNTRUSTED;
conf_name: non_key_name | KEY;
non_key_name:
    ID | ABS | ALLOWS | ANTI_JOIN | ASC | BAD | BUCKET | CEIL | COARSEN | COLUMNS
  | CONTAINS | COUNT | COUNT_DISTINCT | COUNT_IF | DATE_PART | DAY | DB | DB_UPSERT | DECLASSIFY
  | DEDUPE_BY | DERIVE | DESC | DISTINCT | DISTINCT_BY | DOW | DROP | EMPTY | ENDS_WITH | EXTRA_COLUMNS
  | FAKE_DB | FAKE_FILE | FAKE_SECRET | FILEKW | FLOOR | GROUP_BY | HOUR | IGNORE | JOIN_MANY
  | JOIN_MANY_TO_ONE | JOIN_ONE | LAG | LEAD | LEFT_JOIN_MANY | LEFT_JOIN_MANY_TO_ONE
  | LEFT_JOIN_ONE | LEN | LIMIT | LOWER | MASK | MAX | MEAN | MEDIAN | MIN
  | MODE | MONTH | NAMES | OK | ON | ORDER_BY | PARTITION_BY
  | PERCENTILE | PIVOT_LONGER | PIVOT_WIDER | PRIVATE | PSEUDONYMIZE | QUARANTINE | RANK
  | REASON | REDACT | REJECT | RENAME | REPLACE | ROLLING_MEAN | ROUND_TO | ROW_NUMBER | RUNNING_SUM
  | SANITIZE_FORMULAS | SECRET | SELECT | SEMI_JOIN | SHUFFLE | SLICE | SORT | SPLIT | STARTS_WITH | STDDEV | STDOUT
  | SUM | SUMMARIZE | SUPPRESS_SMALL_CELLS | SUPPRESS_SMALL_GROUPS | TO_DECIMAL | TO_FLOAT | TO_INT | TRIM
  | TRY_PARSE_BOOL | TRY_PARSE_DATE | TRY_PARSE_DECIMAL | TRY_PARSE_FLOAT | TRY_PARSE_INT | TRY_PARSE_TIMESTAMP
  | UNION | UPPER | VALIDATE_PATTERN | VALIDATE_TOKEN | VALUES | VARIANCE | VERSION | WINDOW | YEAR;
field_no_key_name: non_key_name | UNTRUSTED;
var_name:
    ID | ABS | ALLOWS | ANTI_JOIN | ASC | BAD | CEIL | COLUMNS | CONTAINS | COUNT
  | COUNT_DISTINCT | COUNT_IF | DATE_PART | DAY | DB | DB_UPSERT | DECLASSIFY | DEDUPE_BY | DERIVE
  | DESC | DISTINCT | DISTINCT_BY | DOW | DROP | EMPTY | ENDS_WITH | EXTRA_COLUMNS | FAKE_DB | FAKE_FILE
  | FAKE_SECRET | FILEKW | FLOOR | GROUP_BY | HOUR | IGNORE | JOIN_MANY
  | JOIN_MANY_TO_ONE | JOIN_ONE | KEY | LAG | LEAD | LEFT_JOIN_MANY | LEFT_JOIN_MANY_TO_ONE
  | LEFT_JOIN_ONE | LEN | LIMIT | LOWER | MASK | MAX | MEAN | MEDIAN | MIN
  | MODE | MONTH | NAMES | OK | ON | ORDER_BY | PARTITION_BY
  | PERCENTILE | PIVOT_LONGER | PIVOT_WIDER | PRIVATE | PSEUDONYMIZE | QUARANTINE | RANK
  | REASON | REDACT | REJECT | RENAME | REPLACE | ROLLING_MEAN | ROUND_TO | ROW_NUMBER | RUNNING_SUM
  | SANITIZE_FORMULAS | SECRET | SELECT | SEMI_JOIN | SHUFFLE | SLICE | SORT | SPLIT | STARTS_WITH | STDDEV | STDOUT
  | SUM | SUMMARIZE | SUPPRESS_SMALL_CELLS | SUPPRESS_SMALL_GROUPS | TRIM | UNION | UNTRUSTED | UPPER
  | VALUES | VARIANCE | VERSION | WINDOW | YEAR;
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
table_params: %empty | '(' tables ')';
tables: table_param | tables ',' table_param;
table_param: name ':' TABLETYPE '(' ID ')';
arguments: %empty | args;
args: var_name ':' type | args ',' var_name ':' type;
input:
    DB '(' ID ',' STR ')'
  | FILEKW '(' file_path file_input_options ')';
file_path: STR | START var_name path_segments FINISH;
path_segments: %empty | path_segments MIDDLE var_name;
file_input_options:
    %empty
  | ',' EXTRA_COLUMNS ':' extra_columns_mode;
extra_columns_mode: REJECT | IGNORE | QUARANTINE;
secret: SECRET '(' STR ')';
allows: %empty | ',' ALLOWS ':' '[' permissions ']';
permissions: %empty | clearances;
clearances: clearance | clearances ',' clearance;
clearance: conf_name;
output:
    STDOUT
  | FILEKW '(' file_path file_options ')'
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
expr: disj | disj COALESCE expr | LET var_name '=' expr IN expr;
disj: conj | disj OR conj;
conj: comparison | conj AND comparison;
comparison: add | add cmp add;
cmp: EQ | NE | '<' | '>' | LE | GE;
add: product | add '+' product | add '-' product;
product: unary | product '*' unary | product '/' unary | product '%' unary;
unary: postfix | '-' postfix | NOT unary;
postfix: primary | postfix '.' method;
method:
    TRIM | LOWER | UPPER | LEN | EMPTY
  | YEAR | MONTH | DAY | HOUR | DOW | DATE_PART
  | ABS | FLOOR | CEIL
  | CONTAINS '(' expr ')' | STARTS_WITH '(' expr ')' | ENDS_WITH '(' expr ')'
  | REPLACE '(' expr ',' expr ')' | SLICE '(' expr ',' expr ')' | SPLIT '(' expr ',' expr ')'
  | ROUND_TO '(' natural ')';
primary:
    literal | var_name | col | var_name '(' expressions ')' | '(' expr ')'
  | if_expr
  | START expr segments FINISH
  | BUCKET '(' expr ',' POS ')' | COARSEN '(' expr ')'
  | VALIDATE_TOKEN '(' expr ')' | VALIDATE_PATTERN '(' expr ',' STR ')'
  | TO_DECIMAL '(' expr ')' | TO_INT '(' expr ')' | TO_FLOAT '(' expr ')'
  | TRY_PARSE_INT '(' expr ')' | TRY_PARSE_DECIMAL '(' expr ')' | TRY_PARSE_FLOAT '(' expr ')'
  | TRY_PARSE_BOOL '(' expr ')' | TRY_PARSE_DATE '(' expr ')' | TRY_PARSE_TIMESTAMP '(' expr ')';
if_expr: IF expr '{' expr '}' ELSE else_branch;
else_branch: '{' expr '}' | if_expr;
segments: %empty | segments MIDDLE expr;
expressions: %empty | exprs;
exprs: expr | exprs ',' expr;
boolean: TRUE | FALSE;
literal: natural | DEC | REAL | STR | boolean | NONE | DATE '(' STR ')' | TIMESTAMP '(' STR ')'
       | DURATION '(' STR ')' | BYTES '(' STR ')';
fixtures: %empty | fixtures fixture;
fixture:
    FAKE_DB '(' name ',' table ')' | FAKE_FILE '(' name ',' table ')'
  | FAKE_SECRET '(' STR ',' STR ')';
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
