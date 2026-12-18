#include "lexer.h"
#include "parser.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const struct { const char *word; int token; } words[] = {
    {"abs", ABS},
    {"allows", ALLOWS},
    {"and", AND},
    {"anti_join", ANTI_JOIN},
    {"as", AS},
    {"asc", ASC},
    {"assert", ASSERT},
    {"bad", BAD},
    {"Bool", BOOL},
    {"bucket", BUCKET},
    {"Bytes", BYTES},
    {"ceil", CEIL},
    {"coarsen", COARSEN},
    {"columns", COLUMNS},
    {"contains", CONTAINS},
    {"count", COUNT},
    {"count_distinct", COUNT_DISTINCT},
    {"count_if", COUNT_IF},
    {"date", DATE_PART},
    {"Date", DATE},
    {"day", DAY},
    {"db", DB},
    {"db_upsert", DB_UPSERT},
    {"Decimal", DECIMAL},
    {"declassify", DECLASSIFY},
    {"dedupe_by", DEDUPE_BY},
    {"derive", DERIVE},
    {"desc", DESC},
    {"distinct", DISTINCT},
    {"distinct_by", DISTINCT_BY},
    {"dow", DOW},
    {"drop", DROP},
    {"Duration", DURATION},
    {"else", ELSE},
    {"empty", EMPTY},
    {"ends_with", ENDS_WITH},
    {"extra_columns", EXTRA_COLUMNS},
    {"fake_db", FAKE_DB},
    {"fake_file", FAKE_FILE},
    {"fake_secret", FAKE_SECRET},
    {"false", FALSE},
    {"file", FILEKW},
    {"Float", FLOAT},
    {"floor", FLOOR},
    {"fn", FN},
    {"from", FROM},
    {"group_by", GROUP_BY},
    {"hour", HOUR},
    {"if", IF},
    {"ignore", IGNORE},
    {"import", IMPORT},
    {"in", IN},
    {"Int", INT},
    {"join_many", JOIN_MANY},
    {"join_many_to_one", JOIN_MANY_TO_ONE},
    {"join_one", JOIN_ONE},
    {"key", KEY},
    {"lag", LAG},
    {"lead", LEAD},
    {"left_join_many", LEFT_JOIN_MANY},
    {"left_join_many_to_one", LEFT_JOIN_MANY_TO_ONE},
    {"left_join_one", LEFT_JOIN_ONE},
    {"len", LEN},
    {"let", LET},
    {"limit", LIMIT},
    {"lower", LOWER},
    {"mask", MASK},
    {"max", MAX},
    {"mean", MEAN},
    {"median", MEDIAN},
    {"min", MIN},
    {"mode", MODE},
    {"month", MONTH},
    {"names", NAMES},
    {"none", NONE},
    {"not", NOT},
    {"ok", OK},
    {"on", ON},
    {"or", OR},
    {"order_by", ORDER_BY},
    {"param", PARAM},
    {"partition_by", PARTITION_BY},
    {"percentile", PERCENTILE},
    {"pipeline", PIPELINE},
    {"pivot_longer", PIVOT_LONGER},
    {"pivot_wider", PIVOT_WIDER},
    {"private", PRIVATE},
    {"pseudonymize", PSEUDONYMIZE},
    {"quarantine", QUARANTINE},
    {"rank", RANK},
    {"reason", REASON},
    {"redact", REDACT},
    {"reject", REJECT},
    {"rename", RENAME},
    {"replace", REPLACE},
    {"rolling_mean", ROLLING_MEAN},
    {"round_to", ROUND_TO},
    {"row_number", ROW_NUMBER},
    {"running_sum", RUNNING_SUM},
    {"sanitize_formulas", SANITIZE_FORMULAS},
    {"schema", SCHEMA},
    {"secret", SECRET},
    {"select", SELECT},
    {"semi_join", SEMI_JOIN},
    {"shuffle", SHUFFLE},
    {"sink", SINK},
    {"slice", SLICE},
    {"sort", SORT},
    {"source", SOURCE},
    {"split", SPLIT},
    {"starts_with", STARTS_WITH},
    {"stddev", STDDEV},
    {"stdout", STDOUT},
    {"sum", SUM},
    {"summarize", SUMMARIZE},
    {"suppress_small_cells", SUPPRESS_SMALL_CELLS},
    {"suppress_small_groups", SUPPRESS_SMALL_GROUPS},
    {"table", TABLE},
    {"Table", TABLETYPE},
    {"tag", TAG},
    {"test", TEST},
    {"Text", TEXT},
    {"Timestamp", TIMESTAMP},
    {"to_decimal", TO_DECIMAL},
    {"to_float", TO_FLOAT},
    {"to_int", TO_INT},
    {"trim", TRIM},
    {"true", TRUE},
    {"try_parse_bool", TRY_PARSE_BOOL},
    {"try_parse_date", TRY_PARSE_DATE},
    {"try_parse_decimal", TRY_PARSE_DECIMAL},
    {"try_parse_float", TRY_PARSE_FLOAT},
    {"try_parse_int", TRY_PARSE_INT},
    {"try_parse_timestamp", TRY_PARSE_TIMESTAMP},
    {"union", UNION},
    {"untrusted", UNTRUSTED},
    {"upper", UPPER},
    {"validate_pattern", VALIDATE_PATTERN},
    {"validate_token", VALIDATE_TOKEN},
    {"values", VALUES},
    {"variance", VARIANCE},
    {"version", VERSION},
    {"where", WHERE},
    {"window", WINDOW},
    {"year", YEAR},
};

static unsigned char *buf;
static size_t pos, depth, count, *holes;

void yyerror(const char *message) {
    fprintf(stderr, "byte %zu: %s\n", pos, message);
}

static int valid(size_t n) {
    for (size_t i = 0; i < n;) {
        unsigned c = buf[i++];
        if (c < 128) {
            if ((c < 32 && c != 9 && c != 10 && c != 13) || c == 127) return 0;
            continue;
        }
        if (c < 194 || c > 244) return 0;
        int k = c < 224 ? 1 : c < 240 ? 2 : 3;
        unsigned min = k == 1 ? 128 : k == 2 ? 2048 : 65536;
        c &= 127u >> (k + 1);
        while (k--) {
            if (i == n || (buf[i] & 192) != 128) return 0;
            c = c * 64 + (buf[i++] & 63);
        }
        if (c < min || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff) ||
            c <= 159 || c == 0xad || c == 0x34f || c == 0x61c ||
            (c >= 0x115f && c <= 0x1160) || (c >= 0x17b4 && c <= 0x17b5) ||
            (c >= 0x180b && c <= 0x180f) || (c >= 0x200b && c <= 0x200f) ||
            (c >= 0x2028 && c <= 0x202e) || (c >= 0x2060 && c <= 0x206f) ||
            c == 0x3164 || (c >= 0xfe00 && c <= 0xfe0f) || c == 0xfeff ||
            c == 0xffa0 || (c >= 0xfff0 && c <= 0xfffb) ||
            (c >= 0x1bca0 && c <= 0x1bca3) || (c >= 0x1d173 && c <= 0x1d17a) ||
            (c >= 0xe0000 && c <= 0xe0fff)) return 0;
    }
    return 1;
}

int load(void) {
    size_t n = 0, cap = 4096;
    buf = malloc(cap);
    if (!buf) return 0;
    int c;
    while ((c = getchar()) != EOF) {
        if (n + 3 >= cap) {
            cap *= 2;
            buf = realloc(buf, cap);
            if (!buf) return 0;
        }
        buf[n++] = (unsigned char)c;
    }
    memset(buf + n, 0, 3);
    holes = calloc(n / 2 + 1, sizeof *holes);
    if (!holes || ferror(stdin) || !valid(n)) {
        yyerror("invalid input");
        return 0;
    }
    return 1;
}

static int string_part(int resumed) {
    while (buf[pos]) {
        int c = buf[pos++];
        if (c == '"') return resumed ? FINISH : STR;
        if (c < 32) return YYUNDEF;
        if (c == '\\') {
            if (!buf[pos] || !strchr("\"\\nrt$", buf[pos++])) return YYUNDEF;
        } else if (c == '$' && buf[pos] == '{') {
            pos++;
            holes[count++] = depth;
            return resumed ? MIDDLE : START;
        }
    }
    return YYUNDEF;
}

static int letter(int c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static int digit(int c) { return c >= '0' && c <= '9'; }

int yylex(void) {
    while (buf[pos] && strchr(" \t\r\n", buf[pos])) pos++;
    size_t start = pos;
    int c = buf[pos];
    if (!c) return count ? YYUNDEF : 0;
    pos++;
    if (letter(c)) {
        while (letter(buf[pos]) || digit(buf[pos])) pos++;
        for (size_t i = 0; i < sizeof words / sizeof *words; i++)
            if (strlen(words[i].word) == pos - start &&
                !memcmp(buf + start, words[i].word, pos - start)) return words[i].token;
        return ID;
    }
    if (digit(c)) {
        if (c == '0' && digit(buf[pos])) return YYUNDEF;
        while (digit(buf[pos])) pos++;
        int token = c == '0' ? ZERO : POS;
        if (buf[pos] == '.' && digit(buf[pos+1])) {
            size_t dot = pos++;
            while (digit(buf[pos])) pos++;
            if (pos - dot > 19 && buf[pos] != 'f') return YYUNDEF;
            token = DEC;
        }
        if (buf[pos] == 'f') { pos++; token = REAL; }
        return letter(buf[pos]) || digit(buf[pos]) ? YYUNDEF : token;
    }
    if (c == '"') return string_part(0);
    if (c == '{') depth++;
    if (c == '}') {
        if (count && holes[count-1] == depth) {
            count--;
            return string_part(1);
        }
        if (!depth) return YYUNDEF;
        depth--;
    }
    if (c == '-' && buf[pos] == '-' && buf[pos+1] == '-') {
        pos += 2;
        return DASH;
    }
    static const struct { char pair[3]; int token; } pairs[] = {
        {"|>", PIPE}, {"->", ARROW}, {"??", COALESCE}, {"==", EQ},
        {"!=", NE}, {"<=", LE}, {">=", GE}
    };
    for (size_t i = 0; i < sizeof pairs / sizeof *pairs; i++)
        if (!memcmp(buf + start, pairs[i].pair, 2)) { pos++; return pairs[i].token; }
    return strchr("{}()[]|:,.?=<>+*-/%", c) ? c : YYUNDEF;
}
