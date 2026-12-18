#![forbid(unsafe_code)]
use super::{Diagnostic, FileId, Span};

#[path = "lexer_words.rs"]
mod lexer_words;
use lexer_words::keyword_token;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Abs,
    Allows,
    And,
    AntiJoin,
    As,
    Asc,
    Assert,
    Bad,
    TyBool,
    Bucket,
    TyBytes,
    Ceil,
    Coarsen,
    Columns,
    Contains,
    Count,
    CountDistinct,
    CountIf,
    DatePart,
    TyDate,
    Day,
    Db,
    DbUpsert,
    TyDecimal,
    Declassify,
    DedupeBy,
    Derive,
    Desc,
    Distinct,
    DistinctBy,
    Dow,
    Drop,
    TyDuration,
    Else,
    Empty,
    EndsWith,
    ExtraColumns,
    FakeDb,
    FakeFile,
    FakeSecret,
    False,
    FileKw,
    TyFloat,
    Floor,
    Fn,
    From,
    GroupBy,
    Hour,
    If,
    Ignore,
    Import,
    In,
    TyInt,
    JoinMany,
    JoinManyToOne,
    JoinOne,
    Key,
    Lag,
    Lead,
    LeftJoinMany,
    LeftJoinManyToOne,
    LeftJoinOne,
    Len,
    Let,
    Limit,
    Lower,
    Mask,
    Max,
    Mean,
    Median,
    Min,
    Mode,
    Month,
    Names,
    NoneKw,
    Not,
    OkKw,
    On,
    Or,
    OrderBy,
    Param,
    PartitionBy,
    Percentile,
    Pipeline,
    PivotLonger,
    PivotWider,
    Private,
    Pseudonymize,
    Quarantine,
    Rank,
    Reason,
    Redact,
    Reject,
    Rename,
    Replace,
    RollingMean,
    RoundTo,
    RowNumber,
    RunningSum,
    SanitizeFormulas,
    Schema,
    Secret,
    Select,
    SemiJoin,
    Shuffle,
    Sink,
    Slice,
    Sort,
    Source,
    Split,
    StartsWith,
    Stddev,
    Stdout,
    Sum,
    Summarize,
    SuppressSmallCells,
    SuppressSmallGroups,
    Table,
    TableType,
    Tag,
    Test,
    TyText,
    TyTimestamp,
    ToDecimal,
    ToFloat,
    ToInt,
    Trim,
    True,
    TryParseBool,
    TryParseDate,
    TryParseDecimal,
    TryParseFloat,
    TryParseInt,
    TryParseTimestamp,
    Union,
    Untrusted,
    Upper,
    ValidatePattern,
    ValidateToken,
    Values,
    Variance,
    Version,
    Where,
    Window,
    Year,
    Id(String),
    Zero,
    Pos(String),
    Dec(String),
    Real(String),
    Str(String),
    Start(String),
    Middle(String),
    Finish(String),
    Dash,
    Pipe,
    Arrow,
    Coalesce,
    Eq,
    Ne,
    Le,
    Ge,
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Bar,
    Colon,
    Comma,
    Dot,
    Question,
    Assign,
    Lt,
    Gt,
    Plus,
    Star,
    Minus,
    Slash,
    Percent,
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub lexeme: String,
}

const MAX_TOKENS: usize = 131_072;

fn is_letter(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn push_token(tokens: &mut Vec<Token>, token: Token) -> Result<(), Diagnostic> {
    if tokens.len() >= MAX_TOKENS {
        return Err(Diagnostic::new(
            "E0001",
            Some(token.span),
            "source exceeds maximum token limit",
        ));
    }
    tokens.push(token);
    Ok(())
}

pub fn lex(src: &str) -> Result<Vec<Token>, Diagnostic> {
    lex_with_file(FileId(0), src)
}

pub fn lex_with_file(file: FileId, src: &str) -> Result<Vec<Token>, Diagnostic> {
    let span = |s: usize, e: usize| Span::in_file(file, s, e);
    for (idx, ch) in src.char_indices() {
        if crate::host::is_forbidden_scalar(ch) {
            return Err(Diagnostic::new(
                "E0001",
                Some(span(idx, idx)),
                format!("invalid UTF-8 or forbidden Unicode scalar at byte {idx}"),
            ));
        }
    }
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    let mut depth = 0usize;
    let mut holes: Vec<usize> = Vec::new();
    let mut tokens = Vec::new();

    while pos < bytes.len() {
        while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\r' | b'\n') {
            pos += 1;
        }
        if pos >= bytes.len() {
            break;
        }
        let start = pos;
        let b = bytes[pos];
        pos += 1;

        if is_letter(b) {
            while pos < bytes.len() && (is_letter(bytes[pos]) || bytes[pos].is_ascii_digit()) {
                pos += 1;
            }
            let word = &src[start..pos];
            let kind = keyword_token(word).unwrap_or_else(|| TokenKind::Id(word.to_owned()));
            push_token(
                &mut tokens,
                Token {
                    kind,
                    span: span(start, pos),
                    lexeme: word.to_owned(),
                },
            )?;
            continue;
        }

        if b.is_ascii_digit() {
            if b == b'0' && pos < bytes.len() && bytes[pos].is_ascii_digit() {
                return Err(Diagnostic::new(
                    "E0001",
                    Some(span(start, pos + 1)),
                    "leading zero in integer literal",
                ));
            }
            while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                pos += 1;
            }
            let mut is_dec = false;
            let mut is_real = false;
            if pos + 1 < bytes.len() && bytes[pos] == b'.' && bytes[pos + 1].is_ascii_digit() {
                let dot = pos;
                pos += 1;
                while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                    pos += 1;
                }
                if pos - dot > 19 && bytes.get(pos).copied() != Some(b'f') {
                    return Err(Diagnostic::new(
                        "E0001",
                        Some(span(start, pos)),
                        "decimal literal exceeds 18 fractional digits",
                    ));
                }
                is_dec = true;
            }
            if pos < bytes.len() && bytes[pos] == b'f' {
                pos += 1;
                is_real = true;
            }
            if pos < bytes.len() && (is_letter(bytes[pos]) || bytes[pos].is_ascii_digit()) {
                return Err(Diagnostic::new(
                    "E0001",
                    Some(span(start, pos + 1)),
                    "invalid numeric literal suffix",
                ));
            }
            let raw = &src[start..pos];
            let kind = if is_real {
                TokenKind::Real(raw[..raw.len() - 1].to_owned())
            } else if is_dec {
                TokenKind::Dec(raw.to_owned())
            } else if b == b'0' {
                TokenKind::Zero
            } else {
                TokenKind::Pos(raw.to_owned())
            };
            push_token(
                &mut tokens,
                Token {
                    kind,
                    span: span(start, pos),
                    lexeme: raw.to_owned(),
                },
            )?;
            continue;
        }

        if b == b'"' {
            let tok = lex_string_part(file, src, &mut pos, start, false, depth, &mut holes)?;
            push_token(&mut tokens, tok)?;
            continue;
        }

        if b == b'{' {
            depth += 1;
            push_token(
                &mut tokens,
                Token {
                    kind: TokenKind::LBrace,
                    span: span(start, pos),
                    lexeme: "{".into(),
                },
            )?;
            continue;
        }

        if b == b'}' {
            if holes.last().copied() == Some(depth) {
                holes.pop();
                let tok = lex_string_part(file, src, &mut pos, start, true, depth, &mut holes)?;
                push_token(&mut tokens, tok)?;
                continue;
            }
            if depth == 0 {
                return Err(Diagnostic::new(
                    "E0001",
                    Some(span(start, pos)),
                    "unmatched '}'",
                ));
            }
            depth -= 1;
            push_token(
                &mut tokens,
                Token {
                    kind: TokenKind::RBrace,
                    span: span(start, pos),
                    lexeme: "}".into(),
                },
            )?;
            continue;
        }

        if b == b'-' && bytes.get(pos) == Some(&b'-') && bytes.get(pos + 1) == Some(&b'-') {
            pos += 2;
            push_token(
                &mut tokens,
                Token {
                    kind: TokenKind::Dash,
                    span: span(start, pos),
                    lexeme: "---".into(),
                },
            )?;
            continue;
        }

        let two = bytes.get(pos).map(|&b2| [b, b2]);
        if let Some(pair_kind) = match two.as_ref() {
            Some(b"|>") => Some(TokenKind::Pipe),
            Some(b"->") => Some(TokenKind::Arrow),
            Some(b"??") => Some(TokenKind::Coalesce),
            Some(b"==") => Some(TokenKind::Eq),
            Some(b"!=") => Some(TokenKind::Ne),
            Some(b"<=") => Some(TokenKind::Le),
            Some(b">=") => Some(TokenKind::Ge),
            _ => None,
        } {
            pos += 1;
            push_token(
                &mut tokens,
                Token {
                    kind: pair_kind,
                    span: span(start, pos),
                    lexeme: src[start..pos].to_owned(),
                },
            )?;
            continue;
        }

        let single = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b'|' => TokenKind::Bar,
            b':' => TokenKind::Colon,
            b',' => TokenKind::Comma,
            b'.' => TokenKind::Dot,
            b'?' => TokenKind::Question,
            b'=' => TokenKind::Assign,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            b'+' => TokenKind::Plus,
            b'*' => TokenKind::Star,
            b'-' => TokenKind::Minus,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            _ => {
                return Err(Diagnostic::new(
                    "E0001",
                    Some(span(start, pos)),
                    "unexpected character",
                ));
            }
        };
        push_token(
            &mut tokens,
            Token {
                kind: single,
                span: span(start, pos),
                lexeme: src[start..pos].to_owned(),
            },
        )?;
    }

    if !holes.is_empty() {
        return Err(Diagnostic::new(
            "E0001",
            Some(span(bytes.len(), bytes.len())),
            "unclosed string interpolation",
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: span(bytes.len(), bytes.len()),
        lexeme: String::new(),
    });
    Ok(tokens)
}

fn lex_string_part(
    file: FileId,
    src: &str,
    pos: &mut usize,
    start: usize,
    resumed: bool,
    depth: usize,
    holes: &mut Vec<usize>,
) -> Result<Token, Diagnostic> {
    let span = |s: usize, e: usize| Span::in_file(file, s, e);
    let mut value = String::new();
    let tail = &src[*pos..];
    let mut chars = tail.char_indices();
    while let Some((off, ch)) = chars.next() {
        if ch == '"' {
            let end = *pos + off + 1;
            *pos = end;
            let kind = if resumed {
                TokenKind::Finish(value.clone())
            } else {
                TokenKind::Str(value.clone())
            };
            return Ok(Token {
                kind,
                span: span(start, end),
                lexeme: value,
            });
        }
        if (ch as u32) < 32 {
            let err_pos = *pos + off;
            return Err(Diagnostic::new(
                "E0001",
                Some(span(err_pos, err_pos + 1)),
                "raw control character in string literal",
            ));
        }
        if ch == '\\' {
            let Some((esc_off, esc)) = chars.next() else {
                let err_pos = *pos + off;
                return Err(Diagnostic::new(
                    "E0001",
                    Some(span(err_pos, src.len())),
                    "unterminated escape in string literal",
                ));
            };
            match esc {
                '"' => value.push('"'),
                '\\' => value.push('\\'),
                'n' => value.push('\n'),
                'r' => value.push('\r'),
                't' => value.push('\t'),
                '$' => value.push('$'),
                _ => {
                    let err_pos = *pos + esc_off;
                    return Err(Diagnostic::new(
                        "E0001",
                        Some(span(err_pos, err_pos + esc.len_utf8())),
                        "unknown escape sequence in string literal",
                    ));
                }
            }
        } else if ch == '$' && tail[off + 1..].starts_with('{') {
            let end = *pos + off + 2;
            *pos = end;
            holes.push(depth);
            let kind = if resumed {
                TokenKind::Middle(value.clone())
            } else {
                TokenKind::Start(value.clone())
            };
            return Ok(Token {
                kind,
                span: span(start, end),
                lexeme: value,
            });
        } else {
            value.push(ch);
        }
    }
    Err(Diagnostic::new(
        "E0001",
        Some(span(start, src.len())),
        "unterminated string literal",
    ))
}
