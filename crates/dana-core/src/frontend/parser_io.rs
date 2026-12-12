#![forbid(unsafe_code)]
use super::Parser;
use crate::frontend::{Diagnostic, Span, ast::*, lexer::TokenKind};
use crate::ir::{Base, ExtraColumns};

fn table_syntax(error: Diagnostic) -> Diagnostic {
    error.with_hint(
        "Use a literal like table { | id | | --- | | 1 | }. Start and end each row with '|', keep the same column count and put one '---' per column below the header.",
    )
}

impl Parser {
    pub(crate) fn parse_source(&mut self) -> Result<SourceDecl, Diagnostic> {
        let start = self.advance().span;
        let name = self.expect_name()?;
        self.expect(&TokenKind::Assign, "'='")?;
        let input = self.parse_input()?;
        self.expect(&TokenKind::As, "'as'")?;
        let schema = self.expect_id()?;
        let span = start.join(schema.span);
        Ok(SourceDecl {
            name,
            input,
            schema,
            span,
        })
    }

    fn parse_input(&mut self) -> Result<InputSpec, Diagnostic> {
        let start = self.cur().span;
        match self.cur().kind {
            TokenKind::Db => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let conn = self.expect_id()?;
                self.expect(&TokenKind::Comma, "','")?;
                let (table, _) = self.expect_str()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(InputSpec::Db {
                    conn,
                    table,
                    span: start.join(end),
                })
            }
            TokenKind::FileKw => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let (path, _) = self.expect_str()?;
                let extra_columns = if self.eat(&TokenKind::Comma) {
                    self.expect(&TokenKind::ExtraColumns, "'extra_columns'")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let mode = match self.cur().kind {
                        TokenKind::Reject => ExtraColumns::Reject,
                        TokenKind::Ignore => ExtraColumns::Ignore,
                        TokenKind::Quarantine => ExtraColumns::Quarantine,
                        _ => {
                            return Err(self.err(
                                "expected extra_columns mode 'reject', 'ignore', or 'quarantine'",
                            ));
                        }
                    };
                    self.advance();
                    Some(mode)
                } else {
                    None
                };
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(InputSpec::File {
                    path,
                    extra_columns,
                    span: start.join(end),
                })
            }
            _ => Err(self.err("expected db or file source input")),
        }
    }

    pub(crate) fn parse_secret(&mut self) -> Result<String, Diagnostic> {
        self.expect(&TokenKind::Secret, "'secret'")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let (name, _) = self.expect_str()?;
        self.expect(&TokenKind::RParen, "')'")?;
        Ok(name)
    }

    pub(crate) fn parse_test(&mut self) -> Result<TestDecl, Diagnostic> {
        let start = self.advance().span;
        let (title, _) = self.expect_str()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fakes = Vec::new();
        while matches!(
            self.cur().kind,
            TokenKind::FakeDb | TokenKind::FakeFile | TokenKind::FakeSecret
        ) {
            fakes.push(self.parse_fake()?);
        }
        let mut assertions = Vec::new();
        while self.at(&TokenKind::Assert) {
            assertions.push(self.parse_assertion()?);
        }
        if assertions.is_empty() {
            return Err(self.err("test block must contain at least one assertion"));
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Ok(TestDecl {
            title,
            fakes,
            assertions,
            span: start.join(end),
        })
    }

    fn parse_fake(&mut self) -> Result<FakeSpec, Diagnostic> {
        let start = self.cur().span;
        match self.advance().kind {
            TokenKind::FakeDb => {
                self.expect(&TokenKind::LParen, "'('")?;
                let src = self.expect_name()?;
                self.expect(&TokenKind::Comma, "','")?;
                let tbl = self.parse_table_lit()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(FakeSpec::Db(src, tbl, start.join(end)))
            }
            TokenKind::FakeFile => {
                self.expect(&TokenKind::LParen, "'('")?;
                let src = self.expect_name()?;
                self.expect(&TokenKind::Comma, "','")?;
                let tbl = self.parse_table_lit()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(FakeSpec::File(src, tbl, start.join(end)))
            }
            TokenKind::FakeSecret => {
                self.expect(&TokenKind::LParen, "'('")?;
                let (key, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                let (val, _) = self.expect_str()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(FakeSpec::Secret(key, val, start.join(end)))
            }
            _ => Err(self.err("expected test double")),
        }
    }

    fn parse_assertion(&mut self) -> Result<AssertionSpec, Diagnostic> {
        let start = self.advance().span;
        if self.eat(&TokenKind::Table) {
            self.expect(&TokenKind::LParen, "'('")?;
            let r = self.parse_ref()?;
            self.expect(&TokenKind::RParen, "')'")?;
            self.expect(&TokenKind::Eq, "'=='")?;
            let tbl = self.parse_table_lit()?;
            let span = start.join(tbl.span);
            Ok(AssertionSpec::TableEq(r, tbl, span))
        } else {
            let e = self.parse_expr()?;
            let span = start.join(e.span);
            Ok(AssertionSpec::Bool(e, span))
        }
    }

    fn table_bar(&mut self) -> Result<Span, Diagnostic> {
        Ok(self
            .expect(&TokenKind::Bar, "'|'")
            .map_err(table_syntax)?
            .span)
    }

    fn parse_table_lit(&mut self) -> Result<TableLit, Diagnostic> {
        let start = self
            .expect(&TokenKind::Table, "'table'")
            .map_err(table_syntax)?
            .span;
        self.expect(&TokenKind::LBrace, "'{'")
            .map_err(table_syntax)?;
        self.table_bar()?;
        let mut headers = vec![self.expect_name().map_err(table_syntax)?];
        self.table_bar()?;
        while self.cur().kind.is_name() {
            headers.push(self.expect_name()?);
            self.table_bar()?;
        }
        let separator = self.table_bar()?;
        self.expect(&TokenKind::Dash, "'---'")
            .map_err(table_syntax)?;
        self.table_bar()?;
        let mut seps = 1usize;
        while self.at(&TokenKind::Dash) {
            self.advance();
            self.table_bar()?;
            seps += 1;
        }
        let cells = if headers.len() == 1 { "cell" } else { "cells" };
        if seps != headers.len() {
            return Err(table_syntax(
                Diagnostic::new(
                    "E0002",
                    Some(separator),
                    "table separator width does not match header width",
                )
                .with_detail(format!(
                    "Expected {} separator {cells}, found {seps}.",
                    headers.len()
                )),
            ));
        }
        let mut rows = Vec::new();
        while self.at(&TokenKind::Bar) {
            let row_start = self.advance().span;
            let mut row = vec![self.parse_expr()?];
            self.table_bar()?;
            while !self.at(&TokenKind::Bar) && !self.at(&TokenKind::RBrace) {
                row.push(self.parse_expr()?);
                self.table_bar()?;
            }
            if row.len() != headers.len() {
                return Err(table_syntax(
                    Diagnostic::new(
                        "E0002",
                        Some(row_start),
                        "table row width does not match header width",
                    )
                    .with_detail(format!(
                        "In data row {}, expected {} {cells}, found {}.",
                        rows.len() + 1,
                        headers.len(),
                        row.len()
                    )),
                ));
            }
            rows.push(row);
        }
        let end = self
            .expect(&TokenKind::RBrace, "'}'")
            .map_err(table_syntax)?
            .span;
        Ok(TableLit {
            headers,
            rows,
            span: start.join(end),
        })
    }

    pub(crate) fn parse_param(&mut self) -> Result<ParamDecl, Diagnostic> {
        let start = self.advance().span;
        let tok = self.cur().clone();
        if !tok.kind.is_var_name() {
            return Err(self.err("expected parameter name"));
        }
        self.advance();
        let name = Ident {
            name: tok.lexeme,
            span: tok.span,
        };
        self.expect(&TokenKind::Colon, "':'")?;
        let (ty, mut end) = self.parse_type_spanned()?;
        let default = if self.eat(&TokenKind::Assign) {
            let lit = self.parse_param_lit()?;
            end = lit.span;
            Some(lit)
        } else {
            None
        };
        Ok(ParamDecl {
            name,
            ty,
            default,
            span: start.join(end),
        })
    }

    fn parse_param_lit(&mut self) -> Result<ParamLit, Diagnostic> {
        if self.at(&TokenKind::Minus) {
            let minus_span = self.advance().span;
            let tok = self.cur().clone();
            let lit = match tok.kind {
                TokenKind::Zero => {
                    self.advance();
                    Lit::Int("0".into())
                }
                TokenKind::Pos(raw) => {
                    self.advance();
                    Lit::Int(raw)
                }
                TokenKind::Dec(raw) => {
                    self.advance();
                    Lit::Decimal(raw)
                }
                TokenKind::Real(raw) => {
                    self.advance();
                    Lit::Float(raw)
                }
                _ => return Err(self.err("expected numeric literal after '-'")),
            };
            return Ok(ParamLit {
                neg: true,
                lit,
                span: minus_span.join(tok.span),
            });
        }
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::Zero => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Int("0".into()),
                    span: tok.span,
                })
            }
            TokenKind::Pos(raw) => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Int(raw),
                    span: tok.span,
                })
            }
            TokenKind::Dec(raw) => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Decimal(raw),
                    span: tok.span,
                })
            }
            TokenKind::Real(raw) => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Float(raw),
                    span: tok.span,
                })
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Str(s),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Bool(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Bool(false),
                    span: tok.span,
                })
            }
            TokenKind::NoneKw => {
                self.advance();
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::None,
                    span: tok.span,
                })
            }
            TokenKind::TyDate
            | TokenKind::TyTimestamp
            | TokenKind::TyDuration
            | TokenKind::TyBytes => {
                let base = match tok.kind {
                    TokenKind::TyDate => Base::Date,
                    TokenKind::TyTimestamp => Base::Timestamp,
                    TokenKind::TyDuration => Base::Duration,
                    _ => Base::Bytes,
                };
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let (s, _) = self.expect_str()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(ParamLit {
                    neg: false,
                    lit: Lit::Typed(base, s),
                    span: tok.span.join(end),
                })
            }
            _ => Err(self.err("expected scalar literal for param default")),
        }
    }

    pub(crate) fn parse_import(&mut self) -> Result<ImportDecl, Diagnostic> {
        let start = self.advance().span;
        let (path, path_span) = self.expect_str()?;
        Ok(ImportDecl {
            path,
            path_span,
            span: start.join(path_span),
        })
    }
}
