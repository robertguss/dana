#![forbid(unsafe_code)]
use super::Parser;
use crate::frontend::{Diagnostic, ast::*, lexer::TokenKind};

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
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(InputSpec::File {
                    path,
                    span: start.join(end),
                })
            }
            TokenKind::Https => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::Host, "'host'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (host, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::Path, "'path'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (path, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                let auth_secret = if self.eat(&TokenKind::Auth) {
                    self.expect(&TokenKind::Colon, "':'")?;
                    self.expect(&TokenKind::Bearer, "'bearer'")?;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let sec = self.parse_secret()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    self.expect(&TokenKind::Comma, "','")?;
                    Some(sec)
                } else {
                    None
                };
                self.expect(&TokenKind::Paginate, "'paginate'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let paginate = self.parse_pages()?;
                let allows = self.parse_opt_allows()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(InputSpec::Https {
                    host,
                    path,
                    auth_secret,
                    paginate,
                    allows,
                    span: start.join(end),
                })
            }
            _ => Err(self.err("expected db, file, or https source input")),
        }
    }

    pub(crate) fn parse_secret(&mut self) -> Result<String, Diagnostic> {
        self.expect(&TokenKind::Secret, "'secret'")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let (name, _) = self.expect_str()?;
        self.expect(&TokenKind::RParen, "')'")?;
        Ok(name)
    }

    fn parse_pages(&mut self) -> Result<PagesSpec, Diagnostic> {
        let start = self.cur().span;
        match self.cur().kind {
            TokenKind::Single => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::Items, "'items'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (items, _) = self.expect_str()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(PagesSpec::Single {
                    items,
                    span: start.join(end),
                })
            }
            TokenKind::PageNumber => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::Param, "'param'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (param, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::PerPage, "'per_page'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let per_page = self.expect_pos()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::Items, "'items'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (items, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::HasMore, "'has_more'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (has_more, _) = self.expect_str()?;
                let max_pages = self.parse_cap()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(PagesSpec::PageNumber {
                    param,
                    per_page,
                    items,
                    has_more,
                    max_pages,
                    span: start.join(end),
                })
            }
            TokenKind::Cursor => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::Param, "'param'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (param, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::Items, "'items'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (items, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::Next, "'next'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (next, _) = self.expect_str()?;
                let max_pages = self.parse_cap()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(PagesSpec::Cursor {
                    param,
                    items,
                    next,
                    max_pages,
                    span: start.join(end),
                })
            }
            TokenKind::LinkHeader => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::Items, "'items'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let (items, _) = self.expect_str()?;
                let max_pages = self.parse_cap()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(PagesSpec::LinkHeader {
                    items,
                    max_pages,
                    span: start.join(end),
                })
            }
            _ => Err(self.err("expected pagination mode")),
        }
    }

    fn parse_cap(&mut self) -> Result<RawNum, Diagnostic> {
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::MaxPages, "'max_pages'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect_pos()
    }

    pub(crate) fn parse_test(&mut self) -> Result<TestDecl, Diagnostic> {
        let start = self.advance().span;
        let (title, _) = self.expect_str()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fakes = Vec::new();
        while matches!(
            self.cur().kind,
            TokenKind::FakeDb | TokenKind::FakeFile | TokenKind::FakeHttps | TokenKind::FakeSecret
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
            TokenKind::FakeHttps => {
                self.expect(&TokenKind::LParen, "'('")?;
                let src = self.expect_name()?;
                self.expect(&TokenKind::Comma, "','")?;
                let mut pages = vec![self.expect_str()?.0];
                while self.eat(&TokenKind::Comma) {
                    pages.push(self.expect_str()?.0);
                }
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(FakeSpec::Https(src, pages, start.join(end)))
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

    fn parse_table_lit(&mut self) -> Result<TableLit, Diagnostic> {
        let start = self.expect(&TokenKind::Table, "'table'")?.span;
        self.expect(&TokenKind::LBrace, "'{'")?;
        self.expect(&TokenKind::Bar, "'|'")?;
        let mut headers = vec![self.expect_name()?];
        self.expect(&TokenKind::Bar, "'|'")?;
        while self.cur().kind.is_name() {
            headers.push(self.expect_name()?);
            self.expect(&TokenKind::Bar, "'|'")?;
        }
        self.expect(&TokenKind::Bar, "'|'")?;
        self.expect(&TokenKind::Dash, "'---'")?;
        self.expect(&TokenKind::Bar, "'|'")?;
        let mut seps = 1usize;
        while self.at(&TokenKind::Dash) {
            self.advance();
            self.expect(&TokenKind::Bar, "'|'")?;
            seps += 1;
        }
        if seps != headers.len() {
            return Err(self.err("table separator width does not match header width"));
        }
        let mut rows = Vec::new();
        while self.eat(&TokenKind::Bar) {
            let mut row = vec![self.parse_expr()?];
            self.expect(&TokenKind::Bar, "'|'")?;
            while !self.at(&TokenKind::Bar) && !self.at(&TokenKind::RBrace) {
                row.push(self.parse_expr()?);
                self.expect(&TokenKind::Bar, "'|'")?;
            }
            if row.len() != headers.len() {
                return Err(self.err("table row width does not match header width"));
            }
            rows.push(row);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Ok(TableLit {
            headers,
            rows,
            span: start.join(end),
        })
    }
}
