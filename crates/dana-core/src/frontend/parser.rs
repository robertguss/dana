#![forbid(unsafe_code)]
use super::{
    Diagnostic, FileId, Span,
    ast::*,
    lexer::{Token, TokenKind},
};
use crate::ir::{Arm, Base, ScalarTy};

#[path = "parser_expr.rs"]
mod parser_expr;
#[path = "parser_io.rs"]
mod parser_io;
#[path = "parser_verbs.rs"]
mod parser_verbs;

pub(crate) const MAX_PARSE_DEPTH: usize = 32;
pub(crate) const MAX_AST_NODES: usize = 65_536;

pub(crate) struct Parser {
    pub(crate) tokens: Vec<Token>,
    pub(crate) pos: usize,
    pub(crate) depth: usize,
    pub(crate) nodes: usize,
}

pub fn parse(mut tokens: Vec<Token>) -> Result<Program, Diagnostic> {
    if tokens.last().is_none_or(|t| t.kind != TokenKind::Eof) {
        let (file, end) = tokens
            .last()
            .map_or((FileId(0), 0), |t| (t.span.file, t.span.end));
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::in_file(file, end, end),
            lexeme: String::new(),
        });
    }
    let mut p = Parser {
        tokens,
        pos: 0,
        depth: 0,
        nodes: 0,
    };
    p.parse_program()
}

impl Parser {
    pub(crate) fn charge_node(&mut self) -> Result<(), Diagnostic> {
        if self.nodes >= MAX_AST_NODES {
            return Err(self.err("program exceeds maximum syntax node limit"));
        }
        self.nodes += 1;
        Ok(())
    }
    pub(crate) fn cur(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or(&self.tokens[self.tokens.len() - 1])
    }

    pub(crate) fn peek(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or(&self.tokens[self.tokens.len() - 1])
    }

    pub(crate) fn at(&self, kind: &TokenKind) -> bool {
        &self.cur().kind == kind
    }

    pub(crate) fn advance(&mut self) -> Token {
        let tok = self.cur().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(crate) fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    pub(crate) fn expect(&mut self, kind: &TokenKind, expected: &str) -> Result<Token, Diagnostic> {
        if self.at(kind) {
            Ok(self.advance())
        } else {
            Err(self.err(format!("expected {expected}")))
        }
    }

    pub(crate) fn err(&self, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new("E0002", Some(self.cur().span), message)
    }

    pub(crate) fn expect_id(&mut self) -> Result<Ident, Diagnostic> {
        let tok = self.cur().clone();
        if let TokenKind::Id(name) = tok.kind {
            self.advance();
            Ok(Ident {
                name,
                span: tok.span,
            })
        } else {
            Err(self.err("expected schema/connection identifier"))
        }
    }

    pub(crate) fn expect_conf_name(&mut self) -> Result<Ident, Diagnostic> {
        let tok = self.cur().clone();
        if tok.kind.is_conf_name() {
            self.advance();
            Ok(Ident {
                name: tok.lexeme,
                span: tok.span,
            })
        } else {
            Err(self.err("expected confidentiality tag name"))
        }
    }

    pub(crate) fn expect_var_name(&mut self) -> Result<Ident, Diagnostic> {
        let tok = self.cur().clone();
        if tok.kind.is_var_name() {
            self.advance();
            Ok(Ident {
                name: tok.lexeme,
                span: tok.span,
            })
        } else {
            Err(self.err("expected identifier (cannot shadow built-in scalar function)"))
        }
    }

    pub(crate) fn parse_file_path(&mut self) -> Result<FilePathSpec, Diagnostic> {
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::Str(s) => {
                self.advance();
                Ok(FilePathSpec::literal(s, tok.span))
            }
            TokenKind::Start(prefix) => {
                self.advance();
                let mut parts = vec![PathPart::Lit(prefix)];
                let param = self.expect_var_name()?;
                parts.push(PathPart::Param(param));
                loop {
                    match self.cur().kind.clone() {
                        TokenKind::Middle(seg) => {
                            self.advance();
                            parts.push(PathPart::Lit(seg));
                            let next_param = self.expect_var_name()?;
                            parts.push(PathPart::Param(next_param));
                        }
                        TokenKind::Finish(tail) => {
                            let end = self.advance().span;
                            parts.push(PathPart::Lit(tail));
                            return Ok(FilePathSpec {
                                parts,
                                span: tok.span.join(end),
                            });
                        }
                        _ => {
                            return Err(self.err(
                                "expected file path template continuation after parameter reference",
                            ));
                        }
                    }
                }
            }
            _ => Err(self.err("expected file path string or template")),
        }
    }

    pub(crate) fn expect_name(&mut self) -> Result<Ident, Diagnostic> {
        let tok = self.cur().clone();
        if tok.kind.is_name() {
            self.advance();
            Ok(Ident {
                name: tok.lexeme,
                span: tok.span,
            })
        } else {
            Err(self.err("expected identifier"))
        }
    }

    pub(crate) fn expect_str(&mut self) -> Result<(String, Span), Diagnostic> {
        let tok = self.cur().clone();
        if let TokenKind::Str(s) = tok.kind {
            self.advance();
            Ok((s, tok.span))
        } else {
            Err(self.err("expected string literal"))
        }
    }

    pub(crate) fn expect_pos(&mut self) -> Result<RawNum, Diagnostic> {
        let tok = self.cur().clone();
        if let TokenKind::Pos(raw) = tok.kind {
            self.advance();
            Ok(RawNum {
                raw,
                span: tok.span,
            })
        } else {
            Err(self.err("expected positive integer literal"))
        }
    }

    pub(crate) fn expect_natural(&mut self) -> Result<RawNum, Diagnostic> {
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::Zero => {
                self.advance();
                Ok(RawNum {
                    raw: "0".into(),
                    span: tok.span,
                })
            }
            TokenKind::Pos(raw) => {
                self.advance();
                Ok(RawNum {
                    raw,
                    span: tok.span,
                })
            }
            _ => Err(self.err("expected non-negative integer literal")),
        }
    }

    fn expect_bool(&mut self) -> Result<bool, Diagnostic> {
        match self.cur().kind {
            TokenKind::True => {
                self.advance();
                Ok(true)
            }
            TokenKind::False => {
                self.advance();
                Ok(false)
            }
            _ => Err(self.err("expected true or false")),
        }
    }

    fn parse_program(&mut self) -> Result<Program, Diagnostic> {
        let mut decls = Vec::new();
        while !self.at(&TokenKind::Eof) {
            decls.push(self.parse_decl()?);
        }
        if decls.is_empty() {
            return Err(self.err("program cannot be empty"));
        }
        Ok(Program { decls })
    }

    fn parse_decl(&mut self) -> Result<Decl, Diagnostic> {
        self.charge_node()?;
        let start = self.cur().span;
        match self.cur().kind {
            TokenKind::Tag => {
                self.advance();
                let name = self.expect_conf_name()?;
                let span = start.join(name.span);
                Ok(Decl::Tag(name, span))
            }
            TokenKind::Schema => Ok(Decl::Schema(self.parse_schema()?)),
            TokenKind::Source => Ok(Decl::Source(self.parse_source()?)),
            TokenKind::Pipeline => Ok(Decl::Pipeline(self.parse_pipeline()?)),
            TokenKind::Fn => Ok(Decl::Fn(self.parse_fn()?)),
            TokenKind::Sink => Ok(Decl::Sink(self.parse_sink()?)),
            TokenKind::Test => Ok(Decl::Test(self.parse_test()?)),
            TokenKind::Param => Ok(Decl::Param(self.parse_param()?)),
            TokenKind::Import => Ok(Decl::Import(self.parse_import()?)),
            _ => Err(self.err("expected top-level declaration")),
        }
    }

    fn parse_schema(&mut self) -> Result<SchemaDecl, Diagnostic> {
        let start = self.advance().span;
        let name = self.expect_id()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        let mut keys = Vec::new();
        let mut in_keys = false;
        while !self.at(&TokenKind::RBrace) {
            if self.at(&TokenKind::Key) && matches!(self.peek(1).kind, TokenKind::LParen) {
                if fields.is_empty() {
                    return Err(self.err("schema must declare at least one field before keys"));
                }
                in_keys = true;
                let k_start = self.advance().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let cols = self.parse_cols()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                keys.push((cols, k_start.join(end)));
                continue;
            }
            if in_keys {
                return Err(self.err("schema fields cannot appear after key declarations"));
            }
            let f_name = if self.cur().kind.is_field_no_key_name() || self.at(&TokenKind::Key) {
                let tok = self.advance();
                Ident {
                    name: tok.lexeme,
                    span: tok.span,
                }
            } else {
                return Err(self.err("expected field name"));
            };
            self.expect(&TokenKind::Colon, "':'")?;
            let (ty, mut f_end) = self.parse_type_spanned()?;
            let alias = if self.eat(&TokenKind::From) {
                let (s, sp) = self.expect_str()?;
                f_end = sp;
                Some(s)
            } else {
                None
            };
            let labels = if self.eat(&TokenKind::LBracket) {
                let mut tags = vec![self.expect_name()?];
                while self.eat(&TokenKind::Comma) {
                    tags.push(self.expect_name()?);
                }
                f_end = self.expect(&TokenKind::RBracket, "']'")?.span;
                tags
            } else {
                Vec::new()
            };
            let constraint = if self.eat(&TokenKind::Where) {
                let e = self.parse_expr()?;
                f_end = e.span;
                Some(e)
            } else {
                None
            };
            fields.push(SchemaField {
                span: f_name.span.join(f_end),
                name: f_name,
                ty,
                alias,
                labels,
                constraint,
            });
        }
        if fields.is_empty() {
            return Err(self.err("schema must contain at least one field"));
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Ok(SchemaDecl {
            name,
            fields,
            keys,
            span: start.join(end),
        })
    }

    fn parse_type(&mut self) -> Result<ScalarTy, Diagnostic> {
        Ok(self.parse_type_spanned()?.0)
    }

    pub(crate) fn parse_type_spanned(&mut self) -> Result<(ScalarTy, Span), Diagnostic> {
        let base = match self.cur().kind {
            TokenKind::TyInt => Base::Int,
            TokenKind::TyDecimal => Base::Decimal,
            TokenKind::TyFloat => Base::Float,
            TokenKind::TyBool => Base::Bool,
            TokenKind::TyText => Base::Text,
            TokenKind::TyBytes => Base::Bytes,
            TokenKind::TyDate => Base::Date,
            TokenKind::TyTimestamp => Base::Timestamp,
            TokenKind::TyDuration => Base::Duration,
            _ => return Err(self.err("expected scalar type")),
        };
        let mut end = self.advance().span;
        let nullable = if self.at(&TokenKind::Question) {
            end = self.advance().span;
            true
        } else {
            false
        };
        Ok((ScalarTy { base, nullable }, end))
    }

    pub(crate) fn parse_opt_allows(&mut self) -> Result<Option<Vec<Ident>>, Diagnostic> {
        if !self.eat(&TokenKind::Comma) {
            return Ok(None);
        }
        Ok(Some(self.parse_allows_kv()?))
    }

    fn parse_allows_kv(&mut self) -> Result<Vec<Ident>, Diagnostic> {
        self.expect(&TokenKind::Allows, "'allows'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::LBracket, "'['")?;
        let mut perms = Vec::new();
        if !self.eat(&TokenKind::RBracket) {
            perms.push(self.expect_conf_name()?);
            while self.eat(&TokenKind::Comma) {
                perms.push(self.expect_conf_name()?);
            }
            self.expect(&TokenKind::RBracket, "']'")?;
        }
        Ok(perms)
    }

    fn parse_pipeline(&mut self) -> Result<PipelineDecl, Diagnostic> {
        let start = self.advance().span;
        let name = self.expect_name()?;
        let mut params = Vec::new();
        if self.eat(&TokenKind::LParen) {
            loop {
                let p_start = self.cur().span;
                let p_name = self.expect_name()?;
                self.expect(&TokenKind::Colon, "':'")?;
                self.expect(&TokenKind::TableType, "'Table'")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let schema = self.expect_id()?;
                let p_end = self.expect(&TokenKind::RParen, "')'")?.span;
                params.push(PipelineParam {
                    name: p_name,
                    schema,
                    span: p_start.join(p_end),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
        }
        self.expect(&TokenKind::Assign, "'='")?;
        let flow = self.parse_flow()?;
        let span = start.join(flow.span);
        Ok(PipelineDecl {
            name,
            params,
            flow,
            span,
        })
    }

    fn parse_fn(&mut self) -> Result<FnDecl, Diagnostic> {
        let start = self.advance().span;
        let name = self.expect_var_name()?;
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        if !self.eat(&TokenKind::RParen) {
            loop {
                let tok = self.cur().clone();
                if !tok.kind.is_var_name() {
                    return Err(self.err("expected parameter name"));
                }
                self.advance();
                self.expect(&TokenKind::Colon, "':'")?;
                let ty = self.parse_type()?;
                params.push(FnParam {
                    name: Ident {
                        name: tok.lexeme,
                        span: tok.span,
                    },
                    ty,
                    span: tok.span,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
        }
        self.expect(&TokenKind::Arrow, "'->'")?;
        let ret = self.parse_type()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let body = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Ok(FnDecl {
            name,
            params,
            ret,
            body,
            span: start.join(end),
        })
    }

    fn parse_sink(&mut self) -> Result<SinkDecl, Diagnostic> {
        let start = self.advance().span;
        let name = self.expect_name()?;
        self.expect(&TokenKind::Assign, "'='")?;
        let dest = self.parse_output()?;
        self.expect(&TokenKind::From, "'from'")?;
        let flow = self.parse_flow()?;
        let span = start.join(flow.span);
        Ok(SinkDecl {
            name,
            dest,
            flow,
            span,
        })
    }

    fn parse_output(&mut self) -> Result<DestSpec, Diagnostic> {
        let start = self.cur().span;
        match self.cur().kind {
            TokenKind::Stdout => {
                self.advance();
                Ok(DestSpec::Stdout { span: start })
            }
            TokenKind::FileKw => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let path = self.parse_file_path()?;
                let mut private = None;
                let mut sanitize = None;
                let mut allows = None;
                if self.eat(&TokenKind::Comma) {
                    if self.eat(&TokenKind::Private) {
                        self.expect(&TokenKind::Colon, "':'")?;
                        private = Some(self.expect_bool()?);
                        if self.eat(&TokenKind::Comma) {
                            if self.eat(&TokenKind::SanitizeFormulas) {
                                self.expect(&TokenKind::Colon, "':'")?;
                                sanitize = Some(self.expect_bool()?);
                                allows = self.parse_opt_allows()?;
                            } else {
                                allows = Some(self.parse_allows_kv()?);
                            }
                        }
                    } else if self.eat(&TokenKind::SanitizeFormulas) {
                        self.expect(&TokenKind::Colon, "':'")?;
                        sanitize = Some(self.expect_bool()?);
                        allows = self.parse_opt_allows()?;
                    } else {
                        allows = Some(self.parse_allows_kv()?);
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(DestSpec::File {
                    path,
                    private,
                    sanitize,
                    allows,
                    span: start.join(end),
                })
            }
            TokenKind::DbUpsert => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let conn = self.expect_id()?;
                self.expect(&TokenKind::Comma, "','")?;
                let (table, _) = self.expect_str()?;
                self.expect(&TokenKind::Comma, "','")?;
                self.expect(&TokenKind::Key, "'key'")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let mut keys = vec![self.parse_col()?];
                let mut allows = None;
                while self.eat(&TokenKind::Comma) {
                    if self.at(&TokenKind::Allows) {
                        allows = Some(self.parse_allows_kv()?);
                        break;
                    }
                    keys.push(self.parse_col()?);
                }
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(DestSpec::DbUpsert {
                    conn,
                    table,
                    keys,
                    allows,
                    span: start.join(end),
                })
            }
            _ => Err(self.err("expected stdout, file, or db_upsert sink destination")),
        }
    }

    fn parse_flow(&mut self) -> Result<Flow, Diagnostic> {
        let head = self.parse_ref()?;
        let start = ref_span(&head);
        let mut end = start;
        let mut verbs = Vec::new();
        while self.eat(&TokenKind::Pipe) {
            let v = self.parse_verb()?;
            end = v.span;
            verbs.push(v);
        }
        Ok(Flow {
            head,
            verbs,
            span: start.join(end),
        })
    }

    pub(crate) fn parse_ref(&mut self) -> Result<TableRef, Diagnostic> {
        self.charge_node()?;
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err("pipeline call nesting exceeds maximum depth"));
        }
        self.depth += 1;
        let res = self.parse_ref_inner();
        self.depth -= 1;
        res
    }

    fn parse_ref_inner(&mut self) -> Result<TableRef, Diagnostic> {
        let name = self.expect_name()?;
        if self.eat(&TokenKind::Dot) {
            let (arm, end) = match self.cur().kind {
                TokenKind::OkKw => (Arm::Ok, self.advance().span),
                TokenKind::Bad => (Arm::Bad, self.advance().span),
                _ => return Err(self.err("expected 'ok' or 'bad' source arm")),
            };
            let span = name.span.join(end);
            Ok(TableRef::Arm(name, arm, span))
        } else if self.eat(&TokenKind::LParen) {
            let mut args = vec![self.parse_ref()?];
            while self.eat(&TokenKind::Comma) {
                args.push(self.parse_ref()?);
            }
            let end = self.expect(&TokenKind::RParen, "')'")?.span;
            let span = name.span.join(end);
            Ok(TableRef::Call(name, args, span))
        } else {
            Ok(TableRef::Name(name))
        }
    }
}

pub(crate) fn ref_span(r: &TableRef) -> Span {
    match r {
        TableRef::Name(id) => id.span,
        TableRef::Arm(_, _, sp) | TableRef::Call(_, _, sp) => *sp,
    }
}
