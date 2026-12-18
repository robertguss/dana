#![forbid(unsafe_code)]
use super::{MAX_PARSE_DEPTH, Parser};
use crate::frontend::{Diagnostic, ast::*, lexer::TokenKind};
use crate::ir::Base;

impl Parser {
    pub(crate) fn parse_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.charge_node()?;
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err("expression nesting exceeds maximum depth"));
        }
        self.depth += 1;
        let res = self.parse_expr_inner();
        self.depth -= 1;
        res
    }

    fn parse_expr_inner(&mut self) -> Result<Expr, Diagnostic> {
        if self.at(&TokenKind::Let) {
            return self.parse_let();
        }
        let left = self.parse_disj()?;
        if self.eat(&TokenKind::Coalesce) {
            let right = self.parse_expr()?;
            let span = left.span.join(right.span);
            Ok(Expr {
                kind: ExprKind::Bin(BinOp::Coalesce, Box::new(left), Box::new(right)),
                span,
            })
        } else {
            Ok(left)
        }
    }

    fn parse_let(&mut self) -> Result<Expr, Diagnostic> {
        let mut bindings = Vec::new();
        while self.at(&TokenKind::Let) {
            self.charge_node()?;
            let start = self.advance().span;
            let tok = self.cur().clone();
            if !tok.kind.is_var_name() {
                return Err(self.err("expected variable name after 'let'"));
            }
            self.advance();
            let name = Ident {
                name: tok.lexeme,
                span: tok.span,
            };
            self.expect(&TokenKind::Assign, "'='")?;
            let val = self.parse_expr()?;
            self.expect(&TokenKind::In, "'in'")?;
            bindings.push((start, name, val));
        }
        let mut acc = self.parse_expr()?;
        for (start, name, val) in bindings.into_iter().rev() {
            let span = start.join(acc.span);
            acc = Expr {
                kind: ExprKind::Let(name, Box::new(val), Box::new(acc)),
                span,
            };
        }
        Ok(acc)
    }

    fn parse_if(&mut self) -> Result<Expr, Diagnostic> {
        let mut branches = Vec::new();
        loop {
            let start = self.advance().span;
            let cond = self.parse_expr()?;
            self.expect(&TokenKind::LBrace, "'{'")?;
            let then_b = self.parse_expr()?;
            self.expect(&TokenKind::RBrace, "'}'")?;
            self.expect(&TokenKind::Else, "'else'")?;
            branches.push((start, cond, then_b));
            if self.at(&TokenKind::If) {
                self.charge_node()?;
                continue;
            }
            break;
        }
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut acc = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        for (start, cond, then_b) in branches.into_iter().rev() {
            let span = start.join(end);
            acc = Expr {
                kind: ExprKind::If(Box::new(cond), Box::new(then_b), Box::new(acc)),
                span,
            };
        }
        Ok(acc)
    }

    fn parse_disj(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_conj()?;
        while self.eat(&TokenKind::Or) {
            self.charge_node()?;
            let right = self.parse_conj()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Bin(BinOp::Or, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_conj(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_comparison()?;
        while self.eat(&TokenKind::And) {
            self.charge_node()?;
            let right = self.parse_comparison()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Bin(BinOp::And, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_comparison(&mut self) -> Result<Expr, Diagnostic> {
        let left = self.parse_add()?;
        let op = match self.cur().kind {
            TokenKind::Eq => BinOp::Eq,
            TokenKind::Ne => BinOp::Ne,
            TokenKind::Lt => BinOp::Lt,
            TokenKind::Gt => BinOp::Gt,
            TokenKind::Le => BinOp::Le,
            TokenKind::Ge => BinOp::Ge,
            _ => return Ok(left),
        };
        self.advance();
        self.charge_node()?;
        let right = self.parse_add()?;
        let span = left.span.join(right.span);
        Ok(Expr {
            kind: ExprKind::Bin(op, Box::new(left), Box::new(right)),
            span,
        })
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_product()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.advance();
            self.charge_node()?;
            let right = self.parse_product()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Bin(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_product(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            self.advance();
            self.charge_node()?;
            let right = self.parse_unary()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Bin(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        let start = self.cur().span;
        if self.eat(&TokenKind::Minus) {
            let operand = self.parse_postfix()?;
            let span = start.join(operand.span);
            Ok(Expr {
                kind: ExprKind::Un(UnOp::Neg, Box::new(operand)),
                span,
            })
        } else if self.eat(&TokenKind::Not) {
            if self.depth >= MAX_PARSE_DEPTH {
                return Err(self.err("expression nesting exceeds maximum depth"));
            }
            self.depth += 1;
            let operand = self.parse_unary();
            self.depth -= 1;
            let operand = operand?;
            let span = start.join(operand.span);
            Ok(Expr {
                kind: ExprKind::Un(UnOp::Not, Box::new(operand)),
                span,
            })
        } else {
            self.parse_postfix()
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_primary()?;
        while self.eat(&TokenKind::Dot) {
            self.charge_node()?;
            let (method, end) = match self.cur().kind {
                TokenKind::Trim => (MethodKind::Trim, self.advance().span),
                TokenKind::Lower => (MethodKind::Lower, self.advance().span),
                TokenKind::Upper => (MethodKind::Upper, self.advance().span),
                TokenKind::Len => (MethodKind::Len, self.advance().span),
                TokenKind::Empty => (MethodKind::Empty, self.advance().span),
                TokenKind::Year => (MethodKind::Year, self.advance().span),
                TokenKind::Month => (MethodKind::Month, self.advance().span),
                TokenKind::Day => (MethodKind::Day, self.advance().span),
                TokenKind::Hour => (MethodKind::Hour, self.advance().span),
                TokenKind::Dow => (MethodKind::Dow, self.advance().span),
                TokenKind::DatePart => (MethodKind::DatePart, self.advance().span),
                TokenKind::Abs => (MethodKind::Abs, self.advance().span),
                TokenKind::Floor => (MethodKind::Floor, self.advance().span),
                TokenKind::Ceil => (MethodKind::Ceil, self.advance().span),
                TokenKind::Contains | TokenKind::StartsWith | TokenKind::EndsWith => {
                    let kind = self.advance().kind;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let arg = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "')'")?.span;
                    let m = match kind {
                        TokenKind::Contains => MethodKind::Contains(Box::new(arg)),
                        TokenKind::StartsWith => MethodKind::StartsWith(Box::new(arg)),
                        _ => MethodKind::EndsWith(Box::new(arg)),
                    };
                    (m, end)
                }
                TokenKind::Replace | TokenKind::Slice | TokenKind::Split => {
                    let kind = self.advance().kind;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let a = self.parse_expr()?;
                    self.expect(&TokenKind::Comma, "','")?;
                    let b = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "')'")?.span;
                    let m = match kind {
                        TokenKind::Replace => MethodKind::Replace(Box::new(a), Box::new(b)),
                        TokenKind::Slice => MethodKind::Slice(Box::new(a), Box::new(b)),
                        _ => MethodKind::Split(Box::new(a), Box::new(b)),
                    };
                    (m, end)
                }
                TokenKind::RoundTo => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    let scale = self.expect_natural()?;
                    let end = self.expect(&TokenKind::RParen, "')'")?.span;
                    (MethodKind::RoundTo(scale), end)
                }
                _ => return Err(self.err("expected method name")),
            };
            let span = expr.span.join(end);
            expr = Expr {
                kind: ExprKind::Method(Box::new(expr), method),
                span,
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, Diagnostic> {
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::Zero => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Int("0".into())),
                    span: tok.span,
                })
            }
            TokenKind::Pos(raw) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Int(raw)),
                    span: tok.span,
                })
            }
            TokenKind::Dec(raw) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Decimal(raw)),
                    span: tok.span,
                })
            }
            TokenKind::Real(raw) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Float(raw)),
                    span: tok.span,
                })
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Str(s)),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Bool(true)),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Bool(false)),
                    span: tok.span,
                })
            }
            TokenKind::NoneKw => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::None),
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
                Ok(Expr {
                    kind: ExprKind::Lit(Lit::Typed(base, s)),
                    span: tok.span.join(end),
                })
            }
            TokenKind::Dot => {
                let col = self.parse_col()?;
                Ok(Expr {
                    kind: ExprKind::Field(col.name),
                    span: col.span,
                })
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(Expr {
                    kind: ExprKind::Paren(Box::new(inner)),
                    span: tok.span.join(end),
                })
            }
            TokenKind::If => self.parse_if(),
            TokenKind::Start(prefix) => {
                self.advance();
                let mut parts = Vec::new();
                let mut e = self.parse_expr()?;
                loop {
                    match self.cur().kind.clone() {
                        TokenKind::Middle(seg) => {
                            self.advance();
                            parts.push((e, seg));
                            e = self.parse_expr()?;
                        }
                        TokenKind::Finish(tail) => {
                            let end = self.advance().span;
                            parts.push((e, tail));
                            return Ok(Expr {
                                kind: ExprKind::Interpolate(prefix, parts),
                                span: tok.span.join(end),
                            });
                        }
                        _ => return Err(self.err("expected string interpolation continuation")),
                    }
                }
            }
            TokenKind::Bucket => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let e = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let width = self.expect_pos()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(Expr {
                    kind: ExprKind::Bucket(Box::new(e), width),
                    span: tok.span.join(end),
                })
            }
            TokenKind::ValidatePattern => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let e = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let (pat, _) = self.expect_str()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Ok(Expr {
                    kind: ExprKind::ValidatePattern(Box::new(e), pat),
                    span: tok.span.join(end),
                })
            }
            TokenKind::Coarsen
            | TokenKind::ValidateToken
            | TokenKind::ToDecimal
            | TokenKind::ToInt
            | TokenKind::ToFloat
            | TokenKind::TryParseInt
            | TokenKind::TryParseDecimal
            | TokenKind::TryParseFloat
            | TokenKind::TryParseBool
            | TokenKind::TryParseDate
            | TokenKind::TryParseTimestamp => {
                let kind = self.advance().kind;
                self.expect(&TokenKind::LParen, "'('")?;
                let e = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                let expr_kind = match kind {
                    TokenKind::Coarsen => ExprKind::Coarsen(Box::new(e)),
                    TokenKind::ValidateToken => ExprKind::ValidateToken(Box::new(e)),
                    TokenKind::ToDecimal => ExprKind::ToDecimal(Box::new(e)),
                    TokenKind::ToInt => ExprKind::ToInt(Box::new(e)),
                    TokenKind::ToFloat => ExprKind::ToFloat(Box::new(e)),
                    TokenKind::TryParseInt => ExprKind::TryParse(Base::Int, Box::new(e)),
                    TokenKind::TryParseDecimal => ExprKind::TryParse(Base::Decimal, Box::new(e)),
                    TokenKind::TryParseFloat => ExprKind::TryParse(Base::Float, Box::new(e)),
                    TokenKind::TryParseBool => ExprKind::TryParse(Base::Bool, Box::new(e)),
                    TokenKind::TryParseDate => ExprKind::TryParse(Base::Date, Box::new(e)),
                    _ => ExprKind::TryParse(Base::Timestamp, Box::new(e)),
                };
                Ok(Expr {
                    kind: expr_kind,
                    span: tok.span.join(end),
                })
            }
            _ if tok.kind.is_var_name() => {
                self.advance();
                if self.eat(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    if !self.eat(&TokenKind::RParen) {
                        args.push(self.parse_expr()?);
                        while self.eat(&TokenKind::Comma) {
                            args.push(self.parse_expr()?);
                        }
                        self.expect(&TokenKind::RParen, "')'")?;
                    }
                    let end = self.tokens[self.pos - 1].span;
                    Ok(Expr {
                        kind: ExprKind::Call(tok.lexeme, args),
                        span: tok.span.join(end),
                    })
                } else {
                    Ok(Expr {
                        kind: ExprKind::Var(tok.lexeme),
                        span: tok.span,
                    })
                }
            }
            _ => Err(self.err("expected expression")),
        }
    }
}
