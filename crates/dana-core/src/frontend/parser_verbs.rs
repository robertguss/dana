#![forbid(unsafe_code)]
use super::Parser;
use crate::frontend::{Diagnostic, ast::*, lexer::TokenKind};
use crate::ir::{Kind, Mode};

impl Parser {
    pub(crate) fn parse_col(&mut self) -> Result<Ident, Diagnostic> {
        let dot = self.expect(&TokenKind::Dot, "'.'")?.span;
        let name = self.expect_name()?;
        Ok(Ident {
            name: name.name,
            span: dot.join(name.span),
        })
    }

    pub(crate) fn parse_cols(&mut self) -> Result<Vec<Ident>, Diagnostic> {
        let mut cols = vec![self.parse_col()?];
        while self.eat(&TokenKind::Comma) {
            cols.push(self.parse_col()?);
        }
        Ok(cols)
    }

    fn parse_orders(&mut self) -> Result<Vec<OrderSpec>, Diagnostic> {
        let mut out = Vec::new();
        loop {
            let start = self.cur().span;
            let desc = match self.cur().kind {
                TokenKind::Asc => {
                    self.advance();
                    false
                }
                TokenKind::Desc => {
                    self.advance();
                    true
                }
                _ => return Err(self.err("expected asc or desc")),
            };
            self.expect(&TokenKind::LParen, "'('")?;
            let col = self.parse_col()?;
            let end = self.expect(&TokenKind::RParen, "')'")?.span;
            out.push(OrderSpec {
                desc,
                col,
                span: start.join(end),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(out)
    }

    fn parse_rename_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        let mut pairs = Vec::new();
        loop {
            let new = self.expect_name()?;
            self.expect(&TokenKind::Colon, "':'")?;
            let old = self.parse_col()?;
            pairs.push((new, old));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Rename(pairs), end))
    }

    fn parse_derive_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        let mut binds = Vec::new();
        loop {
            let name = self.expect_name()?;
            self.expect(&TokenKind::Colon, "':'")?;
            let e = self.parse_expr()?;
            binds.push((name, e));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Derive(binds), end))
    }

    fn parse_join_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        let kind = match self.advance().kind {
            TokenKind::JoinOne => Kind::One,
            TokenKind::JoinManyToOne => Kind::ManyToOne,
            TokenKind::JoinMany => Kind::Many,
            TokenKind::LeftJoinOne => Kind::LeftOne,
            TokenKind::LeftJoinManyToOne => Kind::LeftManyToOne,
            TokenKind::LeftJoinMany => Kind::LeftMany,
            TokenKind::SemiJoin => Kind::Semi,
            _ => Kind::Anti,
        };
        self.expect(&TokenKind::LParen, "'('")?;
        let r = self.parse_ref()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::On, "'on'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let on = self.parse_cols()?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Join(kind, r, on), end))
    }

    fn parse_window_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        let part = if self.eat(&TokenKind::PartitionBy) {
            self.expect(&TokenKind::Colon, "':'")?;
            self.expect(&TokenKind::LBracket, "'['")?;
            let cols = self.parse_cols()?;
            self.expect(&TokenKind::RBracket, "']'")?;
            self.expect(&TokenKind::Comma, "','")?;
            cols
        } else {
            Vec::new()
        };
        self.expect(&TokenKind::OrderBy, "'order_by'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::LBracket, "'['")?;
        let orders = self.parse_orders()?;
        self.expect(&TokenKind::RBracket, "']'")?;
        self.expect(&TokenKind::Comma, "','")?;
        let wins = self.parse_windows()?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Window(part, orders, wins), end))
    }

    fn parse_pivot_wider_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        self.expect(&TokenKind::Names, "'names'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let names = self.parse_col()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Values, "'values'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let values = self.parse_col()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Columns, "'columns'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::LBracket, "'['")?;
        let mut columns = vec![self.expect_name()?];
        while self.eat(&TokenKind::Comma) {
            columns.push(self.expect_name()?);
        }
        self.expect(&TokenKind::RBracket, "']'")?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((
            VerbKind::PivotWider {
                names,
                values,
                columns,
            },
            end,
        ))
    }

    fn parse_pivot_longer_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        self.expect(&TokenKind::LBracket, "'['")?;
        let cols = self.parse_cols()?;
        self.expect(&TokenKind::RBracket, "']'")?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Names, "'names'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let names = self.expect_name()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Values, "'values'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let values = self.expect_name()?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((
            VerbKind::PivotLonger {
                cols,
                names,
                values,
            },
            end,
        ))
    }

    fn parse_pseudonymize_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        let col = self.parse_col()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Key, "'key'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let key = self.parse_secret()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Version, "'version'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let version = self.expect_pos()?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Pseudonymize { col, key, version }, end))
    }

    fn parse_suppress_groups_verb(
        &mut self,
    ) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        self.expect(&TokenKind::Min, "'min'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let min = self.expect_pos()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::DistinctBy, "'distinct_by'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let distinct_by = self.parse_col()?;
        let mode = if self.eat(&TokenKind::Comma) {
            self.expect(&TokenKind::Mode, "'mode'")?;
            self.expect(&TokenKind::Colon, "':'")?;
            match self.cur().kind {
                TokenKind::Drop => {
                    self.advance();
                    Some(Mode::Drop)
                }
                TokenKind::Mask => {
                    self.advance();
                    Some(Mode::Mask)
                }
                _ => return Err(self.err("expected drop or mask mode")),
            }
        } else {
            None
        };
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((
            VerbKind::SuppressSmallGroups {
                min,
                distinct_by,
                mode,
            },
            end,
        ))
    }

    fn parse_suppress_cells_verb(
        &mut self,
    ) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        self.expect(&TokenKind::Min, "'min'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let min = self.expect_pos()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::DistinctBy, "'distinct_by'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let distinct_by = self.parse_col()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Columns, "'columns'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::LBracket, "'['")?;
        let columns = self.parse_cols()?;
        self.expect(&TokenKind::RBracket, "']'")?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((
            VerbKind::SuppressSmallCells {
                min,
                distinct_by,
                columns,
            },
            end,
        ))
    }

    fn parse_declassify_verb(&mut self) -> Result<(VerbKind, crate::frontend::Span), Diagnostic> {
        self.advance();
        self.expect(&TokenKind::LParen, "'('")?;
        let col = self.parse_col()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::Reason, "'reason'")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let (reason, _) = self.expect_str()?;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Ok((VerbKind::Declassify { col, reason }, end))
    }

    pub(crate) fn parse_verb(&mut self) -> Result<Verb, Diagnostic> {
        self.charge_node()?;
        let start = self.cur().span;
        let (kind, end) = match self.cur().kind {
            TokenKind::Where => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let e = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Where(e), end)
            }
            TokenKind::Select | TokenKind::Drop | TokenKind::DedupeBy | TokenKind::Redact => {
                let tok_kind = self.advance().kind;
                self.expect(&TokenKind::LParen, "'('")?;
                let cols = self.parse_cols()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                let verb_kind = match tok_kind {
                    TokenKind::Select => VerbKind::Select(cols),
                    TokenKind::Drop => VerbKind::Drop(cols),
                    TokenKind::DedupeBy => VerbKind::DedupeBy(cols),
                    _ => VerbKind::Redact(cols),
                };
                (verb_kind, end)
            }
            TokenKind::Rename => self.parse_rename_verb()?,
            TokenKind::Derive => self.parse_derive_verb()?,
            TokenKind::Sort => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let orders = self.parse_orders()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Sort(orders), end)
            }
            TokenKind::Limit => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let n = self.expect_natural()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Limit(n), end)
            }
            TokenKind::Distinct => {
                self.advance();
                (VerbKind::Distinct, start)
            }
            TokenKind::JoinOne
            | TokenKind::JoinManyToOne
            | TokenKind::JoinMany
            | TokenKind::LeftJoinOne
            | TokenKind::LeftJoinManyToOne
            | TokenKind::LeftJoinMany
            | TokenKind::SemiJoin
            | TokenKind::AntiJoin => self.parse_join_verb()?,
            TokenKind::Union => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let r = self.parse_ref()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Union(r), end)
            }
            TokenKind::GroupBy => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let groups = self.parse_cols()?;
                self.expect(&TokenKind::RParen, "')'")?;
                self.expect(&TokenKind::Pipe, "'|>'")?;
                self.expect(&TokenKind::Summarize, "'summarize'")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let aggs = self.parse_aggregates()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Summarize(groups, aggs), end)
            }
            TokenKind::Summarize => {
                self.advance();
                self.expect(&TokenKind::LParen, "'('")?;
                let aggs = self.parse_aggregates()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                (VerbKind::Summarize(Vec::new(), aggs), end)
            }
            TokenKind::Window => self.parse_window_verb()?,
            TokenKind::PivotWider => self.parse_pivot_wider_verb()?,
            TokenKind::PivotLonger => self.parse_pivot_longer_verb()?,
            TokenKind::Pseudonymize => self.parse_pseudonymize_verb()?,
            TokenKind::SuppressSmallGroups => self.parse_suppress_groups_verb()?,
            TokenKind::SuppressSmallCells => self.parse_suppress_cells_verb()?,
            TokenKind::Shuffle => {
                self.advance();
                (VerbKind::Shuffle, start)
            }
            TokenKind::Declassify => self.parse_declassify_verb()?,
            _ => return Err(self.err("expected pipeline verb")),
        };
        Ok(Verb {
            kind,
            span: start.join(end),
        })
    }

    fn parse_aggregates(&mut self) -> Result<Vec<(Ident, AggSpec)>, Diagnostic> {
        let mut out = Vec::new();
        loop {
            let name = self.expect_name()?;
            self.expect(&TokenKind::Colon, "':'")?;
            let agg = match self.cur().kind {
                TokenKind::Count => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    AggSpec::Count
                }
                TokenKind::Percentile => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::Comma, "','")?;
                    let dec_tok = self.cur().clone();
                    let TokenKind::Dec(raw) = dec_tok.kind else {
                        return Err(self.err("expected decimal literal for percentile"));
                    };
                    self.advance();
                    self.expect(&TokenKind::RParen, "')'")?;
                    AggSpec::Percentile(
                        e,
                        RawNum {
                            raw,
                            span: dec_tok.span,
                        },
                    )
                }
                TokenKind::CountDistinct
                | TokenKind::CountIf
                | TokenKind::Sum
                | TokenKind::Mean
                | TokenKind::Stddev
                | TokenKind::Variance
                | TokenKind::Min
                | TokenKind::Max
                | TokenKind::Median => {
                    let kind = self.advance().kind;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    match kind {
                        TokenKind::CountDistinct => AggSpec::CountDistinct(e),
                        TokenKind::CountIf => AggSpec::CountIf(e),
                        TokenKind::Sum => AggSpec::Sum(e),
                        TokenKind::Mean => AggSpec::Mean(e),
                        TokenKind::Stddev => AggSpec::Stddev(e),
                        TokenKind::Variance => AggSpec::Variance(e),
                        TokenKind::Min => AggSpec::Min(e),
                        TokenKind::Max => AggSpec::Max(e),
                        _ => AggSpec::Median(e),
                    }
                }
                _ => return Err(self.err("expected aggregate function")),
            };
            out.push((name, agg));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(out)
    }

    fn parse_windows(&mut self) -> Result<Vec<(Ident, WinSpec)>, Diagnostic> {
        let mut out = Vec::new();
        loop {
            let name = self.expect_name()?;
            self.expect(&TokenKind::Colon, "':'")?;
            let win = match self.cur().kind {
                TokenKind::RowNumber => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    WinSpec::RowNumber
                }
                TokenKind::Rank => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    WinSpec::Rank
                }
                TokenKind::Lag | TokenKind::Lead | TokenKind::RunningSum => {
                    let kind = self.advance().kind;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    match kind {
                        TokenKind::Lag => WinSpec::Lag(e),
                        TokenKind::Lead => WinSpec::Lead(e),
                        _ => WinSpec::RunningSum(e),
                    }
                }
                TokenKind::RollingMean => {
                    self.advance();
                    self.expect(&TokenKind::LParen, "'('")?;
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::Comma, "','")?;
                    let n = self.expect_pos()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    WinSpec::RollingMean(e, n)
                }
                _ => return Err(self.err("expected window function")),
            };
            out.push((name, win));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(out)
    }
}
