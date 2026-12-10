#![forbid(unsafe_code)]

use crate::db::postgres::codec::is_canonical_lowercase_uuid;
use crate::db::{SqlDialect, SqlParam, quote_sql_ident};
use crate::plan::pushdown::expr_can_fail;
use dana_core::ir::{Base, Binary, Expr, Order, Payload, ScalarTy, TableTy, Term, Unary};
use std::collections::BTreeMap;

pub(crate) const ORD_COL: &str = "\"__dana$ord\"";
pub(crate) const RN_COL: &str = "\"__dana$rn\"";
pub(crate) const DEDUP_ALIAS: &str = "\"__dana$dedup\"";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PgColKind {
    Uuid,
    NaiveTimestamp,
}

pub(crate) struct SqlGen {
    pub dialect: SqlDialect,
    pub params: Vec<SqlParam>,
    pg_col_kinds: BTreeMap<String, PgColKind>,
}

impl SqlGen {
    pub fn new(dialect: SqlDialect) -> Self {
        Self {
            dialect,
            params: Vec::new(),
            pg_col_kinds: BTreeMap::new(),
        }
    }

    pub fn set_pg_col_kinds(&mut self, kinds: BTreeMap<String, PgColKind>) {
        self.pg_col_kinds = kinds;
    }

    #[must_use]
    pub fn col_kind(&self, col: &str) -> Option<PgColKind> {
        self.pg_col_kinds.get(col).copied()
    }

    pub fn collate(&self) -> &'static str {
        match self.dialect {
            SqlDialect::Sqlite => "COLLATE BINARY",
            SqlDialect::Postgres => "COLLATE \"C\"",
        }
    }

    pub fn bind(&mut self, param: SqlParam, ty: ScalarTy, cast_pg: bool) -> String {
        self.params.push(param);
        let idx = self.params.len();
        match self.dialect {
            SqlDialect::Sqlite => format!("?{idx}"),
            SqlDialect::Postgres => {
                if !cast_pg {
                    return format!("${idx}");
                }
                let pg_ty = match ty.base {
                    Base::Int => "bigint",
                    Base::Decimal => "numeric",
                    Base::Float => "double precision",
                    Base::Bool => "boolean",
                    Base::Text => "text",
                    Base::Bytes => "bytea",
                    Base::Date => "date",
                    Base::Timestamp => "timestamptz",
                    Base::Duration => return format!("${idx}"),
                };
                format!("${idx}::{pg_ty}")
            }
        }
    }

    pub fn bind_pg_typed(&mut self, param: SqlParam, pg_ty: &'static str) -> String {
        self.params.push(param);
        let idx = self.params.len();
        format!("${idx}::{pg_ty}")
    }

    pub fn cte_name(step: usize) -> String {
        format!("\"__dana$s{step}\"")
    }

    pub fn expr_with_collate(&mut self, expr: &Expr) -> Result<String, String> {
        let s = self.compile_expr(expr)?;
        if expr.ty.base == Base::Text {
            Ok(format!("({s}) {}", self.collate()))
        } else {
            Ok(s)
        }
    }

    pub fn col_with_collate(
        &self,
        col: &str,
        base: Base,
        alias: Option<&str>,
    ) -> Result<String, String> {
        self.col_with_collate_kind(col, base, alias, self.col_kind(col))
    }

    pub fn col_with_collate_kind(
        &self,
        col: &str,
        base: Base,
        alias: Option<&str>,
        kind: Option<PgColKind>,
    ) -> Result<String, String> {
        let q = quote_sql_ident(col)?;
        let qualified = match alias {
            Some(a) => format!("{a}.{q}"),
            None => q,
        };
        if base == Base::Text
            && !(self.dialect == SqlDialect::Postgres && kind == Some(PgColKind::Uuid))
        {
            Ok(format!("{qualified} {}", self.collate()))
        } else {
            Ok(qualified)
        }
    }

    fn field_pg_kind<'a>(&self, expr: &'a Expr) -> Option<(&'a str, PgColKind)> {
        if self.dialect != SqlDialect::Postgres {
            return None;
        }
        if let Term::Field(name) = &expr.term {
            return self.col_kind(name).map(|k| (name.as_str(), k));
        }
        None
    }

    fn try_compile_pg_native_cmp(
        &mut self,
        op: Binary,
        a: &Expr,
        b: &Expr,
    ) -> Result<Option<String>, String> {
        if self.dialect != SqlDialect::Postgres {
            return Ok(None);
        }
        let ka = self.field_pg_kind(a);
        let kb = self.field_pg_kind(b);
        if let (Some((na, kind_a)), Some((nb, kind_b))) = (ka, kb)
            && kind_a == kind_b
        {
            let qa = quote_sql_ident(na)?;
            let qb = quote_sql_ident(nb)?;
            let sql = match op {
                Binary::Eq if !a.ty.nullable && !b.ty.nullable => format!("(({qa}) = ({qb}))"),
                Binary::Eq => format!("(({qa}) IS NOT DISTINCT FROM ({qb}))"),
                Binary::Ne if !a.ty.nullable && !b.ty.nullable => format!("(({qa}) <> ({qb}))"),
                Binary::Ne => format!("(({qa}) IS DISTINCT FROM ({qb}))"),
                Binary::Lt => format!("(({qa}) < ({qb}))"),
                Binary::Le => format!("(({qa}) <= ({qb}))"),
                Binary::Gt => format!("(({qa}) > ({qb}))"),
                Binary::Ge => format!("(({qa}) >= ({qb}))"),
                _ => return Ok(None),
            };
            return Ok(Some(sql));
        }

        let (field_on_left, field_name, kind, field_nullable, lit_val) = match (ka, &b.term) {
            (Some((name, kind)), Term::Lit(v)) => (true, name, kind, a.ty.nullable, v),
            _ => match (&a.term, kb) {
                (Term::Lit(v), Some((name, kind))) => (false, name, kind, b.ty.nullable, v),
                _ => return Ok(None),
            },
        };

        let q = quote_sql_ident(field_name)?;
        if lit_val.1 == Payload::None {
            let null_ty = match kind {
                PgColKind::Uuid => "uuid",
                PgColKind::NaiveTimestamp => "timestamp",
            };
            let null_expr = format!("CAST(NULL AS {null_ty})");
            let sql = match op {
                Binary::Eq => format!("(({q}) IS NULL)"),
                Binary::Ne => format!("(({q}) IS NOT NULL)"),
                Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                    let sym = cmp_sym(op);
                    if field_on_left {
                        format!("(({q}) {sym} ({null_expr}))")
                    } else {
                        format!("(({null_expr}) {sym} ({q}))")
                    }
                }
                _ => return Ok(None),
            };
            return Ok(Some(sql));
        }

        let lit_sql = match (kind, &lit_val.1) {
            (PgColKind::Uuid, Payload::Text(txt)) if is_canonical_lowercase_uuid(txt) => {
                self.bind_pg_typed(SqlParam::Text(txt.clone()), "uuid")
            }
            (PgColKind::NaiveTimestamp, Payload::Timestamp(us)) => {
                self.bind_pg_typed(SqlParam::Timestamp(*us), "timestamp")
            }
            _ => return Ok(None),
        };

        let sql = match op {
            Binary::Eq => {
                if field_nullable {
                    format!("(({q}) IS NOT NULL AND ({q}) = ({lit_sql}))")
                } else {
                    format!("(({q}) = ({lit_sql}))")
                }
            }
            Binary::Ne => {
                if field_nullable {
                    format!("(({q}) IS NULL OR ({q}) <> ({lit_sql}))")
                } else {
                    format!("(({q}) <> ({lit_sql}))")
                }
            }
            Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                let sym = cmp_sym(op);
                if field_on_left {
                    format!("(({q}) {sym} ({lit_sql}))")
                } else {
                    format!("(({lit_sql}) {sym} ({q}))")
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(sql))
    }

    pub fn compile_expr(&mut self, expr: &Expr) -> Result<String, String> {
        match &expr.term {
            Term::Lit(v) => {
                if self.dialect == SqlDialect::Postgres && v.0.base == Base::Duration {
                    return Err("Duration literal stays in VM on PostgreSQL".to_owned());
                }
                if v.1 == Payload::None {
                    return match self.dialect {
                        SqlDialect::Sqlite => Ok("NULL".to_owned()),
                        SqlDialect::Postgres => {
                            let pg_ty = match v.0.base {
                                Base::Int => "bigint",
                                Base::Decimal => "numeric",
                                Base::Float => "double precision",
                                Base::Bool => "boolean",
                                Base::Text => "text",
                                Base::Bytes => "bytea",
                                Base::Date => "date",
                                Base::Timestamp => "timestamptz",
                                Base::Duration => {
                                    return Err(
                                        "Duration literal stays in VM on PostgreSQL".to_owned()
                                    );
                                }
                            };
                            Ok(format!("CAST(NULL AS {pg_ty})"))
                        }
                    };
                }
                Ok(self.bind(SqlParam::from_payload(&v.1), v.0, true))
            }
            Term::Field(name) => {
                let q = quote_sql_ident(name)?;
                if self.dialect == SqlDialect::Postgres {
                    match self.col_kind(name) {
                        Some(PgColKind::Uuid) => return Ok(format!("CAST({q} AS TEXT)")),
                        Some(PgColKind::NaiveTimestamp) => {
                            return Ok(format!("({q} AT TIME ZONE 'UTC')"));
                        }
                        None => {}
                    }
                }
                Ok(q)
            }
            Term::If(c, a, b) => {
                let sc = self.compile_expr(c)?;
                let sa = self.compile_expr(a)?;
                let sb = self.compile_expr(b)?;
                Ok(format!("(CASE WHEN ({sc}) THEN ({sa}) ELSE ({sb}) END)"))
            }
            Term::Un(op, a) => {
                let sa = self.compile_expr(a)?;
                match op {
                    Unary::Not => Ok(format!("(NOT ({sa}))")),
                    Unary::Neg
                        if a.ty.base == Base::Int && self.dialect == SqlDialect::Postgres =>
                    {
                        Ok(format!("(-(CAST(({sa}) AS BIGINT)))"))
                    }
                    Unary::Neg if a.ty.base != Base::Duration => Ok(format!("(-({sa}))")),
                    Unary::Neg => Err("Duration negation not pushable".to_owned()),
                    Unary::Trim => match self.dialect {
                        SqlDialect::Sqlite => Ok(format!(
                            "TRIM(({sa}), ' ' || char(9) || char(10) || char(13))"
                        )),
                        SqlDialect::Postgres => Ok(format!("BTRIM(({sa}), E' \\t\\r\\n')")),
                    },
                    Unary::Lower => match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("LOWER({sa})")),
                        SqlDialect::Postgres => Ok(format!(
                            "TRANSLATE(({sa}), 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'abcdefghijklmnopqrstuvwxyz')"
                        )),
                    },
                    Unary::Empty => Ok(format!("(({sa}) = '')")),
                    Unary::Coarsen => match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(substr(({sa}), 1, 8) || '01')")),
                        SqlDialect::Postgres => {
                            Ok(format!("(date_trunc('month', ({sa})::timestamp)::date)"))
                        }
                    },
                    Unary::ToDecimal => Ok(format!("(({sa})::numeric)")),
                    Unary::ValidateToken
                    | Unary::Upper
                    | Unary::Len
                    | Unary::Year
                    | Unary::Month
                    | Unary::Day
                    | Unary::Hour
                    | Unary::Dow
                    | Unary::ToDate
                    | Unary::Abs
                    | Unary::Floor
                    | Unary::Ceil
                    | Unary::TryParseInt
                    | Unary::TryParseDecimal
                    | Unary::TryParseFloat
                    | Unary::TryParseBool
                    | Unary::TryParseDate
                    | Unary::TryParseTimestamp => Err("unary operator not pushable".to_owned()),
                }
            }
            Term::Bin(op, a, b) => match op {
                Binary::Eq => {
                    if let Some(native) = self.try_compile_pg_native_cmp(*op, a, b)? {
                        return Ok(native);
                    }
                    if let Term::Lit(v) = &b.term
                        && v.1 == Payload::None
                    {
                        let sa = self.compile_expr(a)?;
                        return Ok(format!("(({sa}) IS NULL)"));
                    }
                    if let Term::Lit(v) = &a.term
                        && v.1 == Payload::None
                    {
                        let sb = self.compile_expr(b)?;
                        return Ok(format!("(({sb}) IS NULL)"));
                    }
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    if !a.ty.nullable && !b.ty.nullable {
                        return Ok(format!("(({sa}) = ({sb}))"));
                    }
                    if self.dialect == SqlDialect::Postgres {
                        if matches!(a.term, Term::Field(_))
                            && matches!(&b.term, Term::Lit(v) if v.1 != Payload::None)
                        {
                            return Ok(format!("(({sa}) IS NOT NULL AND ({sa}) = ({sb}))"));
                        }
                        if matches!(b.term, Term::Field(_))
                            && matches!(&a.term, Term::Lit(v) if v.1 != Payload::None)
                        {
                            return Ok(format!("(({sb}) IS NOT NULL AND ({sa}) = ({sb}))"));
                        }
                    }
                    match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(({sa}) IS ({sb}))")),
                        SqlDialect::Postgres => Ok(format!("(({sa}) IS NOT DISTINCT FROM ({sb}))")),
                    }
                }
                Binary::Ne => {
                    if let Some(native) = self.try_compile_pg_native_cmp(*op, a, b)? {
                        return Ok(native);
                    }
                    if let Term::Lit(v) = &b.term
                        && v.1 == Payload::None
                    {
                        let sa = self.compile_expr(a)?;
                        return Ok(format!("(({sa}) IS NOT NULL)"));
                    }
                    if let Term::Lit(v) = &a.term
                        && v.1 == Payload::None
                    {
                        let sb = self.compile_expr(b)?;
                        return Ok(format!("(({sb}) IS NOT NULL)"));
                    }
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    if !a.ty.nullable && !b.ty.nullable {
                        return Ok(format!("(({sa}) <> ({sb}))"));
                    }
                    if self.dialect == SqlDialect::Postgres {
                        if matches!(a.term, Term::Field(_))
                            && matches!(&b.term, Term::Lit(v) if v.1 != Payload::None)
                        {
                            return Ok(format!("(({sa}) IS NULL OR ({sa}) <> ({sb}))"));
                        }
                        if matches!(b.term, Term::Field(_))
                            && matches!(&a.term, Term::Lit(v) if v.1 != Payload::None)
                        {
                            return Ok(format!("(({sb}) IS NULL OR ({sa}) <> ({sb}))"));
                        }
                    }
                    match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(({sa}) IS NOT ({sb}))")),
                        SqlDialect::Postgres => Ok(format!("(({sa}) IS DISTINCT FROM ({sb}))")),
                    }
                }
                Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                    if let Some(native) = self.try_compile_pg_native_cmp(*op, a, b)? {
                        return Ok(native);
                    }
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    let sym = cmp_sym(*op);
                    Ok(format!("(({sa}) {sym} ({sb}))"))
                }
                Binary::And => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    if !a.ty.nullable && !b.ty.nullable && !expr_can_fail(b, self.dialect) {
                        Ok(format!("(({sa}) AND ({sb}))"))
                    } else {
                        Ok(format!("(CASE WHEN ({sa}) THEN ({sb}) ELSE FALSE END)"))
                    }
                }
                Binary::Or => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    if !a.ty.nullable && !b.ty.nullable && !expr_can_fail(b, self.dialect) {
                        Ok(format!("(({sa}) OR ({sb}))"))
                    } else {
                        Ok(format!("(CASE WHEN ({sa}) THEN TRUE ELSE ({sb}) END)"))
                    }
                }
                Binary::Default => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    Ok(format!("COALESCE(({sa}), ({sb}))"))
                }
                Binary::Contains => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(instr(({sa}), ({sb})) > 0)")),
                        SqlDialect::Postgres => Ok(format!("(strpos(({sa}), ({sb})) > 0)")),
                    }
                }
                Binary::Add | Binary::Sub | Binary::Mul | Binary::Div => {
                    if !matches!(a.ty.base, Base::Int | Base::Decimal | Base::Float)
                        || a.ty.base != b.ty.base
                    {
                        return Err("temporal arithmetic not pushable".to_owned());
                    }
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    let sym = match op {
                        Binary::Add => "+",
                        Binary::Sub => "-",
                        Binary::Mul => "*",
                        Binary::Div => "/",
                        _ => "+",
                    };
                    if self.dialect == SqlDialect::Postgres && a.ty.base == Base::Int {
                        Ok(format!(
                            "(CAST(({sa}) AS BIGINT) {sym} CAST(({sb}) AS BIGINT))"
                        ))
                    } else {
                        Ok(format!("(({sa}) {sym} ({sb}))"))
                    }
                }
                Binary::Mod | Binary::StartsWith | Binary::EndsWith => {
                    Err("binary operator not pushable".to_owned())
                }
            },
            Term::Ter(..) | Term::Interpolate(..) | Term::Bucket(..) | Term::Round(..) => {
                Err("expression not pushable to SQL".to_owned())
            }
        }
    }

    pub fn format_orders(&self, ty: &TableTy, orders: &[Order]) -> Result<Vec<String>, String> {
        let mut parts = Vec::with_capacity(orders.len());
        for ord in orders {
            let (name, dir) = match ord {
                Order::Asc(n) => (n.as_str(), "ASC"),
                Order::Desc(n) => (n.as_str(), "DESC"),
            };
            let base = ty
                .fields
                .iter()
                .find(|f| f.name == name)
                .map(|f| f.ty.base)
                .ok_or_else(|| format!("order column '{name}' missing"))?;
            let expr = self.col_with_collate(name, base, None)?;
            parts.push(format!("{expr} {dir} NULLS LAST"));
        }
        Ok(parts)
    }
}

fn cmp_sym(op: Binary) -> &'static str {
    match op {
        Binary::Lt => "<",
        Binary::Le => "<=",
        Binary::Gt => ">",
        Binary::Ge => ">=",
        _ => "=",
    }
}
