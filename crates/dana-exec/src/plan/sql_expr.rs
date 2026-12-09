#![forbid(unsafe_code)]

use crate::db::{SqlDialect, SqlParam, quote_sql_ident};
use dana_core::ir::{Base, Binary, Expr, Order, Payload, ScalarTy, TableTy, Term, Unary};

pub(crate) const ORD_COL: &str = "\"__dana$ord\"";
pub(crate) const RN_COL: &str = "\"__dana$rn\"";
pub(crate) const DEDUP_ALIAS: &str = "\"__dana$dedup\"";

pub(crate) struct SqlGen {
    pub dialect: SqlDialect,
    pub params: Vec<SqlParam>,
}

impl SqlGen {
    pub fn new(dialect: SqlDialect) -> Self {
        Self {
            dialect,
            params: Vec::new(),
        }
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
        let q = quote_sql_ident(col)?;
        let qualified = match alias {
            Some(a) => format!("{a}.{q}"),
            None => q,
        };
        if base == Base::Text {
            Ok(format!("{qualified} {}", self.collate()))
        } else {
            Ok(qualified)
        }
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
            Term::Field(name) => quote_sql_ident(name),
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
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(({sa}) IS ({sb}))")),
                        SqlDialect::Postgres => Ok(format!("(({sa}) IS NOT DISTINCT FROM ({sb}))")),
                    }
                }
                Binary::Ne => {
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    match self.dialect {
                        SqlDialect::Sqlite => Ok(format!("(({sa}) IS NOT ({sb}))")),
                        SqlDialect::Postgres => Ok(format!("(({sa}) IS DISTINCT FROM ({sb}))")),
                    }
                }
                Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                    let sa = self.expr_with_collate(a)?;
                    let sb = self.expr_with_collate(b)?;
                    let sym = match op {
                        Binary::Lt => "<",
                        Binary::Le => "<=",
                        Binary::Gt => ">",
                        Binary::Ge => ">=",
                        _ => "=",
                    };
                    Ok(format!("(({sa}) {sym} ({sb}))"))
                }
                Binary::And => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    Ok(format!("(CASE WHEN ({sa}) THEN ({sb}) ELSE FALSE END)"))
                }
                Binary::Or => {
                    let sa = self.compile_expr(a)?;
                    let sb = self.compile_expr(b)?;
                    Ok(format!("(CASE WHEN ({sa}) THEN TRUE ELSE ({sb}) END)"))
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
                    Ok(format!("(({sa}) {sym} ({sb}))"))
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
