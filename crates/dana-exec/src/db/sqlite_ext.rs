#![forbid(unsafe_code)]

use crate::db::quote_sql_ident;
use crate::db::sqlite::map_sqlite_err;
use crate::ffi::{SqliteConn, SqliteOpenMode, SqliteValueType, StepResult};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use dana_core::host::lock::NativeType;
use dana_core::ir::quote;
use std::path::Path;

#[derive(Clone, Debug)]
pub struct SqliteIntrospectedColumn {
    pub name: String,
    pub declared_type: String,
    pub native_type: Option<NativeType>,
    pub nullable: bool,
    pub hidden: i64,
    pub pk: i64,
}

#[derive(Clone, Debug)]
pub struct SqliteIntrospectedTable {
    pub name: String,
    pub columns: Vec<SqliteIntrospectedColumn>,
    pub unique_keys: Vec<Vec<String>>,
}

pub fn introspect_sqlite_tables(db_path: &Path) -> Result<Vec<SqliteIntrospectedTable>, String> {
    let (resolved, _) = resolve_host_sqlite_path(db_path)?;
    let conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;
    let res = introspect_sqlite_in_tx(&conn);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

fn introspect_sqlite_in_tx(conn: &SqliteConn) -> Result<Vec<SqliteIntrospectedTable>, String> {
    let mut table_names = Vec::new();
    {
        let mut stmt = conn
            .prepare(
                "SELECT name, sql FROM main.sqlite_master \
                 WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_%' \
                 ORDER BY name",
            )
            .map_err(map_sqlite_err)?;
        while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
            let name = stmt.column_text(0).map_err(map_sqlite_err)?;
            let is_virtual = if stmt.column_type(1) != SqliteValueType::Null {
                let ddl = stmt.column_text(1).map_err(map_sqlite_err)?;
                ddl.trim_start()
                    .to_ascii_uppercase()
                    .starts_with("CREATE VIRTUAL TABLE")
            } else {
                false
            };
            if !is_virtual {
                table_names.push(name);
            }
        }
    }

    let mut tables = Vec::with_capacity(table_names.len());
    for tname in table_names {
        let quoted_table = quote_sql_ident(&tname)?;
        let mut columns = Vec::new();
        {
            let pragma = format!("PRAGMA main.table_xinfo({quoted_table})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let name = stmt.column_text(1).map_err(map_sqlite_err)?;
                let declared_type = stmt.column_text(2).map_err(map_sqlite_err)?;
                let notnull = stmt.column_int64(3) != 0;
                let pk = stmt.column_int64(5);
                let hidden = stmt.column_int64(6);
                let native_type = map_sqlite_declared_type(&declared_type);
                columns.push(SqliteIntrospectedColumn {
                    name,
                    declared_type,
                    native_type,
                    nullable: !notnull,
                    hidden,
                    pk,
                });
            }
        }

        let mut unique_keys: Vec<Vec<String>> = Vec::new();
        let pk_cols: Vec<String> = columns
            .iter()
            .filter(|c| c.pk > 0)
            .map(|c| c.name.clone())
            .collect();
        if !pk_cols.is_empty()
            && pk_cols.iter().all(|cn| {
                columns
                    .iter()
                    .any(|c| c.name == *cn && !c.nullable && c.hidden == 0)
            })
        {
            let mut sorted = pk_cols;
            sorted.sort_by_key(|c| quote(c));
            sorted.dedup();
            unique_keys.push(sorted);
        }

        let mut idx_names = Vec::new();
        {
            let pragma = format!("PRAGMA main.index_list({quoted_table})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let idx_name = stmt.column_text(1).map_err(map_sqlite_err)?;
                let unique = stmt.column_int64(2) != 0;
                let partial = stmt.column_int64(4) != 0;
                if unique && !partial {
                    idx_names.push(idx_name);
                }
            }
        }
        for idx_name in idx_names {
            let quoted_idx = quote_sql_ident(&idx_name)?;
            let pragma = format!("PRAGMA main.index_info({quoted_idx})");
            let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
            let mut cols = Vec::new();
            let mut valid = true;
            while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                let cid = stmt.column_int64(1);
                if cid < 0 {
                    valid = false;
                    break;
                }
                let cname = stmt.column_text(2).map_err(map_sqlite_err)?;
                if !columns
                    .iter()
                    .any(|c| c.name == cname && !c.nullable && c.hidden == 0)
                {
                    valid = false;
                    break;
                }
                cols.push(cname);
            }
            if valid && !cols.is_empty() {
                cols.sort_by_key(|c| quote(c));
                cols.dedup();
                if !unique_keys.contains(&cols) {
                    unique_keys.push(cols);
                }
            }
        }

        tables.push(SqliteIntrospectedTable {
            name: tname,
            columns,
            unique_keys,
        });
    }
    Ok(tables)
}

#[must_use]
pub fn map_sqlite_declared_type(declared: &str) -> Option<NativeType> {
    let base = declared
        .split('(')
        .next()
        .unwrap_or(declared)
        .trim()
        .to_ascii_uppercase();
    match base.as_str() {
        "BIGINT" => Some(NativeType::Bigint),
        "INT" | "INTEGER" | "TINYINT" | "SMALLINT" | "MEDIUMINT" => Some(NativeType::Integer),
        "DURATION_US" | "DURATION" => Some(NativeType::DurationUs),
        "BOOLEAN" | "BOOL" => Some(NativeType::Boolean),
        "DOUBLE" | "DOUBLE PRECISION" => Some(NativeType::Double),
        "REAL" | "FLOAT" => Some(NativeType::Real),
        "TEXT" | "CLOB" | "VARCHAR" | "CHARACTER VARYING" | "CHAR" | "CHARACTER" => {
            Some(NativeType::Text)
        }
        "BLOB" => Some(NativeType::Blob),
        "DATE" => Some(NativeType::Date),
        "TIMESTAMPTZ" | "TIMESTAMP" | "DATETIME" => Some(NativeType::Timestamptz),
        _ => None,
    }
}
