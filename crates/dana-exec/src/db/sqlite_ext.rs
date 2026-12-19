#![forbid(unsafe_code)]

use crate::db::quote_sql_ident;
use crate::db::sqlite::{SqliteConn, SqliteOpenMode, SqliteValueType, map_sqlite_err};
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

fn list_sqlite_non_virtual_tables(conn: &SqliteConn) -> Result<Vec<String>, String> {
    let mut table_names = Vec::new();
    let mut stmt = conn
        .prepare(
            "SELECT name, sql FROM main.sqlite_master \
             WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_%' \
             ORDER BY name",
        )
        .map_err(map_sqlite_err)?;
    let mut rows = stmt.query();
    while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
        let name = row.column_text(0).map_err(map_sqlite_err)?;
        let is_virtual = if row.column_type(1) != SqliteValueType::Null {
            let ddl = row.column_text(1).map_err(map_sqlite_err)?;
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
    Ok(table_names)
}

fn load_sqlite_table_columns(
    conn: &SqliteConn,
    quoted_table: &str,
) -> Result<Vec<SqliteIntrospectedColumn>, String> {
    let mut columns = Vec::new();
    let pragma = format!("PRAGMA main.table_xinfo({quoted_table})");
    let mut stmt = conn.prepare(&pragma).map_err(map_sqlite_err)?;
    let mut rows = stmt.query();
    while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
        let name = row.column_text(1).map_err(map_sqlite_err)?;
        let declared_type = row.column_text(2).map_err(map_sqlite_err)?;
        let notnull = row.column_int64(3) != 0;
        let pk = row.column_int64(5);
        let hidden = row.column_int64(6);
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
    Ok(columns)
}

fn load_sqlite_unique_keys(
    conn: &SqliteConn,
    quoted_table: &str,
    columns: &[SqliteIntrospectedColumn],
) -> Result<Vec<Vec<String>>, String> {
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
        let mut rows = stmt.query();
        while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
            let idx_name = row.column_text(1).map_err(map_sqlite_err)?;
            let unique = row.column_int64(2) != 0;
            let partial = row.column_int64(4) != 0;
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
        let mut rows = stmt.query();
        while let Some(row) = rows.next_row().map_err(map_sqlite_err)? {
            if row.column_int64(1) < 0 {
                valid = false;
                break;
            }
            let cname = row.column_text(2).map_err(map_sqlite_err)?;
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
    Ok(unique_keys)
}

fn introspect_sqlite_in_tx(conn: &SqliteConn) -> Result<Vec<SqliteIntrospectedTable>, String> {
    let table_names = list_sqlite_non_virtual_tables(conn)?;
    let mut tables = Vec::with_capacity(table_names.len());
    for tname in table_names {
        let quoted_table = quote_sql_ident(&tname)?;
        let columns = load_sqlite_table_columns(conn, &quoted_table)?;
        let unique_keys = load_sqlite_unique_keys(conn, &quoted_table, &columns)?;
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
