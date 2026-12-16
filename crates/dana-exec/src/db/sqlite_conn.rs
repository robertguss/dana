#![forbid(unsafe_code)]

use rusqlite::config::DbConfig;
use rusqlite::hooks::{AuthAction, AuthContext, Authorization};
use rusqlite::types::{Null, ValueRef};
use rusqlite::{Connection, Error as RusqliteError, OpenFlags, Row, Rows, Statement};
use std::fmt;
use std::time::Duration;

pub const SQLITE_AUTH: i32 = 23;
const DEFAULT_BUSY_TIMEOUT_MS: i32 = 5_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqliteError {
    pub code: i32,
    pub message: String,
}

impl SqliteError {
    #[must_use]
    pub fn new(code: i32, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn from_rusqlite(err: RusqliteError) -> Self {
        match err {
            RusqliteError::SqliteFailure(inner, msg) => Self {
                code: inner.extended_code.get(),
                message: msg.unwrap_or_else(|| inner.to_string()),
            },
            other => Self {
                code: -1,
                message: other.to_string(),
            },
        }
    }
}

impl fmt::Display for SqliteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sqlite error ({}): {}", self.code, self.message)
    }
}

impl std::error::Error for SqliteError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SqliteOpenMode {
    ReadOnly,
    ReadWrite,
    ReadWriteCreate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SqliteValueType {
    Integer,
    Float,
    Text,
    Blob,
    Null,
}

pub struct SqliteConn {
    conn: Connection,
}

impl fmt::Debug for SqliteConn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SqliteConn").finish_non_exhaustive()
    }
}

impl SqliteConn {
    #[must_use]
    pub fn libversion() -> String {
        rusqlite::version().to_owned()
    }

    pub fn open_nofollow(path: &str, mode: SqliteOpenMode) -> Result<Self, SqliteError> {
        if path.starts_with("file:") || path == ":memory:" {
            return Err(SqliteError::new(
                -1,
                "URI or in-memory path is not permitted for file SQLite open",
            ));
        }
        if path.as_bytes().contains(&0) {
            return Err(SqliteError::new(
                -1,
                "sqlite path contains interior NUL byte",
            ));
        }
        let flags = match mode {
            SqliteOpenMode::ReadOnly => OpenFlags::SQLITE_OPEN_READ_ONLY,
            SqliteOpenMode::ReadWrite => OpenFlags::SQLITE_OPEN_READ_WRITE,
            SqliteOpenMode::ReadWriteCreate => {
                OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE
            }
        } | OpenFlags::SQLITE_OPEN_FULL_MUTEX
            | OpenFlags::SQLITE_OPEN_NOFOLLOW;
        let conn = Connection::open_with_flags(path, flags).map_err(SqliteError::from_rusqlite)?;
        Self::configure(conn)
    }

    pub fn open_in_memory() -> Result<Self, SqliteError> {
        let flags = OpenFlags::SQLITE_OPEN_READ_WRITE
            | OpenFlags::SQLITE_OPEN_CREATE
            | OpenFlags::SQLITE_OPEN_FULL_MUTEX;
        let conn =
            Connection::open_in_memory_with_flags(flags).map_err(SqliteError::from_rusqlite)?;
        Self::configure(conn)
    }

    fn configure(conn: Connection) -> Result<Self, SqliteError> {
        for (opt, val) in [
            (DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true),
            (DbConfig::SQLITE_DBCONFIG_TRUSTED_SCHEMA, false),
            (DbConfig::SQLITE_DBCONFIG_DQS_DDL, false),
            (DbConfig::SQLITE_DBCONFIG_DQS_DML, false),
            (DbConfig::SQLITE_DBCONFIG_ENABLE_FKEY, true),
            (DbConfig::SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE, false),
            (DbConfig::SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE, false),
        ] {
            conn.set_db_config(opt, val)
                .map_err(SqliteError::from_rusqlite)?;
        }
        let wrapped = Self { conn };
        wrapped.busy_timeout(DEFAULT_BUSY_TIMEOUT_MS)?;
        Ok(wrapped)
    }

    pub fn set_read_authorizer(&mut self, enabled: bool) -> Result<(), SqliteError> {
        if enabled {
            self.conn
                .authorizer(Some(|ctx: AuthContext<'_>| match ctx.action {
                    AuthAction::Function { function_name }
                        if function_name.eq_ignore_ascii_case("load_extension") =>
                    {
                        Authorization::Deny
                    }
                    AuthAction::Read { .. }
                    | AuthAction::Select
                    | AuthAction::Function { .. }
                    | AuthAction::Recursive => Authorization::Allow,
                    _ => Authorization::Deny,
                }))
                .map_err(SqliteError::from_rusqlite)
        } else {
            self.conn
                .authorizer(None::<fn(AuthContext<'_>) -> Authorization>)
                .map_err(SqliteError::from_rusqlite)
        }
    }

    pub fn busy_timeout(&self, ms: i32) -> Result<(), SqliteError> {
        let millis = u64::try_from(ms.max(0)).unwrap_or(0);
        self.conn
            .busy_timeout(Duration::from_millis(millis))
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn execute_batch(&self, sql: &str) -> Result<(), SqliteError> {
        if sql.as_bytes().contains(&0) {
            return Err(SqliteError::new(-1, "SQL batch must not contain NUL bytes"));
        }
        self.conn
            .execute_batch(sql)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn prepare(&self, sql: &str) -> Result<SqliteStmt<'_>, SqliteError> {
        let stmt = self.conn.prepare(sql).map_err(SqliteError::from_rusqlite)?;
        Ok(SqliteStmt { stmt })
    }
}

pub struct SqliteStmt<'conn> {
    stmt: Statement<'conn>,
}

impl fmt::Debug for SqliteStmt<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SqliteStmt").finish_non_exhaustive()
    }
}

impl SqliteStmt<'_> {
    #[must_use]
    pub fn column_count(&self) -> usize {
        self.stmt.column_count()
    }

    #[must_use]
    pub fn column_name(&self, col: usize) -> Option<String> {
        self.stmt.column_name(col).ok().map(ToOwned::to_owned)
    }

    fn param_index(idx: i32) -> Result<usize, SqliteError> {
        usize::try_from(idx)
            .ok()
            .filter(|&n| n >= 1)
            .ok_or_else(|| SqliteError::new(-1, "SQLite parameter index must be >= 1"))
    }

    pub fn bind_null(&mut self, idx: i32) -> Result<(), SqliteError> {
        let i = Self::param_index(idx)?;
        self.stmt
            .raw_bind_parameter(i, Null)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn bind_int64(&mut self, idx: i32, val: i64) -> Result<(), SqliteError> {
        let i = Self::param_index(idx)?;
        self.stmt
            .raw_bind_parameter(i, val)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn bind_double(&mut self, idx: i32, val: f64) -> Result<(), SqliteError> {
        let i = Self::param_index(idx)?;
        self.stmt
            .raw_bind_parameter(i, val)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn bind_text(&mut self, idx: i32, val: &str) -> Result<(), SqliteError> {
        let i = Self::param_index(idx)?;
        self.stmt
            .raw_bind_parameter(i, val)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn bind_blob(&mut self, idx: i32, val: &[u8]) -> Result<(), SqliteError> {
        let i = Self::param_index(idx)?;
        self.stmt
            .raw_bind_parameter(i, val)
            .map_err(SqliteError::from_rusqlite)
    }

    pub fn clear_bindings(&mut self) {
        self.stmt.clear_bindings();
    }

    pub fn execute(&mut self) -> Result<usize, SqliteError> {
        self.stmt.raw_execute().map_err(SqliteError::from_rusqlite)
    }

    pub fn query(&mut self) -> SqliteRows<'_> {
        let col_count = self.stmt.column_count();
        SqliteRows {
            rows: self.stmt.raw_query(),
            col_count,
        }
    }
}

pub struct SqliteRows<'stmt> {
    rows: Rows<'stmt>,
    col_count: usize,
}

impl SqliteRows<'_> {
    pub fn next_row(&mut self) -> Result<Option<SqliteRow<'_>>, SqliteError> {
        match self.rows.next().map_err(SqliteError::from_rusqlite)? {
            Some(row) => Ok(Some(SqliteRow {
                row,
                col_count: self.col_count,
            })),
            None => Ok(None),
        }
    }
}

pub struct SqliteRow<'a> {
    row: &'a Row<'a>,
    col_count: usize,
}

impl SqliteRow<'_> {
    #[must_use]
    pub fn column_count(&self) -> usize {
        self.col_count
    }

    #[must_use]
    pub fn column_type(&self, col: usize) -> SqliteValueType {
        if col >= self.col_count {
            return SqliteValueType::Null;
        }
        match self.row.get_ref(col) {
            Ok(ValueRef::Integer(_)) => SqliteValueType::Integer,
            Ok(ValueRef::Real(_)) => SqliteValueType::Float,
            Ok(ValueRef::Text(_)) => SqliteValueType::Text,
            Ok(ValueRef::Blob(_)) => SqliteValueType::Blob,
            Ok(ValueRef::Null) | Err(_) => SqliteValueType::Null,
        }
    }

    #[must_use]
    pub fn column_int64(&self, col: usize) -> i64 {
        if col >= self.col_count {
            return 0;
        }
        match self.row.get_ref(col) {
            Ok(ValueRef::Integer(i)) => i,
            Ok(ValueRef::Real(f)) => f as i64,
            Ok(ValueRef::Text(b)) => std::str::from_utf8(b)
                .ok()
                .and_then(|s| s.trim().parse::<i64>().ok())
                .unwrap_or(0),
            Ok(ValueRef::Null | ValueRef::Blob(_)) | Err(_) => 0,
        }
    }

    #[must_use]
    pub fn column_double(&self, col: usize) -> f64 {
        if col >= self.col_count {
            return 0.0;
        }
        match self.row.get_ref(col) {
            Ok(ValueRef::Real(f)) => f,
            Ok(ValueRef::Integer(i)) => i as f64,
            Ok(ValueRef::Text(b)) => std::str::from_utf8(b)
                .ok()
                .and_then(|s| s.trim().parse::<f64>().ok())
                .unwrap_or(0.0),
            Ok(ValueRef::Null | ValueRef::Blob(_)) | Err(_) => 0.0,
        }
    }

    pub fn column_text(&self, col: usize) -> Result<String, SqliteError> {
        if col >= self.col_count {
            return Err(SqliteError::new(-1, "column index out of range"));
        }
        match self.row.get_ref(col).map_err(SqliteError::from_rusqlite)? {
            ValueRef::Null => Ok(String::new()),
            ValueRef::Integer(i) => Ok(i.to_string()),
            ValueRef::Real(f) => Ok(f.to_string()),
            ValueRef::Text(bytes) | ValueRef::Blob(bytes) => std::str::from_utf8(bytes)
                .map(ToOwned::to_owned)
                .map_err(|e| SqliteError::new(-1, format!("invalid UTF-8 in SQLite text: {e}"))),
        }
    }

    pub fn column_blob(&self, col: usize) -> Result<Vec<u8>, SqliteError> {
        if col >= self.col_count {
            return Err(SqliteError::new(-1, "column index out of range"));
        }
        match self.row.get_ref(col).map_err(SqliteError::from_rusqlite)? {
            ValueRef::Null => Ok(Vec::new()),
            ValueRef::Blob(bytes) | ValueRef::Text(bytes) => Ok(bytes.to_vec()),
            ValueRef::Integer(i) => Ok(i.to_string().into_bytes()),
            ValueRef::Real(f) => Ok(f.to_string().into_bytes()),
        }
    }
}
