#![expect(
    unsafe_code,
    reason = "isolated FFI bindings to vendored static sqlite3 amalgamation"
)]

use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::fmt;
use std::ptr;
use std::slice;

const SQLITE_OK: c_int = 0;
const SQLITE_ROW: c_int = 100;
const SQLITE_DONE: c_int = 101;
pub const SQLITE_AUTH: c_int = 23;
const SQLITE_DENY: c_int = 1;
const SQLITE_READ: c_int = 20;
const SQLITE_SELECT: c_int = 21;
const SQLITE_FUNCTION: c_int = 31;
const SQLITE_RECURSIVE: c_int = 33;

const SQLITE_OPEN_READONLY: c_int = 0x0000_0001;
const SQLITE_OPEN_READWRITE: c_int = 0x0000_0002;
const SQLITE_OPEN_CREATE: c_int = 0x0000_0004;
const SQLITE_OPEN_FULLMUTEX: c_int = 0x0001_0000;
const SQLITE_OPEN_NOFOLLOW: c_int = 0x0100_0000;

const SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION: c_int = 1005;
const SQLITE_DBCONFIG_DEFENSIVE: c_int = 1010;
const SQLITE_DBCONFIG_TRUSTED_SCHEMA: c_int = 1017;
const SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE: c_int = 1020;
const SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE: c_int = 1021;
const SQLITE_DBCONFIG_FP_DIGITS: c_int = 1023;

const SQLITE_INTEGER: c_int = 1;
const SQLITE_FLOAT: c_int = 2;
const SQLITE_TEXT: c_int = 3;
const SQLITE_BLOB: c_int = 4;
const SQLITE_NULL: c_int = 5;

const DEFAULT_BUSY_TIMEOUT_MS: c_int = 5_000;

#[inline]
fn sqlite_transient() -> *const c_void {
    ptr::without_provenance::<c_void>(usize::MAX)
}

#[repr(C)]
struct Sqlite3 {
    _opaque: [u8; 0],
}

#[repr(C)]
struct Sqlite3Stmt {
    _opaque: [u8; 0],
}

type SqliteAuthorizer = extern "C" fn(
    *mut c_void,
    c_int,
    *const c_char,
    *const c_char,
    *const c_char,
    *const c_char,
) -> c_int;

extern "C" fn authorize_read_only(
    _: *mut c_void,
    action: c_int,
    _: *const c_char,
    _: *const c_char,
    _: *const c_char,
    _: *const c_char,
) -> c_int {
    match action {
        SQLITE_READ | SQLITE_SELECT | SQLITE_FUNCTION | SQLITE_RECURSIVE => SQLITE_OK,
        _ => SQLITE_DENY,
    }
}

unsafe extern "C" {
    fn sqlite3_open_v2(
        filename: *const c_char,
        pp_db: *mut *mut Sqlite3,
        flags: c_int,
        z_vfs: *const c_char,
    ) -> c_int;
    fn sqlite3_close_v2(db: *mut Sqlite3) -> c_int;
    fn sqlite3_db_config(db: *mut Sqlite3, op: c_int, ...) -> c_int;
    fn sqlite3_set_authorizer(
        db: *mut Sqlite3,
        callback: Option<SqliteAuthorizer>,
        auth_context: *mut c_void,
    ) -> c_int;
    fn sqlite3_prepare_v2(
        db: *mut Sqlite3,
        z_sql: *const c_char,
        n_byte: c_int,
        pp_stmt: *mut *mut Sqlite3Stmt,
        pz_tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_step(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_reset(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_clear_bindings(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_finalize(stmt: *mut Sqlite3Stmt) -> c_int;

    fn sqlite3_bind_null(stmt: *mut Sqlite3Stmt, idx: c_int) -> c_int;
    fn sqlite3_bind_int64(stmt: *mut Sqlite3Stmt, idx: c_int, val: i64) -> c_int;
    fn sqlite3_bind_double(stmt: *mut Sqlite3Stmt, idx: c_int, val: f64) -> c_int;
    fn sqlite3_bind_text(
        stmt: *mut Sqlite3Stmt,
        idx: c_int,
        val: *const c_char,
        n_bytes: c_int,
        destructor: *const c_void,
    ) -> c_int;
    fn sqlite3_bind_blob(
        stmt: *mut Sqlite3Stmt,
        idx: c_int,
        val: *const c_void,
        n_bytes: c_int,
        destructor: *const c_void,
    ) -> c_int;

    fn sqlite3_column_count(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_column_name(stmt: *mut Sqlite3Stmt, col: c_int) -> *const c_char;
    fn sqlite3_column_type(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_column_int64(stmt: *mut Sqlite3Stmt, col: c_int) -> i64;
    fn sqlite3_column_double(stmt: *mut Sqlite3Stmt, col: c_int) -> f64;
    fn sqlite3_column_text(stmt: *mut Sqlite3Stmt, col: c_int) -> *const u8;
    fn sqlite3_column_blob(stmt: *mut Sqlite3Stmt, col: c_int) -> *const c_void;
    fn sqlite3_column_bytes(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;

    fn sqlite3_changes(db: *mut Sqlite3) -> c_int;
    fn sqlite3_errcode(db: *mut Sqlite3) -> c_int;
    fn sqlite3_errmsg(db: *mut Sqlite3) -> *const c_char;
    fn sqlite3_busy_timeout(db: *mut Sqlite3, ms: c_int) -> c_int;
    fn sqlite3_libversion() -> *const c_char;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqliteFfiError {
    pub code: i32,
    pub message: String,
}

impl SqliteFfiError {
    #[must_use]
    pub fn new(code: i32, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SqliteFfiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sqlite error ({}): {}", self.code, self.message)
    }
}

impl std::error::Error for SqliteFfiError {}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepResult {
    Row,
    Done,
}

pub struct SqliteConn {
    db: *mut Sqlite3,
}

unsafe impl Send for SqliteConn {}

impl fmt::Debug for SqliteConn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SqliteConn").finish_non_exhaustive()
    }
}

impl SqliteConn {
    #[must_use]
    pub fn libversion() -> String {
        unsafe { CStr::from_ptr(sqlite3_libversion()) }
            .to_string_lossy()
            .into_owned()
    }

    pub fn open_nofollow(path: &str, mode: SqliteOpenMode) -> Result<Self, SqliteFfiError> {
        if path.starts_with("file:") || path == ":memory:" {
            return Err(SqliteFfiError::new(
                -1,
                "URI or in-memory path is not permitted for file SQLite open",
            ));
        }
        Self::open_with_flags(path, mode, SQLITE_OPEN_NOFOLLOW)
    }

    pub fn open_in_memory() -> Result<Self, SqliteFfiError> {
        Self::open_with_flags(":memory:", SqliteOpenMode::ReadWriteCreate, 0)
    }

    pub fn set_read_authorizer(&self, enabled: bool) -> Result<(), SqliteFfiError> {
        let callback = enabled.then_some(authorize_read_only as SqliteAuthorizer);
        let rc = unsafe { sqlite3_set_authorizer(self.db, callback, ptr::null_mut()) };
        if rc == SQLITE_OK {
            Ok(())
        } else {
            Err(SqliteFfiError::new(
                rc,
                "could not configure SQLite query authorization",
            ))
        }
    }

    fn open_with_flags(
        path: &str,
        mode: SqliteOpenMode,
        extra_flags: c_int,
    ) -> Result<Self, SqliteFfiError> {
        let c_path = CString::new(path)
            .map_err(|_| SqliteFfiError::new(-1, "sqlite path contains interior NUL byte"))?;
        let flags = match mode {
            SqliteOpenMode::ReadOnly => SQLITE_OPEN_READONLY | SQLITE_OPEN_FULLMUTEX,
            SqliteOpenMode::ReadWrite => SQLITE_OPEN_READWRITE | SQLITE_OPEN_FULLMUTEX,
            SqliteOpenMode::ReadWriteCreate => {
                SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX
            }
        } | extra_flags;
        let mut db: *mut Sqlite3 = ptr::null_mut();
        let rc = unsafe { sqlite3_open_v2(c_path.as_ptr(), &mut db, flags, ptr::null()) };
        if rc != SQLITE_OK {
            let msg = if db.is_null() {
                format!("sqlite3_open_v2 failed with code {rc}")
            } else {
                let err_ptr = unsafe { sqlite3_errmsg(db) };
                let s = if err_ptr.is_null() {
                    format!("sqlite3_open_v2 failed with code {rc}")
                } else {
                    unsafe { CStr::from_ptr(err_ptr) }
                        .to_string_lossy()
                        .into_owned()
                };
                let _ = unsafe { sqlite3_close_v2(db) };
                s
            };
            return Err(SqliteFfiError::new(rc, msg));
        }
        if db.is_null() {
            return Err(SqliteFfiError::new(
                -1,
                "sqlite3_open_v2 returned null handle with SQLITE_OK",
            ));
        }
        let conn = Self { db };
        for (op, val) in [
            (SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION, 0 as c_int),
            (SQLITE_DBCONFIG_DEFENSIVE, 1 as c_int),
            (SQLITE_DBCONFIG_TRUSTED_SCHEMA, 0 as c_int),
            (SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE, 0 as c_int),
            (SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE, 0 as c_int),
            (SQLITE_DBCONFIG_FP_DIGITS, 15 as c_int),
        ] {
            let cfg_rc = unsafe { sqlite3_db_config(db, op, val, ptr::null_mut::<c_int>()) };
            if cfg_rc != SQLITE_OK {
                return Err(conn.last_error(cfg_rc));
            }
        }
        conn.busy_timeout(DEFAULT_BUSY_TIMEOUT_MS)?;
        Ok(conn)
    }

    pub fn busy_timeout(&self, ms: i32) -> Result<(), SqliteFfiError> {
        let rc = unsafe { sqlite3_busy_timeout(self.db, ms as c_int) };
        if rc != SQLITE_OK {
            return Err(self.last_error(rc));
        }
        Ok(())
    }

    pub fn prepare(&self, sql: &str) -> Result<SqliteStmt<'_>, SqliteFfiError> {
        Ok(SqliteStmt {
            conn: StatementConnection::Borrowed(self),
            stmt: self.prepare_raw(sql)?,
            in_row: false,
        })
    }

    pub(crate) fn prepare_owned(self, sql: &str) -> Result<SqliteStmt<'static>, SqliteFfiError> {
        let stmt = self.prepare_raw(sql)?;
        Ok(SqliteStmt {
            conn: StatementConnection::Owned(self),
            stmt,
            in_row: false,
        })
    }

    fn prepare_raw(&self, sql: &str) -> Result<*mut Sqlite3Stmt, SqliteFfiError> {
        let len = c_int::try_from(sql.len())
            .map_err(|_| SqliteFfiError::new(-1, "SQL statement exceeds maximum length"))?;
        let mut stmt: *mut Sqlite3Stmt = ptr::null_mut();
        let mut tail: *const c_char = ptr::null();
        let rc = unsafe {
            sqlite3_prepare_v2(
                self.db,
                sql.as_ptr().cast::<c_char>(),
                len,
                &mut stmt,
                &mut tail,
            )
        };
        if rc != SQLITE_OK {
            return Err(self.last_error(rc));
        }
        if stmt.is_null() {
            return Err(SqliteFfiError::new(
                -1,
                "SQL string contained no executable statement",
            ));
        }
        Ok(stmt)
    }

    pub fn execute_batch(&self, sql: &str) -> Result<(), SqliteFfiError> {
        if sql.as_bytes().contains(&0) {
            return Err(SqliteFfiError::new(
                -1,
                "SQL batch must not contain NUL bytes",
            ));
        }
        let mut rest = sql.as_bytes();
        while !rest.is_empty() {
            let len = c_int::try_from(rest.len())
                .map_err(|_| SqliteFfiError::new(-1, "SQL batch exceeds maximum length"))?;
            let mut stmt_ptr: *mut Sqlite3Stmt = ptr::null_mut();
            let mut tail: *const c_char = ptr::null();
            let start_ptr = rest.as_ptr().cast::<c_char>();
            let rc =
                unsafe { sqlite3_prepare_v2(self.db, start_ptr, len, &mut stmt_ptr, &mut tail) };
            if rc != SQLITE_OK {
                return Err(self.last_error(rc));
            }
            if !stmt_ptr.is_null() {
                let mut stmt = SqliteStmt {
                    conn: StatementConnection::Borrowed(self),
                    stmt: stmt_ptr,
                    in_row: false,
                };
                while stmt.step()? == StepResult::Row {}
            }
            if tail.is_null() {
                break;
            }
            let start_addr = start_ptr.addr();
            let end_addr = start_addr.saturating_add(rest.len());
            let tail_addr = tail.addr();
            if tail_addr < start_addr || tail_addr > end_addr {
                return Err(SqliteFfiError::new(
                    -1,
                    "sqlite3_prepare_v2 returned out-of-bounds tail pointer",
                ));
            }
            let consumed = unsafe { tail.offset_from(start_ptr) };
            if consumed <= 0 || consumed as usize > rest.len() {
                break;
            }
            rest = &rest[consumed as usize..];
        }
        Ok(())
    }

    #[must_use]
    pub fn changes(&self) -> u64 {
        let n = unsafe { sqlite3_changes(self.db) };
        u64::try_from(n).unwrap_or(0)
    }

    fn last_error(&self, code: c_int) -> SqliteFfiError {
        let ptr = unsafe { sqlite3_errmsg(self.db) };
        let msg = if ptr.is_null() {
            format!("sqlite error code {code}")
        } else {
            unsafe { CStr::from_ptr(ptr) }
                .to_string_lossy()
                .into_owned()
        };
        SqliteFfiError::new(code, msg)
    }
}

impl Drop for SqliteConn {
    fn drop(&mut self) {
        if !self.db.is_null() {
            let _ = unsafe { sqlite3_close_v2(self.db) };
            self.db = ptr::null_mut();
        }
    }
}

pub struct SqliteStmt<'conn> {
    conn: StatementConnection<'conn>,
    stmt: *mut Sqlite3Stmt,
    in_row: bool,
}

enum StatementConnection<'conn> {
    Borrowed(&'conn SqliteConn),
    Owned(SqliteConn),
}

impl fmt::Debug for SqliteStmt<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SqliteStmt").finish_non_exhaustive()
    }
}

impl SqliteStmt<'_> {
    pub(crate) fn connection(&self) -> &SqliteConn {
        match &self.conn {
            StatementConnection::Borrowed(conn) => conn,
            StatementConnection::Owned(conn) => conn,
        }
    }

    pub fn bind_null(&mut self, idx: i32) -> Result<(), SqliteFfiError> {
        let rc = unsafe { sqlite3_bind_null(self.stmt, idx as c_int) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn bind_int64(&mut self, idx: i32, val: i64) -> Result<(), SqliteFfiError> {
        let rc = unsafe { sqlite3_bind_int64(self.stmt, idx as c_int, val) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn bind_double(&mut self, idx: i32, val: f64) -> Result<(), SqliteFfiError> {
        let rc = unsafe { sqlite3_bind_double(self.stmt, idx as c_int, val) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn bind_text(&mut self, idx: i32, val: &str) -> Result<(), SqliteFfiError> {
        let len = c_int::try_from(val.len())
            .map_err(|_| SqliteFfiError::new(-1, "bound text exceeds i32::MAX bytes"))?;
        let ptr = if val.is_empty() {
            c"".as_ptr()
        } else {
            val.as_ptr().cast::<c_char>()
        };
        let rc =
            unsafe { sqlite3_bind_text(self.stmt, idx as c_int, ptr, len, sqlite_transient()) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn bind_blob(&mut self, idx: i32, val: &[u8]) -> Result<(), SqliteFfiError> {
        let len = c_int::try_from(val.len())
            .map_err(|_| SqliteFfiError::new(-1, "bound blob exceeds i32::MAX bytes"))?;
        static EMPTY_BLOB_SENTINEL: u8 = 0;
        let ptr = if val.is_empty() {
            ptr::from_ref(&EMPTY_BLOB_SENTINEL).cast::<c_void>()
        } else {
            val.as_ptr().cast::<c_void>()
        };
        let rc =
            unsafe { sqlite3_bind_blob(self.stmt, idx as c_int, ptr, len, sqlite_transient()) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn step(&mut self) -> Result<StepResult, SqliteFfiError> {
        match unsafe { sqlite3_step(self.stmt) } {
            SQLITE_ROW => {
                self.in_row = true;
                Ok(StepResult::Row)
            }
            SQLITE_DONE => {
                self.in_row = false;
                Ok(StepResult::Done)
            }
            other => {
                self.in_row = false;
                Err(self.connection().last_error(other))
            }
        }
    }

    pub fn reset(&mut self) -> Result<(), SqliteFfiError> {
        self.in_row = false;
        let rc = unsafe { sqlite3_reset(self.stmt) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    pub fn clear_bindings(&mut self) -> Result<(), SqliteFfiError> {
        let rc = unsafe { sqlite3_clear_bindings(self.stmt) };
        if rc != SQLITE_OK {
            return Err(self.connection().last_error(rc));
        }
        Ok(())
    }

    #[must_use]
    pub fn column_count(&self) -> usize {
        let n = unsafe { sqlite3_column_count(self.stmt) };
        usize::try_from(n).unwrap_or(0)
    }

    #[must_use]
    pub fn column_name(&self, col: usize) -> Option<String> {
        let idx = c_int::try_from(col).ok()?;
        let ptr = unsafe { sqlite3_column_name(self.stmt, idx) };
        if ptr.is_null() {
            return None;
        }
        Some(
            unsafe { CStr::from_ptr(ptr) }
                .to_string_lossy()
                .into_owned(),
        )
    }

    #[must_use]
    pub fn column_type(&self, col: usize) -> SqliteValueType {
        if !self.in_row || col >= self.column_count() {
            return SqliteValueType::Null;
        }
        let Ok(idx) = c_int::try_from(col) else {
            return SqliteValueType::Null;
        };
        match unsafe { sqlite3_column_type(self.stmt, idx) } {
            SQLITE_INTEGER => SqliteValueType::Integer,
            SQLITE_FLOAT => SqliteValueType::Float,
            SQLITE_TEXT => SqliteValueType::Text,
            SQLITE_BLOB => SqliteValueType::Blob,
            SQLITE_NULL => SqliteValueType::Null,
            _ => SqliteValueType::Null,
        }
    }

    #[must_use]
    pub fn column_int64(&self, col: usize) -> i64 {
        if !self.in_row || col >= self.column_count() {
            return 0;
        }
        let Ok(idx) = c_int::try_from(col) else {
            return 0;
        };
        unsafe { sqlite3_column_int64(self.stmt, idx) }
    }

    #[must_use]
    pub fn column_double(&self, col: usize) -> f64 {
        if !self.in_row || col >= self.column_count() {
            return 0.0;
        }
        let Ok(idx) = c_int::try_from(col) else {
            return 0.0;
        };
        unsafe { sqlite3_column_double(self.stmt, idx) }
    }

    pub fn column_text(&self, col: usize) -> Result<String, SqliteFfiError> {
        if !self.in_row {
            return Err(SqliteFfiError::new(
                -1,
                "column read requires an active SQLite row",
            ));
        }
        if col >= self.column_count() {
            return Err(SqliteFfiError::new(-1, "column index out of range"));
        }
        let idx = c_int::try_from(col)
            .map_err(|_| SqliteFfiError::new(-1, "column index out of range"))?;
        let ptr = unsafe { sqlite3_column_text(self.stmt, idx) };
        if ptr.is_null() {
            let err = unsafe { sqlite3_errcode(self.connection().db) };
            if err != SQLITE_OK && err != SQLITE_ROW && err != SQLITE_DONE {
                return Err(self.connection().last_error(err));
            }
            return Ok(String::new());
        }
        let n_bytes = unsafe { sqlite3_column_bytes(self.stmt, idx) };
        let len = usize::try_from(n_bytes)
            .map_err(|_| SqliteFfiError::new(-1, "SQLite returned negative text byte length"))?;
        if len == 0 {
            return Ok(String::new());
        }
        let bytes = unsafe { slice::from_raw_parts(ptr, len) };
        std::str::from_utf8(bytes)
            .map(ToOwned::to_owned)
            .map_err(|e| SqliteFfiError::new(-1, format!("invalid UTF-8 in SQLite text: {e}")))
    }

    pub fn column_blob(&self, col: usize) -> Result<Vec<u8>, SqliteFfiError> {
        if !self.in_row {
            return Err(SqliteFfiError::new(
                -1,
                "column read requires an active SQLite row",
            ));
        }
        if col >= self.column_count() {
            return Err(SqliteFfiError::new(-1, "column index out of range"));
        }
        let idx = c_int::try_from(col)
            .map_err(|_| SqliteFfiError::new(-1, "column index out of range"))?;
        let ptr = unsafe { sqlite3_column_blob(self.stmt, idx) };
        if ptr.is_null() {
            let err = unsafe { sqlite3_errcode(self.connection().db) };
            if err != SQLITE_OK && err != SQLITE_ROW && err != SQLITE_DONE {
                return Err(self.connection().last_error(err));
            }
            return Ok(Vec::new());
        }
        let n_bytes = unsafe { sqlite3_column_bytes(self.stmt, idx) };
        let len = usize::try_from(n_bytes)
            .map_err(|_| SqliteFfiError::new(-1, "SQLite returned negative blob byte length"))?;
        if len == 0 {
            return Ok(Vec::new());
        }
        let bytes = unsafe { slice::from_raw_parts(ptr.cast::<u8>(), len) };
        Ok(bytes.to_vec())
    }
}

impl Drop for SqliteStmt<'_> {
    fn drop(&mut self) {
        if !self.stmt.is_null() {
            let _ = unsafe { sqlite3_finalize(self.stmt) };
            self.stmt = ptr::null_mut();
        }
    }
}
