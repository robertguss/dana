#![forbid(unsafe_code)]

use crate::db::DbBinding;
use crate::db::postgres::{
    PostgresClient, query_postgres_source_in_tx, query_postgres_sql_group_in_tx,
};
use crate::db::sqlite::{map_sqlite_err, query_sqlite_source_in_tx, verify_sqlite_table_lock};
use crate::db::sqlite_ext::query_sqlite_sql_group_in_tx;
use crate::ffi::{SqliteConn, SqliteOpenMode};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::host::lock::EntryLock;
use crate::ir::Source;
use crate::plan::SqlGroup;
use crate::vm::batch::ColumnBatch;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

enum ReadSession {
    Sqlite {
        conn: SqliteConn,
        verified: BTreeSet<String>,
    },
    Postgres {
        client: PostgresClient,
        verified: BTreeSet<String>,
    },
}

impl Drop for ReadSession {
    fn drop(&mut self) {
        match self {
            Self::Sqlite { conn, .. } => {
                let _ = conn.set_read_authorizer(false);
                let _ = conn.execute_batch("ROLLBACK;");
            }
            Self::Postgres { client, .. } => {
                let _ = client.execute("ROLLBACK", &[]);
            }
        }
    }
}

impl ReadSession {
    fn open(binding: &DbBinding) -> Result<Self, String> {
        match binding {
            DbBinding::SqlitePath(db_path) => {
                let (resolved, _) = resolve_host_sqlite_path(db_path)?;
                let conn = SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly)
                    .map_err(map_sqlite_err)?;
                conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
                    .map_err(map_sqlite_err)?;
                Ok(Self::Sqlite {
                    conn,
                    verified: BTreeSet::new(),
                })
            }
            DbBinding::PostgresUri(uri) => {
                let mut client = PostgresClient::connect(uri)?;
                client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY", &[])?;
                Ok(Self::Postgres {
                    client,
                    verified: BTreeSet::new(),
                })
            }
        }
    }

    fn ensure_verified(&mut self, locks: &[(&str, &EntryLock)]) -> Result<(), String> {
        match self {
            Self::Sqlite { conn, verified } => {
                let need_any = locks.iter().any(|(t, _)| !verified.contains(*t));
                if need_any {
                    conn.set_read_authorizer(false).map_err(map_sqlite_err)?;
                    for &(table, lock) in locks {
                        if !verified.contains(table) {
                            verify_sqlite_table_lock(conn, table, lock)?;
                            verified.insert(table.to_owned());
                        }
                    }
                }
                conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
                Ok(())
            }
            Self::Postgres { client, verified } => {
                for &(table, lock) in locks {
                    if !verified.contains(table) {
                        client.verify_table_lock(table, lock)?;
                        verified.insert(table.to_owned());
                    }
                }
                Ok(())
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct DbReadSessions {
    sessions: RefCell<BTreeMap<String, ReadSession>>,
}

impl DbReadSessions {
    pub fn read_source(
        &self,
        conn_name: &str,
        binding: &DbBinding,
        table: &str,
        lock: &EntryLock,
        source: &Source,
        on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        if !guard.contains_key(conn_name) {
            guard.insert(conn_name.to_owned(), ReadSession::open(binding)?);
        }
        let session = guard
            .get_mut(conn_name)
            .ok_or_else(|| format!("missing read session for '{conn_name}'"))?;
        session.ensure_verified(&[(table, lock)])?;
        match session {
            ReadSession::Sqlite { conn, .. } => {
                query_sqlite_source_in_tx(conn, table, source, on_batch)
            }
            ReadSession::Postgres { client, .. } => {
                query_postgres_source_in_tx(client, table, source, on_batch)
            }
        }
    }

    pub fn execute_sql_group(
        &self,
        conn_name: &str,
        binding: &DbBinding,
        locks: &[(&str, &EntryLock)],
        group: &SqlGroup,
        on_batch: &mut impl FnMut(ColumnBatch) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        if !guard.contains_key(conn_name) {
            guard.insert(conn_name.to_owned(), ReadSession::open(binding)?);
        }
        let session = guard
            .get_mut(conn_name)
            .ok_or_else(|| format!("missing read session for '{conn_name}'"))?;
        session.ensure_verified(locks)?;
        match session {
            ReadSession::Sqlite { conn, .. } => query_sqlite_sql_group_in_tx(conn, group, on_batch),
            ReadSession::Postgres { client, .. } => {
                query_postgres_sql_group_in_tx(client, group, on_batch)
            }
        }
    }
}
