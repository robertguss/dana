#![forbid(unsafe_code)]

use crate::db::postgres::{
    PostgresClient, admit_postgres_source_in_tx, query_postgres_source_in_tx,
    query_postgres_sql_group_in_tx,
};
use crate::db::sqlite::{
    admit_sqlite_source_in_tx, decode_sqlite_cell, map_sqlite_err, query_sqlite_source_in_tx,
    verify_sqlite_table_lock, verify_sqlite_table_lock_for_upsert,
};
use crate::db::sqlite_ext::query_sqlite_sql_group_in_tx;
use crate::db::{DbBinding, quote_pg_table_ref, quote_sql_ident};
use crate::ffi::{SqliteConn, SqliteOpenMode, StepResult};
use crate::formats::fs_safe::resolve_host_sqlite_path;
use crate::plan::SqlGroup;
use crate::vm::batch::ColumnBatch;
use crate::vm::stream::PushFlow;
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::ir::{Field, Payload, ScalarTy, Source, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::path::PathBuf;

enum ReadSession {
    Sqlite {
        conn: SqliteConn,
        verified: BTreeSet<(String, String)>,
    },
    Postgres {
        client: PostgresClient,
        verified: BTreeSet<(String, String)>,
    },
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

    fn ensure_verified(
        &mut self,
        conn_name: &str,
        locks: &[(&str, &EntryLock)],
    ) -> Result<(), String> {
        for &(table, lock) in locks {
            let key = (conn_name.to_owned(), table.to_owned());
            match self {
                Self::Sqlite { conn, verified } if !verified.contains(&key) => {
                    conn.set_read_authorizer(false).map_err(map_sqlite_err)?;
                    verify_sqlite_table_lock(conn, table, lock)?;
                    verified.insert(key);
                }
                Self::Postgres { client, verified } if !verified.contains(&key) => {
                    client.verify_table_lock(table, lock)?;
                    verified.insert(key);
                }
                Self::Sqlite { .. } | Self::Postgres { .. } => (),
            }
        }
        if let Self::Sqlite { conn, .. } = self {
            conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
        }
        Ok(())
    }

    fn verify_upsert(
        &mut self,
        table: &str,
        lock: &EntryLock,
        write_cols: &[String],
    ) -> Result<(), String> {
        match self {
            Self::Sqlite { conn, .. } => {
                conn.set_read_authorizer(false).map_err(map_sqlite_err)?;
                let res = verify_sqlite_table_lock_for_upsert(conn, table, lock, write_cols);
                conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
                res
            }
            Self::Postgres { client, .. } => {
                client.verify_table_lock_for_upsert(table, lock, write_cols)
            }
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum SessionKey {
    Sqlite(PathBuf),
    Postgres(String),
}

fn session<'a>(
    sessions: &'a mut BTreeMap<SessionKey, ReadSession>,
    conn_name: &str,
    binding: &DbBinding,
) -> Result<&'a mut ReadSession, String> {
    let key = match binding {
        DbBinding::SqlitePath(path) => SessionKey::Sqlite(path.clone()),
        DbBinding::PostgresUri(_) => SessionKey::Postgres(conn_name.to_owned()),
    };
    Ok(match sessions.entry(key) {
        Entry::Occupied(entry) => entry.into_mut(),
        Entry::Vacant(entry) => entry.insert(ReadSession::open(binding)?),
    })
}

#[derive(Default)]
pub(crate) struct DbReadSessions {
    sessions: RefCell<BTreeMap<SessionKey, ReadSession>>,
    admitted: RefCell<BTreeSet<usize>>,
}

pub(crate) struct DbTableTarget<'a> {
    pub conn_name: &'a str,
    pub table: &'a str,
    pub binding: &'a DbBinding,
    pub lock: &'a EntryLock,
}

impl DbReadSessions {
    pub fn read_source(
        &self,
        source_idx: usize,
        target: DbTableTarget<'_>,
        source: &Source,
        on_batch: &mut impl FnMut(ColumnBatch) -> Result<PushFlow, String>,
    ) -> Result<(), String> {
        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        let session = session(&mut guard, target.conn_name, target.binding)?;
        session.ensure_verified(target.conn_name, &[(target.table, target.lock)])?;
        let already_admitted = self
            .admitted
            .try_borrow()
            .map_err(|_| "re-entrant database admission borrow".to_owned())?
            .contains(&source_idx);
        let can_cancel = already_admitted
            || (matches!(session, ReadSession::Postgres { .. })
                && !pg_table_needs_admission(source, target.lock));
        let mut gated = |batch: ColumnBatch| -> Result<PushFlow, String> {
            let flow = on_batch(batch)?;
            Ok(if can_cancel { flow } else { PushFlow::Continue })
        };
        match session {
            ReadSession::Sqlite { conn, .. } => {
                query_sqlite_source_in_tx(conn, target.table, source, &mut gated)?;
            }
            ReadSession::Postgres { client, .. } => {
                query_postgres_source_in_tx(client, target.table, target.lock, source, &mut gated)?;
            }
        }
        self.admitted
            .try_borrow_mut()
            .map_err(|_| "re-entrant database admission borrow".to_owned())?
            .insert(source_idx);
        Ok(())
    }

    pub fn execute_sql_group(
        &self,
        binding: &DbBinding,
        locks: &[(&str, &EntryLock)],
        sources: &[Source],
        group: &SqlGroup,
        on_batch: &mut impl FnMut(ColumnBatch) -> Result<PushFlow, String>,
    ) -> Result<(), String> {
        let conn_name = group.db_conn.as_str();
        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        let session = session(&mut guard, conn_name, binding)?;
        session.ensure_verified(conn_name, locks)?;
        let mut admitted = self
            .admitted
            .try_borrow_mut()
            .map_err(|_| "re-entrant database admission borrow".to_owned())?;
        for (idx, (table, source_idx)) in group.tables.iter().enumerate() {
            if admitted.contains(source_idx) {
                continue;
            }
            let source = sources
                .get(*source_idx)
                .ok_or_else(|| "SQL group references an unknown source".to_owned())?;
            let lock = locks
                .get(idx)
                .map(|(_, lock)| *lock)
                .ok_or_else(|| "SQL group missing table lock".to_owned())?;
            match session {
                ReadSession::Sqlite { conn, .. } => {
                    admit_sqlite_source_in_tx(conn, table, source)?;
                }
                ReadSession::Postgres { client, .. } => {
                    if pg_table_needs_admission(source, lock) {
                        admit_postgres_source_in_tx(client, table, source)?;
                    }
                }
            }
            admitted.insert(*source_idx);
        }
        let can_cancel = !group.has_fallible && group.post_ops.is_empty();
        let mut downstream_done = false;
        let mut gated = |batch: ColumnBatch| -> Result<PushFlow, String> {
            if downstream_done {
                return Ok(PushFlow::Continue);
            }
            let flow = on_batch(batch)?;
            if flow == PushFlow::Done {
                if can_cancel {
                    return Ok(PushFlow::Done);
                }
                downstream_done = true;
            }
            Ok(PushFlow::Continue)
        };
        match session {
            ReadSession::Sqlite { conn, .. } => {
                query_sqlite_sql_group_in_tx(conn, group, &mut gated)
            }
            ReadSession::Postgres { client, .. } => {
                query_postgres_sql_group_in_tx(client, group, &mut gated)
            }
        }
    }

    pub fn verify_upsert_target(
        &self,
        conn_name: &str,
        binding: &DbBinding,
        table: &str,
        lock: &EntryLock,
        write_cols: &[String],
    ) -> Result<(), String> {
        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        let session = session(&mut guard, conn_name, binding)?;
        session.verify_upsert(table, lock, write_cols)
    }

    pub fn read_table_rows_readonly(
        &self,
        conn_name: &str,
        binding: &DbBinding,
        table: &str,
        lock: &EntryLock,
        fields: &[Field],
    ) -> Result<Vec<Vec<Payload>>, String> {
        let cols_quoted: Vec<String> = fields
            .iter()
            .map(|f| quote_sql_ident(&f.name))
            .collect::<Result<Vec<_>, _>>()?;
        let mut tys: Vec<ScalarTy> = Vec::with_capacity(fields.len());
        for f in fields {
            let col_lock = lock.col(&f.name).ok_or_else(|| {
                format!(
                    "column '{}' missing from schema.lock for '{conn_name}.{table}'",
                    f.name
                )
            })?;
            tys.push(ScalarTy {
                base: col_lock.base,
                nullable: col_lock.nullable,
            });
        }

        let mut guard = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        let session = session(&mut guard, conn_name, binding)?;
        session.ensure_verified(conn_name, &[(table, lock)])?;

        match session {
            ReadSession::Sqlite { conn, .. } => {
                let qtbl = quote_sql_ident(table)?;
                let sql = format!("SELECT {} FROM {qtbl}", cols_quoted.join(", "));
                let mut stmt = conn.prepare(&sql).map_err(map_sqlite_err)?;
                let mut rows = Vec::new();
                while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
                    let mut row = Vec::with_capacity(tys.len());
                    for (ci, (f, &ty)) in fields.iter().zip(&tys).enumerate() {
                        let p = decode_sqlite_cell(&stmt, ci, &f.name, ty)?;
                        if !Value(ty, p.clone()).valid() {
                            return Err(format!(
                                "SQLite column '{table}.{}' value out of Dana domain",
                                f.name
                            ));
                        }
                        row.push(p);
                    }
                    rows.push(row);
                }
                Ok(rows)
            }
            ReadSession::Postgres { client, .. } => {
                let qtbl = quote_pg_table_ref(table)?;
                let sql = format!("SELECT {} FROM {qtbl}", cols_quoted.join(", "));
                let mut rows = Vec::new();
                client.query_batches(&sql, &[], &tys, &mut |batch| {
                    for r in 0..batch.len {
                        let row: Vec<Payload> =
                            batch.cols.iter().map(|c| c.get_payload(r)).collect();
                        rows.push(row);
                    }
                    Ok(())
                })?;
                Ok(rows)
            }
        }
    }
}

fn pg_table_needs_admission(source: &Source, lock: &EntryLock) -> bool {
    for col in &source.columns {
        if col.predicate.is_some() {
            return true;
        }
        let Some(col_lock) = lock.col(&col.raw) else {
            return true;
        };
        let domain_total = matches!(
            col_lock.native_type,
            NativeType::Bigint
                | NativeType::Integer
                | NativeType::Smallint
                | NativeType::Boolean
                | NativeType::Text
                | NativeType::TextSized(_)
                | NativeType::Uuid
                | NativeType::Bytea
        );
        if !domain_total {
            return true;
        }
    }
    for key in &source.keys {
        let raw_cols: BTreeSet<&str> = key
            .iter()
            .filter_map(|name| {
                source
                    .columns
                    .iter()
                    .find(|c| c.name == *name)
                    .map(|c| c.raw.as_str())
            })
            .collect();
        if raw_cols.len() != key.len() {
            return true;
        }
        let covered = lock
            .keys
            .iter()
            .any(|lk| lk.iter().all(|c| raw_cols.contains(c.as_str())));
        if !covered {
            return true;
        }
    }
    false
}
