#![forbid(unsafe_code)]

use crate::db::postgres::{
    PgClusterId, PgTableIdentity, PostgresClient, admit_postgres_source_fast_in_tx,
    query_postgres_source_in_tx, query_postgres_sql_group_in_tx,
};
use crate::db::sqlite::{
    SqliteConn, SqliteOpenMode, decode_sqlite_cell, map_sqlite_err, query_sqlite_source_in_tx,
    verify_sqlite_table_lock_for_upsert, verify_sqlite_table_lock_with_covered,
};
use crate::db::{DbBinding, quote_pg_table_ref, quote_sql_ident};
use crate::formats::fs_safe::{FileIdentity, resolve_host_sqlite_path};
use crate::plan::SqlGroup;
use crate::runtime::versions::{InputVersion, hash_sqlite_db_files};
use crate::vm::batch::ColumnBatch;
use crate::vm::stream::PushFlow;
use dana_core::host::lock::{EntryLock, NativeType};
use dana_core::ir::{Adapter, Field, Payload, Program, ScalarTy, Source, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::path::PathBuf;

enum ReadSession {
    Sqlite {
        conn: SqliteConn,
        file_id: FileIdentity,
        verified: BTreeMap<(String, String), BTreeSet<String>>,
    },
    Postgres {
        client: Box<PostgresClient>,
        verified: BTreeMap<(String, String), PgTableIdentity>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum DbSourceIdentity {
    Sqlite {
        file_id: FileIdentity,
        covered_tables: BTreeSet<String>,
    },
    Postgres(PgTableIdentity),
}

impl ReadSession {
    fn open(binding: &DbBinding) -> Result<Self, String> {
        match binding {
            DbBinding::SqlitePath(db_path) => {
                let (resolved, file_id) = resolve_host_sqlite_path(db_path)?;
                let conn = SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly)
                    .map_err(map_sqlite_err)?;
                conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
                    .map_err(map_sqlite_err)?;
                Ok(Self::Sqlite {
                    conn,
                    file_id,
                    verified: BTreeMap::new(),
                })
            }
            DbBinding::PostgresUri(uri) => {
                let mut client = PostgresClient::connect(uri)?;
                client.init_cluster_id();
                client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY", &[])?;
                Ok(Self::Postgres {
                    client: Box::new(client),
                    verified: BTreeMap::new(),
                })
            }
        }
    }

    fn ensure_verified(
        &mut self,
        conn_name: &str,
        locks: &[(&str, &EntryLock)],
    ) -> Result<Vec<DbSourceIdentity>, String> {
        let mut out = Vec::with_capacity(locks.len());
        for &(table, lock) in locks {
            let key = (conn_name.to_owned(), table.to_owned());
            match self {
                Self::Sqlite {
                    conn,
                    file_id,
                    verified,
                } => {
                    let covered_tables = if let Some(existing) = verified.get(&key) {
                        existing.clone()
                    } else {
                        conn.set_read_authorizer(false).map_err(map_sqlite_err)?;
                        let cov = verify_sqlite_table_lock_with_covered(conn, table, lock)?;
                        verified.insert(key, cov.clone());
                        cov
                    };
                    out.push(DbSourceIdentity::Sqlite {
                        file_id: *file_id,
                        covered_tables,
                    });
                }
                Self::Postgres { client, verified } => {
                    let id = if let Some(existing) = verified.get(&key) {
                        existing.clone()
                    } else {
                        let id = client.verify_table_lock_with_identity(table, lock)?;
                        verified.insert(key, id.clone());
                        id
                    };
                    out.push(DbSourceIdentity::Postgres(id));
                }
            }
        }
        if let Self::Sqlite { conn, .. } = self {
            conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
        }
        Ok(out)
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
    source_identities: RefCell<Vec<(DbSourceIdentity, usize)>>,
}

fn pg_identities_may_alias(a: &PgTableIdentity, b: &PgTableIdentity) -> bool {
    if a.db_oid != b.db_oid {
        return false;
    }
    let same_or_unknown_cluster = match (&a.cluster, &b.cluster) {
        (PgClusterId::SystemIdentifier(sa), PgClusterId::SystemIdentifier(sb)) => sa == sb,
        _ => true,
    };
    if !same_or_unknown_cluster {
        return false;
    }
    a.covered_oids
        .iter()
        .any(|oid| b.covered_oids.contains(oid))
}

fn db_identities_may_alias(a: &DbSourceIdentity, b: &DbSourceIdentity) -> bool {
    match (a, b) {
        (
            DbSourceIdentity::Sqlite {
                file_id: fa,
                covered_tables: ca,
            },
            DbSourceIdentity::Sqlite {
                file_id: fb,
                covered_tables: cb,
            },
        ) => fa == fb && ca.iter().any(|t| cb.contains(t)),
        (DbSourceIdentity::Postgres(pa), DbSourceIdentity::Postgres(pb)) => {
            pg_identities_may_alias(pa, pb)
        }
        _ => false,
    }
}

pub(crate) struct DbTableTarget<'a> {
    pub conn_name: &'a str,
    pub table: &'a str,
    pub binding: &'a DbBinding,
    pub lock: &'a EntryLock,
}

impl DbReadSessions {
    fn record_source_identity(
        &self,
        id: DbSourceIdentity,
        source_idx: usize,
        table: &str,
    ) -> Result<(), String> {
        let mut ids = self
            .source_identities
            .try_borrow_mut()
            .map_err(|_| "re-entrant database source identity borrow".to_owned())?;
        for (existing, prev_idx) in ids.iter() {
            if *prev_idx != source_idx && db_identities_may_alias(existing, &id) {
                let engine = match &id {
                    DbSourceIdentity::Sqlite { .. } => "SQLite",
                    DbSourceIdentity::Postgres(_) => "PostgreSQL",
                };
                return Err(format!(
                    "multiple database sources alias the same {engine} table '{table}'"
                ));
            }
        }
        if !ids
            .iter()
            .any(|(existing, prev_idx)| *prev_idx == source_idx && *existing == id)
        {
            ids.push((id, source_idx));
        }
        Ok(())
    }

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
        let ids = session.ensure_verified(target.conn_name, &[(target.table, target.lock)])?;
        let pg_has_inherited_children = ids.first().is_some_and(|id| {
            matches!(
                id,
                DbSourceIdentity::Postgres(pg_id) if pg_id.has_inherited_children
            )
        });
        if let Some(id) = ids.into_iter().next() {
            self.record_source_identity(id, source_idx, target.table)?;
        }
        let already_admitted = self
            .admitted
            .try_borrow()
            .map_err(|_| "re-entrant database admission borrow".to_owned())?
            .contains(&source_idx);
        let can_cancel = already_admitted
            || (matches!(session, ReadSession::Postgres { .. })
                && !pg_table_needs_admission(source, target.lock, pg_has_inherited_children));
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
        let ids = session.ensure_verified(conn_name, locks)?;
        for ((table, source_idx), id) in group.tables.iter().zip(&ids) {
            self.record_source_identity(id.clone(), *source_idx, table)?;
        }
        let mut admitted = self
            .admitted
            .try_borrow_mut()
            .map_err(|_| "re-entrant database admission borrow".to_owned())?;
        for (idx, ((table, source_idx), id)) in group.tables.iter().zip(&ids).enumerate() {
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
            match (&mut *session, id) {
                (ReadSession::Sqlite { .. }, _) => {
                    return Err("SQLite SQL pushdown is not supported".to_owned());
                }
                (ReadSession::Postgres { client, .. }, DbSourceIdentity::Postgres(pg_id)) => {
                    admit_postgres_source_fast_in_tx(client, table, lock, pg_id, source)?;
                }
                _ => {
                    return Err("mismatched database session and table identity".to_owned());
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
            ReadSession::Sqlite { .. } => Err("SQLite SQL pushdown is not supported".to_owned()),
            ReadSession::Postgres { client, .. } => {
                query_postgres_sql_group_in_tx(client, group, &mut gated)
            }
        }
    }

    pub fn collect_input_versions(
        &self,
        program: &Program,
        db_resolved: &BTreeMap<String, (DbBinding, Option<FileIdentity>)>,
    ) -> Result<Vec<InputVersion>, String> {
        let ids = self
            .source_identities
            .try_borrow()
            .map_err(|_| "re-entrant database source identity borrow".to_owned())?;
        let mut sessions = self
            .sessions
            .try_borrow_mut()
            .map_err(|_| "re-entrant database read session borrow".to_owned())?;
        let mut versions = Vec::new();
        let mut seen = BTreeSet::new();
        for (id, source_idx) in ids.iter() {
            if !seen.insert(*source_idx) {
                continue;
            }
            let Some(source) = program.sources.get(*source_idx) else {
                continue;
            };
            let Adapter::Db(conn, table) = &source.ty.0 else {
                continue;
            };
            let Some((binding, _)) = db_resolved.get(conn) else {
                continue;
            };
            let sess = session(&mut sessions, conn, binding)?;
            match (sess, id, binding) {
                (ReadSession::Sqlite { conn: sconn, .. }, _, DbBinding::SqlitePath(db_path)) => {
                    let file_hash = hash_sqlite_db_files(db_path)?;
                    sconn.set_read_authorizer(false).map_err(map_sqlite_err)?;
                    let sv_res = (|| -> Result<i64, String> {
                        let mut stmt = sconn
                            .prepare("PRAGMA schema_version")
                            .map_err(map_sqlite_err)?;
                        let mut rows = stmt.query();
                        let row = rows
                            .next_row()
                            .map_err(map_sqlite_err)?
                            .ok_or_else(|| "PRAGMA schema_version returned no row".to_owned())?;
                        Ok(row.column_int64(0))
                    })();
                    let _ = sconn.set_read_authorizer(true);
                    let schema_version = sv_res?;
                    versions.push(InputVersion::Db {
                        conn: conn.clone(),
                        table: table.clone(),
                        identity: format!("sqlite:{file_hash}"),
                        snapshot: format!("schema_version={schema_version}"),
                    });
                }
                (ReadSession::Postgres { client, .. }, DbSourceIdentity::Postgres(pg_id), _) => {
                    let cluster = match &pg_id.cluster {
                        PgClusterId::SystemIdentifier(s) => s.as_str(),
                        PgClusterId::Unknown => "unknown",
                    };
                    let mut snap: Option<String> = None;
                    let _ = client.query_rows_text(
                        "SELECT pg_current_snapshot()::text",
                        &[],
                        |_fields, cells| {
                            if snap.is_none()
                                && let Some(Some(bytes)) = cells.first()
                                && let Ok(s) = std::str::from_utf8(bytes)
                            {
                                snap = Some(s.to_owned());
                            }
                            Ok(())
                        },
                    )?;
                    let snap =
                        snap.ok_or_else(|| "failed to read pg_current_snapshot()".to_owned())?;
                    versions.push(InputVersion::Db {
                        conn: conn.clone(),
                        table: table.clone(),
                        identity: format!("pg:{cluster}:{}:{}", pg_id.db_oid, pg_id.rel_oid),
                        snapshot: snap,
                    });
                }
                _ => {}
            }
        }
        Ok(versions)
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
                let mut qrows = stmt.query();
                while let Some(qrow) = qrows.next_row().map_err(map_sqlite_err)? {
                    let mut row = Vec::with_capacity(tys.len());
                    for (ci, (f, &ty)) in fields.iter().zip(&tys).enumerate() {
                        let p = decode_sqlite_cell(&qrow, ci, &f.name, ty)?;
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

fn pg_table_needs_admission(
    source: &Source,
    lock: &EntryLock,
    has_inherited_children: bool,
) -> bool {
    if !source.keys.is_empty() && has_inherited_children {
        return true;
    }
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
                | NativeType::Bpchar
                | NativeType::BpcharSized(_)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_id(cluster: PgClusterId, db_oid: i64, rel_oid: i64, covered: &[i64]) -> PgTableIdentity {
        PgTableIdentity {
            cluster,
            db_oid,
            rel_oid,
            covered_oids: covered.iter().copied().collect(),
            has_inherited_children: false,
            interval_cols: BTreeSet::new(),
            validated_checks: BTreeSet::new(),
        }
    }

    #[test]
    fn pg_source_identity_dedup_rejects_alias_and_allows_distinct_or_same_source()
    -> Result<(), String> {
        let sessions = DbReadSessions::default();
        let c1 = PgClusterId::SystemIdentifier("7123456789012345678".into());
        let c2 = PgClusterId::SystemIdentifier("9876543210987654321".into());
        let id_parent = mk_id(c1.clone(), 16384, 24576, &[24576, 24578]);
        let id_child = mk_id(c1.clone(), 16384, 24578, &[24578]);
        let id_sibling = mk_id(c1.clone(), 16384, 24579, &[24579]);
        let id_other_cluster = mk_id(c2, 16384, 24576, &[24576, 24578]);
        let id_unknown = mk_id(PgClusterId::Unknown, 16384, 24578, &[24578]);

        sessions.record_source_identity(DbSourceIdentity::Postgres(id_parent.clone()), 0, "dst")?;
        sessions.record_source_identity(DbSourceIdentity::Postgres(id_parent.clone()), 0, "dst")?;
        sessions.record_source_identity(DbSourceIdentity::Postgres(id_sibling), 1, "dst_p2")?;
        sessions.record_source_identity(
            DbSourceIdentity::Postgres(id_other_cluster),
            2,
            "other.dst",
        )?;
        let Err(err_same) =
            sessions.record_source_identity(DbSourceIdentity::Postgres(id_parent), 3, "public.dst")
        else {
            return Err("aliased PostgreSQL source must fail".into());
        };
        assert!(
            err_same.contains("alias the same PostgreSQL table"),
            "err={err_same}"
        );
        let Err(err_part) =
            sessions.record_source_identity(DbSourceIdentity::Postgres(id_child), 4, "dst_p")
        else {
            return Err("parent + partition overlap must fail".into());
        };
        assert!(
            err_part.contains("alias the same PostgreSQL table"),
            "err={err_part}"
        );
        let Err(err_unk) = sessions.record_source_identity(
            DbSourceIdentity::Postgres(id_unknown),
            5,
            "ambig.dst_p",
        ) else {
            return Err("unknown-cluster overlapping OIDs must fail conservatively".into());
        };
        assert!(
            err_unk.contains("alias the same PostgreSQL table"),
            "err={err_unk}"
        );
        Ok(())
    }
}
