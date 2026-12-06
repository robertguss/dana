#![forbid(unsafe_code)]
use super::{Diagnostic, privacy::CheckedProgram};
use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{
        Adapter, Destination, Grant, Target,
        check::{check as ir_check, https_keys},
        integrity::job_outcome,
    },
};
use std::collections::BTreeSet;

pub fn check_and_finalize(
    checked: &mut CheckedProgram,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<(), Diagnostic> {
    let p = &checked.program;
    let ctx = &checked.context;

    for (idx, s) in p.1.iter().enumerate() {
        let span = checked.meta.source_spans.get(idx).copied();
        match &s.1.0 {
            Adapter::Https(host, path, cred, _, _) => {
                if https_keys(ctx, &s.1.0, &s.1.1.4).is_err() {
                    let msg = match cred {
                        Some(c) => format!(
                            "missing or insufficient allow https grant for \"{host}\" \"{path}\" with credential \"{c}\""
                        ),
                        None => format!(
                            "missing or insufficient allow https grant for \"{host}\" \"{path}\" none"
                        ),
                    };
                    return Err(Diagnostic::new("E0203", span, msg));
                }
            }
            Adapter::File(path) => {
                let target = Target::File(path.clone());
                let needed = s.1.1.all();
                let ok = ctx
                    .3
                    .iter()
                    .any(|g| matches!(g, Grant::AllowRead(t, tags) if *t == target && needed.within(tags)));
                if !ok {
                    return Err(Diagnostic::new(
                        "E0203",
                        span,
                        format!("missing or insufficient allow read grant for file \"{path}\""),
                    ));
                }
            }
            Adapter::Db(conn, table) => {
                let target = Target::Db(conn.clone(), table.clone());
                let needed = s.1.1.all();
                let ok = ctx
                    .3
                    .iter()
                    .any(|g| matches!(g, Grant::AllowRead(t, tags) if *t == target && needed.within(tags)));
                if !ok {
                    return Err(Diagnostic::new(
                        "E0203",
                        span,
                        format!(
                            "missing or insufficient allow read grant for db {conn} \"{table}\""
                        ),
                    ));
                }
            }
        }
    }

    let outcome = job_outcome(p);
    for (idx, s) in p.3.iter().enumerate() {
        let span = checked.meta.sink_spans.get(idx).copied();
        let l = s.1.1.all().join(&outcome);
        let (target, private) = match &s.1.0 {
            Destination::Stdout => continue,
            Destination::File(path, priv_flag, _) => (Target::File(path.clone()), *priv_flag),
            Destination::DbUpsert(conn, table, keys) => {
                check_db_upsert_lock(conn, table, keys, &s.1.1, lock, span)?;
                (Target::Db(conn.clone(), table.clone()), true)
            }
        };

        let write_ok = ctx
            .3
            .iter()
            .any(|g| matches!(g, Grant::AllowWrite(t, tags) if *t == target && l.within(tags)));
        if !write_ok {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "missing or insufficient allow write grant for sink '{}'",
                    s.0
                ),
            ));
        }
        if !l.0.is_empty() || !ctx.4.is_empty() {
            let export_ok = private
                && ctx.2
                && ctx.3.iter().any(
                    |g| matches!(g, Grant::AllowExport(t, tags) if *t == target && l.within(tags)),
                );
            if !export_ok {
                return Err(Diagnostic::new(
                    "E0203",
                    span,
                    format!(
                        "missing allow export grant or private: true for protected sink '{}'",
                        s.0
                    ),
                ));
            }
        }
    }

    let _ = policy;
    ir_check(&checked.program, Some(&checked.context)).map_err(|code| {
        Diagnostic::new(
            "E0203",
            None,
            format!(
                "Core IR verification rejected program ({})",
                crate::ir::Wire::render(&code)
            ),
        )
    })?;
    Ok(())
}

fn check_db_upsert_lock(
    conn: &str,
    table: &str,
    keys: &[String],
    input: &crate::ir::TableTy,
    lock: Option<&SchemaLock>,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let Some(lock) = lock else {
        return Err(Diagnostic::new(
            "E0203",
            span,
            "schema.lock is required for db_upsert destination",
        ));
    };
    let Some(dest_lock) = lock.lookup_db(conn, table) else {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!("db_upsert destination {conn}.\"{table}\" is missing from schema.lock"),
        ));
    };

    let key_set: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
    let key_match = dest_lock
        .keys
        .iter()
        .any(|lk| lk.len() == key_set.len() && lk.iter().all(|c| key_set.contains(c.as_str())));
    if !key_match {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert keys do not match a unique key of {conn}.\"{table}\" in schema.lock"
            ),
        ));
    }

    if !input.1.within(&dest_lock.row) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input membership tags exceed {conn}.\"{table}\" row floor in schema.lock"
            ),
        ));
    }

    let mut order_floor = dest_lock.order.clone();
    let ordering = dest_lock
        .keys
        .first()
        .cloned()
        .unwrap_or_else(|| dest_lock.columns.iter().map(|c| c.name.clone()).collect());
    for col_name in ordering {
        if let Some(c) = dest_lock.col(&col_name) {
            order_floor.extend(c.tags.iter().cloned());
        }
    }
    if !input.2.within(&order_floor) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input order tags exceed {conn}.\"{table}\" order floor in schema.lock"
            ),
        ));
    }

    for f in &input.0 {
        let Some(col_lock) = dest_lock.col(&f.0) else {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "db_upsert column '{}' does not exist in {conn}.\"{table}\" lock",
                    f.0
                ),
            ));
        };
        if f.1.0 != col_lock.base || (f.1.1 && !col_lock.nullable) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "db_upsert column '{}' type/nullability is incompatible with schema.lock",
                    f.0
                ),
            ));
        }
        if !f.2.within(&col_lock.tags) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "db_upsert column '{}' confidentiality tags exceed destination lock floor (cannot relabel)",
                    f.0
                ),
            ));
        }
        if f.2.1 > col_lock.effective_trust() {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "db_upsert column '{}' cannot write untrusted values into trusted locked column",
                    f.0
                ),
            ));
        }
    }

    for col_lock in &dest_lock.columns {
        if !col_lock.nullable && input.field(&col_lock.name).is_err() {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "db_upsert is missing required column '{}' of {conn}.\"{table}\"",
                    col_lock.name
                ),
            ));
        }
    }
    Ok(())
}
