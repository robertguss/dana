#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    privacy::{CheckedProgram, is_certified_person_id},
};
use crate::{
    host::{
        lock::{EntryLock, SchemaLock},
        policy::Policy,
    },
    ir::{
        Adapter, Destination, Grant, Label, Program, Risk, Target,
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

    let source_files: BTreeSet<&str> =
        p.1.iter()
            .filter_map(|s| match &s.1.0 {
                Adapter::File(path) => Some(path.as_str()),
                _ => None,
            })
            .collect();
    let mut seen_sink_targets: BTreeSet<Target> = BTreeSet::new();

    let outcome = job_outcome(p);
    for (idx, s) in p.3.iter().enumerate() {
        let span = checked.meta.sink_spans.get(idx).copied();
        let l = s.1.1.all().join(&outcome);
        let (target, private) = match &s.1.0 {
            Destination::Stdout => continue,
            Destination::File(path, priv_flag, _) => {
                if source_files.contains(path.as_str()) {
                    return Err(Diagnostic::new(
                        "E0203",
                        span,
                        format!(
                            "file sink '{path}' overlaps declared file source (cannot overwrite or alias input)"
                        ),
                    ));
                }
                let tgt = Target::File(path.clone());
                if !seen_sink_targets.insert(tgt.clone()) {
                    return Err(Diagnostic::new(
                        "E0203",
                        span,
                        format!("duplicate file sink destination '{path}'"),
                    ));
                }
                (tgt, *priv_flag)
            }
            Destination::DbUpsert(conn, table, _) => {
                let tgt = Target::Db(conn.clone(), table.clone());
                if !seen_sink_targets.insert(tgt.clone()) {
                    return Err(Diagnostic::new(
                        "E0203",
                        span,
                        format!("duplicate db_upsert destination {conn}.\"{table}\""),
                    ));
                }
                (tgt, true)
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

        match &s.1.0 {
            Destination::DbUpsert(..) => {
                check_db_upsert_lock(p, s, &outcome, lock, span)?;
            }
            Destination::File(path, _, _) => {
                if let Some(lk) = lock
                    && let Some(dest_lock) = lk.lookup_file(path)
                {
                    check_locked_file_sink(p, s, path, &outcome, dest_lock, span)?;
                }
            }
            Destination::Stdout => {}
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
    program: &Program,
    sink: &crate::ir::Sink,
    outcome: &Label,
    lock: Option<&SchemaLock>,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let Destination::DbUpsert(conn, table, keys) = &sink.1.0 else {
        return Ok(());
    };
    let input = &sink.1.1;
    let plan_idx = sink.2;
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

    if !input.1.join(outcome).within(&dest_lock.row) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input/outcome membership tags exceed {conn}.\"{table}\" row floor in schema.lock"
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
    if !input.2.join(outcome).within(&order_floor) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input order tags exceed {conn}.\"{table}\" order floor in schema.lock"
            ),
        ));
    }

    check_persisted_columns(
        program,
        plan_idx,
        &format!("{conn}.\"{table}\""),
        input,
        dest_lock,
        span,
    )
}

fn check_locked_file_sink(
    program: &Program,
    sink: &crate::ir::Sink,
    path: &str,
    outcome: &Label,
    dest_lock: &EntryLock,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let input = &sink.1.1;
    let plan_idx = sink.2;
    let mut all_lock_row = dest_lock.row.clone();
    let mut all_lock_order = dest_lock.order.clone();
    for c in &dest_lock.columns {
        all_lock_row.extend(c.tags.iter().cloned());
        all_lock_order.extend(c.tags.iter().cloned());
    }
    if !input.1.join(outcome).within(&all_lock_row) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "file sink '{path}' membership/outcome tags exceed locked file floor (cannot relabel)"
            ),
        ));
    }
    if !input.2.join(outcome).within(&all_lock_order) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!("file sink '{path}' order tags exceed locked file floor (cannot relabel)"),
        ));
    }
    check_persisted_columns(
        program,
        plan_idx,
        &format!("file '{path}'"),
        input,
        dest_lock,
        span,
    )
}

fn check_persisted_columns(
    program: &Program,
    plan_idx: usize,
    target_desc: &str,
    input: &crate::ir::TableTy,
    dest_lock: &EntryLock,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    for f in &input.0 {
        let Some(col_lock) = dest_lock.col(&f.0) else {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' does not exist in {target_desc} lock",
                    f.0
                ),
            ));
        };
        if f.1.0 != col_lock.base || (f.1.1 && !col_lock.nullable) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' type/nullability is incompatible with schema.lock",
                    f.0
                ),
            ));
        }
        if !f.2.within(&col_lock.tags) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' confidentiality tags exceed destination lock floor (cannot relabel)",
                    f.0
                ),
            ));
        }
        if f.2.1 > col_lock.effective_trust() {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' cannot write untrusted values into trusted locked column",
                    f.0
                ),
            ));
        }
        if col_lock.person_id && !is_certified_person_id(program, plan_idx, &f.0) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' is marked person_id in schema.lock but input is not a certified person_id",
                    f.0
                ),
            ));
        }
        if !col_lock.non_additive && f.3.0 != Risk::Current {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' cannot write non-current measure into additive locked column",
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
                    "persisted output is missing required column '{}' of {target_desc}",
                    col_lock.name
                ),
            ));
        }
    }
    Ok(())
}
