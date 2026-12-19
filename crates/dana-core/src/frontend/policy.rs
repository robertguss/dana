#![forbid(unsafe_code)]
use super::{
    Diagnostic,
    privacy::{CheckedProgram, plan_diagnostic},
};
use crate::{
    discover::catalog::entry_tags_within_grant,
    host::lock::{DbEngine, EntryLock, SchemaLock},
    ir::{
        Adapter, Base, Context, Destination, Grant, Label, Program, Risk, Target, Trust, Wire,
        check::{CheckErr, NodeId},
        hex,
        integrity::{delimited, sink_residual_outcome},
        release::is_certified_person_id,
    },
};
use std::collections::BTreeSet;

fn check_sink_uniqueness_and_visibility(
    checked: &CheckedProgram,
    lock: Option<&SchemaLock>,
) -> Result<(), Diagnostic> {
    let p = &checked.program;
    let source_files: BTreeSet<&str> = p
        .sources
        .iter()
        .filter_map(|s| match &s.ty.0 {
            Adapter::File(path, _) => Some(path.as_str()),
            _ => None,
        })
        .collect();
    let mut seen_sink_targets: BTreeSet<Target> = BTreeSet::new();

    for (idx, s) in p.sinks.iter().enumerate() {
        let span = checked.meta.sink_spans.get(idx).copied();
        let dest_span = checked
            .meta
            .sink_dest_spans
            .get(idx)
            .or_else(|| checked.meta.sink_spans.get(idx))
            .copied();
        match &s.ty.0 {
            Destination::Stdout => continue,
            Destination::File(path, ..) => {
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
                if let Some(lk) = lock
                    && let Some(dest_lock) = lk
                        .lookup_file_checked(path)
                        .map_err(|msg| Diagnostic::new("E0203", dest_span, msg))?
                    && !dest_lock_visible_to_grants(&checked.context, &tgt, dest_lock)
                {
                    return Err(Diagnostic::new(
                        "E0203",
                        dest_span,
                        format!(
                            "missing or insufficient allow write grant for sink '{}'",
                            s.name
                        ),
                    ));
                }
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
                if let Some(dest_lock) = lock.and_then(|lk| lk.lookup_db(conn, table))
                    && !dest_lock_visible_to_grants(&checked.context, &tgt, dest_lock)
                {
                    return Err(Diagnostic::new(
                        "E0203",
                        dest_span,
                        format!(
                            "missing or insufficient allow write grant for sink '{}'",
                            s.name
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn verify_sinks_against_locks(
    checked: &CheckedProgram,
    lock: Option<&SchemaLock>,
    conflict: &Label,
    job_ctrl: Trust,
) -> Result<(), Diagnostic> {
    let p = &checked.program;
    for (idx, s) in p.sinks.iter().enumerate() {
        let span = checked.meta.sink_spans.get(idx).copied();
        let dest_span = checked
            .meta
            .sink_dest_spans
            .get(idx)
            .or_else(|| checked.meta.sink_spans.get(idx))
            .copied();
        let outcome = sink_residual_outcome(p, Some(&checked.context), s.plan).join(conflict);
        match &s.ty.0 {
            Destination::DbUpsert(conn, table, _) => {
                if !conflict.tags.is_empty() {
                    let target = Target::Db(conn.clone(), table.clone());
                    check_conflict_sink_grants(
                        &checked.context,
                        s,
                        &target,
                        true,
                        &outcome,
                        dest_span,
                    )?;
                }
                check_db_upsert_lock(p, s, &outcome, job_ctrl, lock, span)?;
            }
            Destination::File(path, private, sanitize) => {
                if !conflict.tags.is_empty() {
                    let target = Target::File(path.clone());
                    check_conflict_sink_grants(
                        &checked.context,
                        s,
                        &target,
                        *private,
                        &outcome,
                        dest_span,
                    )?;
                }
                if delimited(path)
                    && !*sanitize
                    && job_ctrl == Trust::Untrusted
                    && s.ty.1.fields.iter().any(|f| f.ty.base == Base::Text)
                {
                    return Err(Diagnostic::new(
                        "E0202",
                        dest_span,
                        format!(
                            "unsanitized delimited sink '{path}' depends on untrusted control flow or unvalidated failures"
                        ),
                    )
                    .with_hint("add sanitize_formulas: true on the delimited file sink"));
                }
                if let Some(lk) = lock
                    && let Some(dest_lock) = lk
                        .lookup_file_checked(path)
                        .map_err(|msg| Diagnostic::new("E0203", dest_span, msg))?
                {
                    check_locked_file_sink(p, s, path, &outcome, job_ctrl, dest_lock, span)?;
                }
            }
            Destination::Stdout => {}
        }
    }
    Ok(())
}

pub fn verify_destination_locks(
    checked: &CheckedProgram,
    lock: Option<&SchemaLock>,
) -> Result<(), Diagnostic> {
    check_sink_uniqueness_and_visibility(checked, lock)?;
    let p = &checked.program;
    let conflict = upsert_conflict_outcome(p, lock);
    let job_ctrl = if crate::ir::integrity::control_trusted(p) && conflict.trust == Trust::Trusted {
        Trust::Trusted
    } else {
        Trust::Untrusted
    };
    if !conflict.tags.is_empty() && !checked.context.export_enabled {
        return Err(Diagnostic::new(
            "E0203",
            None,
            "export denied: regulated job requires --allow-export",
        ));
    }
    verify_sinks_against_locks(checked, lock, &conflict, job_ctrl)
}

fn check_conflict_sink_grants(
    ctx: &Context,
    sink: &crate::ir::Sink,
    target: &Target,
    private: bool,
    outcome: &Label,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let l = sink.ty.1.all().join(outcome);
    if !l.within(&sink.ty.2) {
        return Err(Diagnostic::new(
            "E0201",
            span,
            format!("sink '{}' output tags exceed its allows list", sink.name),
        ));
    }
    if !l.tags.is_empty() && !private {
        let path = match target {
            Target::File(p) => p.as_str(),
            Target::Db(_, t) => t.as_str(),
        };
        return Err(Diagnostic::new(
            "E0201",
            span,
            format!("protected file sink '{path}' requires private: true"),
        ));
    }
    if !ctx
        .grants
        .iter()
        .any(|g| matches!(g, Grant::AllowWrite(x, tags) if x == target && l.within(tags)))
    {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "missing or insufficient allow write grant for sink '{}'",
                sink.name
            ),
        ));
    }
    if !ctx
        .grants
        .iter()
        .any(|g| matches!(g, Grant::AllowExport(x, tags) if x == target && l.within(tags)))
    {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!("missing allow export grant for sink '{}'", sink.name),
        ));
    }
    Ok(())
}

#[must_use]
pub fn upsert_conflict_outcome(program: &Program, lock: Option<&SchemaLock>) -> Label {
    let mut out = Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    };
    let Some(lock) = lock else {
        return out;
    };
    for sink in &program.sinks {
        let Destination::DbUpsert(conn, table, keys) = &sink.ty.0 else {
            continue;
        };
        let Some(dest_lock) = lock.lookup_db(conn, table) else {
            continue;
        };
        let upsert_key: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
        let mut has_secondary = false;
        for lk in &dest_lock.keys {
            let is_upsert_key =
                lk.len() == upsert_key.len() && lk.iter().all(|c| upsert_key.contains(c.as_str()));
            if !is_upsert_key {
                has_secondary = true;
            }
            for col in lk {
                let col_lock = dest_lock.col(col);
                if sink
                    .ty
                    .1
                    .field(col)
                    .is_ok_and(|f| f.label.trust == Trust::Untrusted)
                    || col_lock.is_none_or(|c| c.effective_trust() == Trust::Untrusted)
                {
                    out.trust = Trust::Untrusted;
                }
                if !is_upsert_key {
                    if let Some(c) = col_lock {
                        out = out.join(&Label {
                            tags: c.tags.clone(),
                            trust: c.effective_trust(),
                        });
                    }
                    if let Ok(f) = sink.ty.1.field(col) {
                        out = out.join(&f.label);
                    }
                }
            }
        }
        if has_secondary {
            out = out.join(&Label {
                tags: dest_lock.row.clone(),
                trust: dest_lock.row_trust,
            });
        }
    }
    out
}

fn dest_lock_visible_to_grants(ctx: &Context, target: &Target, dest_lock: &EntryLock) -> bool {
    ctx.grants.iter().any(|g| match g {
        Grant::AllowWrite(t, tags) | Grant::AllowRead(t, tags) if t == target => {
            let allowed: BTreeSet<String> = tags.iter().cloned().collect();
            entry_tags_within_grant(dest_lock, &allowed)
        }
        _ => false,
    })
}

fn core_reject_diag(err: &CheckErr, span: Option<super::Span>) -> Diagnostic {
    Diagnostic::new(
        "E0203",
        span,
        format!(
            "Core IR verification rejected program ({})",
            err.clone().code().render()
        ),
    )
}

fn sink_check_diagnostic(checked: &CheckedProgram, i: usize, err: CheckErr) -> Diagnostic {
    let sink = &checked.program.sinks[i];
    let meta = &checked.meta;
    let span = meta
        .sink_dest_spans
        .get(i)
        .or_else(|| meta.sink_spans.get(i))
        .copied();
    match (err.clone(), &sink.ty.0) {
        (CheckErr::FormulaFormat, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("sanitize_formulas: true is only valid on delimited CSV/TSV files, got '{path}'"),
        ),
        (CheckErr::UntrustedText, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("unsanitized delimited sink '{path}' cannot write untrusted Text values"),
        )
        .with_hint("set sanitize_formulas: true on the sink or discharge scalar tokens with validate_token(...)"),
        (CheckErr::UntrustedControl, Destination::File(path, ..)) => Diagnostic::new(
            "E0202",
            span,
            format!("unsanitized delimited sink '{path}' depends on untrusted control flow or unvalidated failures"),
        )
        .with_hint("add sanitize_formulas: true on the delimited file sink"),
        (CheckErr::PrivateRequired, Destination::File(path, ..)) => Diagnostic::new(
            "E0201",
            span,
            format!("protected file sink '{path}' requires private: true"),
        ),
        (CheckErr::SinkAllows, _) => Diagnostic::new(
            "E0201",
            span,
            format!("sink '{}' output tags exceed its allows list", sink.name),
        )
        .with_hint(format!("current plan digest is {}", hex(&checked.digest))),
        (CheckErr::WriteDenied, _) => Diagnostic::new(
            "E0203",
            span,
            format!("missing or insufficient allow write grant for sink '{}'", sink.name),
        ),
        (CheckErr::ExportDenied, _) => {
            if !checked.context.export_enabled {
                Diagnostic::new(
                    "E0203",
                    span,
                    "export denied: regulated job requires --allow-export",
                )
            } else {
                Diagnostic::new(
                    "E0203",
                    span,
                    format!("missing allow export grant for sink '{}'", sink.name),
                )
            }
        }
        (CheckErr::UpsertGrain, Destination::DbUpsert(conn, table, keys)) => {
            let key_str = keys
                .iter()
                .map(|k| format!(".{k}"))
                .collect::<Vec<_>>()
                .join(", ");
            Diagnostic::new(
                "E0204",
                meta.sink_spans.get(i).copied(),
                format!("db_upsert into {conn}.\"{table}\" requires input grain covering key({key_str})"),
            )
            .with_hint(format!(
                "ensure upstream keys survive or apply dedupe_by({key_str}) before db_upsert"
            ))
        }
        _ => core_reject_diag(&err, span),
    }
}

pub(super) fn check_diagnostic(
    checked: &CheckedProgram,
    node: NodeId,
    err: CheckErr,
) -> Diagnostic {
    let p = &checked.program;
    let meta = &checked.meta;
    match node {
        NodeId::Program => core_reject_diag(&err, None),
        NodeId::Source(i) => {
            let span = meta.source_spans.get(i).copied();
            let source = &p.sources[i];
            match err {
                CheckErr::ReadDenied => {
                    let target = match &source.ty.0 {
                        Adapter::File(path, _) => format!("file \"{path}\""),
                        Adapter::Db(conn, table) => format!("db {conn} \"{table}\""),
                    };
                    Diagnostic::new(
                        "E0203",
                        span,
                        format!("missing or insufficient allow read grant for {target}"),
                    )
                }
                CheckErr::UndeclaredSourceTag(ref tag) => Diagnostic::new(
                    "E0203",
                    span,
                    format!(
                        "source '{}' carries schema.lock tag '{tag}' not declared in program",
                        source.name
                    ),
                )
                .with_hint(format!("declare 'tag {tag}' at top level")),
                _ => core_reject_diag(&err, span),
            }
        }
        NodeId::Plan(i) => {
            let consumers: BTreeSet<String> = p
                .sinks
                .iter()
                .filter(|s| crate::ir::fixtures::plan_ancestors(p, s.plan).contains(&i))
                .map(|s| s.name.clone())
                .collect();
            plan_diagnostic(
                &p.plans[i].1,
                i,
                &consumers,
                meta.plan_spans.get(i).copied(),
                &checked.context,
                &hex(&checked.digest),
                &err,
            )
        }
        NodeId::Test(i) => Diagnostic::new(
            "E0301",
            meta.test_spans.get(i).copied(),
            "invalid offline fixture bindings or assertions",
        ),
        NodeId::Sink(i) => sink_check_diagnostic(checked, i, err),
    }
}

fn check_db_upsert_floors(
    conn: &str,
    table: &str,
    input: &crate::ir::TableTy,
    outcome: &Label,
    ctrl: Trust,
    dest_lock: &EntryLock,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    if !input.membership.join(outcome).within(&dest_lock.row) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input/outcome membership tags exceed {conn}.\"{table}\" row floor in schema.lock"
            ),
        ));
    }
    if input.membership.trust.max(ctrl) > dest_lock.row_trust {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert cannot write untrusted membership or control flow into trusted {conn}.\"{table}\" row floor in schema.lock"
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
    if !input.order.join(outcome).within(&order_floor) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert input order tags exceed {conn}.\"{table}\" order floor in schema.lock"
            ),
        ));
    }
    if input.order.trust.max(ctrl) > dest_lock.order_trust {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "db_upsert cannot write untrusted order or control flow into trusted {conn}.\"{table}\" order floor in schema.lock"
            ),
        ));
    }
    Ok(())
}

fn check_db_upsert_lock(
    program: &Program,
    sink: &crate::ir::Sink,
    outcome: &Label,
    ctrl: Trust,
    lock: Option<&SchemaLock>,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let Destination::DbUpsert(conn, table, keys) = &sink.ty.0 else {
        return Ok(());
    };
    let input = &sink.ty.1;
    let plan_idx = sink.plan;
    let Some(lock) = lock else {
        return Err(Diagnostic::new(
            "E0203",
            span,
            "schema.lock is required for db_upsert destination",
        ));
    };
    let Some(db_section) = lock.databases.get(conn) else {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!("db_upsert destination {conn}.\"{table}\" is missing from schema.lock"),
        ));
    };
    let Some(dest_lock) = db_section.tables.get(table) else {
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

    check_db_upsert_floors(conn, table, input, outcome, ctrl, dest_lock, span)?;

    if db_section.engine == DbEngine::Postgres {
        for f in &input.fields {
            if let Some(col_lock) = dest_lock.col(&f.name)
                && col_lock.native_type.narrows_postgres_write()
            {
                return Err(Diagnostic::new(
                    "E0203",
                    span,
                    format!(
                        "PostgreSQL db_upsert target '{conn}.\"{table}\".{}' cannot store the full Dana value domain",
                        f.name
                    ),
                ));
            }
        }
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
    ctrl: Trust,
    dest_lock: &EntryLock,
    span: Option<super::Span>,
) -> Result<(), Diagnostic> {
    let input = &sink.ty.1;
    let plan_idx = sink.plan;
    if !input.membership.join(outcome).within(&dest_lock.row) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "file sink '{path}' membership/outcome tags exceed locked file floor (cannot relabel)"
            ),
        ));
    }
    if input.membership.trust.max(ctrl) > dest_lock.row_trust {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "file sink '{path}' cannot write untrusted membership or control flow into trusted locked row floor"
            ),
        ));
    }
    if !input.order.join(outcome).within(&dest_lock.order) {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!("file sink '{path}' order tags exceed locked file floor (cannot relabel)"),
        ));
    }
    if input.order.trust.max(ctrl) > dest_lock.order_trust {
        return Err(Diagnostic::new(
            "E0203",
            span,
            format!(
                "file sink '{path}' cannot write untrusted order or control flow into trusted locked order floor"
            ),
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
    for f in &input.fields {
        let Some(col_lock) = dest_lock.col(&f.name) else {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' does not exist in {target_desc} lock",
                    f.name
                ),
            ));
        };
        if f.ty.base != col_lock.base || (f.ty.nullable && !col_lock.nullable) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' type/nullability is incompatible with schema.lock",
                    f.name
                ),
            ));
        }
        if !f.label.within(&col_lock.tags) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' confidentiality tags exceed destination lock floor (cannot relabel)",
                    f.name
                ),
            ));
        }
        if f.label.trust > col_lock.effective_trust() {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' cannot write untrusted values into trusted locked column",
                    f.name
                ),
            ));
        }
        if col_lock.person_id && !is_certified_person_id(program, plan_idx, &f.name) {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' is marked person_id in schema.lock but input is not a certified person_id",
                    f.name
                ),
            ));
        }
        let is_unique_dest_key = f.grain.risk == Risk::FannedOut
            && dest_lock
                .keys
                .iter()
                .any(|k| k.len() == 1 && k[0] == f.name && input.grain.covers(k));
        if !col_lock.non_additive && f.grain.risk != Risk::Current && !is_unique_dest_key {
            return Err(Diagnostic::new(
                "E0203",
                span,
                format!(
                    "persisted column '{}' cannot write non-current measure into additive locked column",
                    f.name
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
