#![forbid(unsafe_code)]
use super::{read_denied_diag, sort_wire_set, source_target_and_label};
use crate::{
    discover::catalog::entry_tags_within_grant,
    frontend::{Diagnostic, Span, ast::*},
    host::{lock::EntryLock, policy::Policy},
    ir::{
        Adapter, Base, ColGrain, Column, ExtraColumns, Field, Gen, Grain, Label, Risk, ScalarTy,
        Source, SourceTy, TableTy, Trust,
    },
};
use std::collections::BTreeSet;

fn build_source_columns(
    schema: &SchemaDecl,
    lock: &EntryLock,
    is_db: bool,
) -> Result<Vec<Column>, Diagnostic> {
    let mut columns = Vec::with_capacity(schema.fields.len());
    for f in &schema.fields {
        let raw = f.alias.as_deref().unwrap_or(&f.name.name).to_owned();
        let Some(col_lock) = lock.col(&raw) else {
            return Err(Diagnostic::new(
                "E0203",
                Some(f.span),
                format!(
                    "column '{}' (raw '{}') is not declared in schema.lock",
                    f.name.name, raw
                ),
            ));
        };
        if f.ty.base != col_lock.base
            || (is_db && f.ty.nullable != col_lock.nullable)
            || (!is_db && f.ty.nullable && !col_lock.nullable)
        {
            return Err(Diagnostic::new(
                "E0203",
                Some(f.span),
                format!(
                    "column '{}' type {:?}{} is incompatible with schema.lock",
                    f.name.name,
                    f.ty.base,
                    if f.ty.nullable { "?" } else { "" }
                ),
            ));
        }
        let mut tags: BTreeSet<String> = col_lock.tags.iter().cloned().collect();
        let mut trust = col_lock.effective_trust();
        for lbl in &f.labels {
            if lbl.name == "untrusted" {
                trust = Trust::Untrusted;
            } else {
                tags.insert(lbl.name.clone());
            }
        }
        let risk = if col_lock.non_additive {
            Risk::NonAdditive
        } else {
            Risk::Current
        };
        let mut tag_vec: Vec<String> = tags.into_iter().collect();
        sort_wire_set(&mut tag_vec);
        columns.push(Column {
            name: f.name.name.clone(),
            raw,
            ty: f.ty,
            label: Label {
                tags: tag_vec,
                trust,
            },
            risk,
            person: col_lock.person_id,
            predicate: None,
        });
    }
    Ok(columns)
}

fn resolve_source_keys(
    schema: &SchemaDecl,
    lock: &EntryLock,
    columns: &[Column],
    is_db: bool,
) -> Result<Vec<Vec<String>>, Diagnostic> {
    let mut locked_logical_keys: Vec<Vec<String>> = Vec::with_capacity(lock.keys.len());
    for lk in &lock.keys {
        let mut tuple = Vec::with_capacity(lk.len());
        let mut all_valid = true;
        for raw in lk {
            if let Some(c) = columns.iter().find(|c| c.raw == *raw && !c.ty.nullable) {
                tuple.push(c.name.clone());
            } else {
                all_valid = false;
                break;
            }
        }
        if all_valid && !tuple.is_empty() {
            sort_wire_set(&mut tuple);
            if !locked_logical_keys.contains(&tuple) {
                locked_logical_keys.push(tuple);
            }
        }
    }
    let schema_keys: Vec<Vec<String>> = schema
        .keys
        .iter()
        .map(|(k, _)| {
            let mut tuple: Vec<String> = k.iter().map(|i| i.name.clone()).collect();
            sort_wire_set(&mut tuple);
            tuple
        })
        .collect();
    if is_db {
        for (k, sp) in &schema.keys {
            let k_raws: BTreeSet<&str> = k
                .iter()
                .filter_map(|ident| {
                    columns
                        .iter()
                        .find(|c| c.name == ident.name)
                        .map(|c| c.raw.as_str())
                })
                .collect();
            let covered = lock
                .keys
                .iter()
                .any(|lk| lk.iter().all(|x| k_raws.contains(x.as_str())));
            if !covered {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*sp),
                    "database schema key is not certified by schema.lock",
                ));
            }
        }
    }
    let (first, second) = if is_db {
        (&locked_logical_keys, &schema_keys)
    } else {
        (&schema_keys, &locked_logical_keys)
    };
    let mut keys = Vec::new();
    for k in first.iter().chain(second.iter()) {
        if !keys.contains(k) {
            keys.push(k.clone());
        }
    }
    Ok(keys)
}

fn build_source_ok_ty(
    fields: Vec<Field>,
    keys: &[Vec<String>],
    grain: Grain,
    lock: &EntryLock,
    is_db: bool,
    span: Span,
) -> Result<TableTy, Diagnostic> {
    let mut row_tags = lock.row.clone();
    sort_wire_set(&mut row_tags);
    let mut order_tags = lock.order.clone();
    sort_wire_set(&mut order_tags);
    let row_floor = Label {
        tags: row_tags,
        trust: lock.row_trust,
    };
    let order_floor = Label {
        tags: order_tags,
        trust: lock.order_trust,
    };
    let empty_lbl = Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    };
    if is_db {
        let mut t = TableTy {
            fields,
            membership: row_floor,
            order: order_floor.clone(),
            grain,
            outcome: empty_lbl,
        };
        let ordering = keys.first().cloned().unwrap_or_else(|| t.names());
        let order_cols = t
            .labels(&ordering)
            .map_err(|_| Diagnostic::new("E0101", Some(span), "invalid key column"))?;
        t.order = order_floor.join(&order_cols);
        t.outcome = t.all();
        return Ok(t);
    }
    let mut all_cols = fields
        .iter()
        .fold(empty_lbl.clone(), |acc, f| acc.join(&f.label));
    for c in &lock.columns {
        let mut tags = c.tags.clone();
        sort_wire_set(&mut tags);
        all_cols = all_cols.join(&Label {
            tags,
            trust: c.effective_trust(),
        });
    }
    let mut t = TableTy {
        fields,
        membership: row_floor.join(&all_cols),
        order: order_floor.join(&all_cols),
        grain,
        outcome: empty_lbl,
    };
    t.outcome = t.all();
    Ok(t)
}

fn build_source_bad_ty(ok_ty: &TableTy) -> TableTy {
    let a = ok_ty.all();
    let q_fields = ["line", "column", "error_kind"]
        .into_iter()
        .map(|n| Field {
            name: n.into(),
            ty: ScalarTy {
                base: if n == "line" { Base::Int } else { Base::Text },
                nullable: false,
            },
            label: a.clone(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: Vec::new(),
            },
            generation: Gen::Raw,
        })
        .collect();
    TableTy {
        fields: q_fields,
        membership: ok_ty.membership.clone(),
        order: ok_ty.order.clone(),
        grain: Grain {
            keys: vec![vec!["line".into()]],
            singleton: false,
        },
        outcome: ok_ty.outcome.clone(),
    }
}

pub(in crate::frontend::lower) fn build_source(
    s: &SourceDecl,
    schema: &SchemaDecl,
    lock: &EntryLock,
    policy: &Policy,
) -> Result<Source, Diagnostic> {
    let (target, label) = source_target_and_label(s);
    if !policy
        .resolve_read_tags(&target)
        .map_err(|msg| Diagnostic::new("E0203", Some(s.span), msg))?
        .is_some_and(|grant_tags| entry_tags_within_grant(lock, &grant_tags))
    {
        return Err(read_denied_diag(s.span, &label));
    }
    if schema.fields.is_empty() {
        return Err(Diagnostic::new(
            "E0203",
            Some(s.span),
            format!(
                "schema '{}' must declare at least one column",
                schema.name.name
            ),
        ));
    }
    let is_db = matches!(s.input, InputSpec::Db { .. });
    let columns = build_source_columns(schema, lock, is_db)?;
    let keys = resolve_source_keys(schema, lock, &columns, is_db)?;
    let mut grain = Grain {
        keys: keys.clone(),
        singleton: false,
    };
    grain.normalize();
    let fields: Vec<Field> = columns
        .iter()
        .map(|c| Field {
            name: c.name.clone(),
            ty: c.ty,
            label: c.label.clone(),
            grain: ColGrain {
                risk: c.risk,
                origins: Vec::new(),
            },
            generation: Gen::Raw,
        })
        .collect();
    let ok_ty = build_source_ok_ty(fields, &keys, grain, lock, is_db, s.span)?;
    let bad_ty = (!is_db).then(|| build_source_bad_ty(&ok_ty));
    let adapter = match &s.input {
        InputSpec::Db { conn, table, .. } => Adapter::Db(conn.name.clone(), table.clone()),
        InputSpec::File {
            path,
            extra_columns,
            ..
        } => Adapter::File(
            path.concrete().unwrap_or("").to_owned(),
            extra_columns.unwrap_or(ExtraColumns::Reject),
        ),
    };
    Ok(Source {
        name: s.name.name.clone(),
        ty: SourceTy(adapter, ok_ty, bad_ty),
        columns,
        keys,
    })
}
