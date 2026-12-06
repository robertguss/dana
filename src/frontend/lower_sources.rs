#![forbid(unsafe_code)]
use super::{LowerState, PlanMeta};
use crate::{
    frontend::{
        Diagnostic, Span,
        ast::*,
        literal::parse_pos_usize,
        types::{ExprLowerCtx, check_expr_ty},
    },
    host::lock::{EntryLock, SchemaLock},
    ir::{
        Adapter, Arm, Base, ColGrain, Column, Field, Gen, Grain, Label, Op, Pages, Plan, Program,
        Risk, ScalarTy, Source, SourceTy, TableTy, Test, Trust,
    },
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn check_unused_schema_constraints(
    schemas: &BTreeMap<String, &SchemaDecl>,
    fns: &BTreeMap<String, &FnDecl>,
) -> Result<(), Diagnostic> {
    let empty_vars = BTreeMap::new();
    for s in schemas.values() {
        let fields: Vec<Field> = s
            .fields
            .iter()
            .map(|f| {
                Field(
                    f.name.name.clone(),
                    f.ty,
                    Label(Vec::new(), Trust::Trusted),
                    ColGrain(Risk::Current, Vec::new()),
                    Gen::Raw,
                )
            })
            .collect();
        let ctx = ExprLowerCtx {
            fields: &fields,
            vars: &empty_vars,
            fns,
        };
        for f in &s.fields {
            if let Some(cond) = &f.constraint {
                check_expr_ty(cond, ScalarTy(Base::Bool, false), &ctx)?;
            }
        }
    }
    Ok(())
}

pub(super) fn check_parameterized_templates(
    src_text: &str,
    pipelines: &BTreeMap<String, &PipelineDecl>,
    schemas: &BTreeMap<String, &SchemaDecl>,
    fns: &BTreeMap<String, &FnDecl>,
    tags: &[String],
) -> Result<(), Diagnostic> {
    for p in pipelines.values() {
        if p.params.is_empty() {
            continue;
        }
        let mut sources = Vec::new();
        let source_idx_map = BTreeMap::new();
        let mut source_schema_decls = Vec::new();
        let mut param_env = BTreeMap::new();
        let mut plans = Vec::new();
        let mut read_cache = BTreeMap::new();
        let mut plan_spans = Vec::new();

        for (i, param) in p.params.iter().enumerate() {
            let schema = schemas[&param.schema.name];
            let ir_src = build_template_source(&param.name.name, schema)?;
            let plan_ty = ir_src.1.1.clone();
            sources.push(ir_src);
            source_schema_decls.push(schema);
            plans.push(Plan(plan_ty, Op::Read(i, Arm::Ok)));
            plan_spans.push(param.span);
            read_cache.insert((i, Arm::Ok), i);
            param_env.insert(param.name.name.clone(), i);
        }

        let mut scratch = LowerState {
            src_text,
            program: Program(tags.to_vec(), sources, plans, Vec::new(), Vec::new()),
            meta: PlanMeta {
                plan_spans,
                source_spans: Vec::new(),
                sink_spans: Vec::new(),
                test_spans: Vec::new(),
                risk_causes: BTreeMap::new(),
                sink_dest_spans: Vec::new(),
            },
            schemas,
            fns,
            pipelines,
            source_idx_map: &source_idx_map,
            source_schema_decls,
            read_cache,
            decl_cache: BTreeMap::new(),
        };
        for (i, _) in p.params.iter().enumerate() {
            scratch.stamp_source_ok_origins(i, i)?;
        }
        scratch.lower_flow(&p.flow, &param_env)?;
    }
    Ok(())
}

pub(super) fn validate_test_bindings(p: &Program, t: &Test, span: Span) -> Result<(), Diagnostic> {
    let needed = crate::ir::fixtures::reachable(p, t);
    let mut sources = BTreeSet::new();
    let mut secrets = BTreeSet::new();
    for i in needed {
        match &p.2[i].1 {
            Op::Read(j, _) => {
                sources.insert(*j);
                if let Adapter::Https(_, _, Some(key), ..) = &p.1[*j].1.0 {
                    secrets.insert(key.as_str());
                }
            }
            Op::Pseudonymize(_, _, key, _) => {
                secrets.insert(key.as_str());
            }
            _ => (),
        }
    }
    for f in &t.1 {
        match f {
            crate::ir::Fake::Rows(j, _) | crate::ir::Fake::Pages(j, _) => {
                if !sources.remove(j) {
                    return Err(Diagnostic::new(
                        "E0301",
                        Some(span),
                        format!("unused fixture for unaccessed source '{}'", p.1[*j].0),
                    ));
                }
            }
            crate::ir::Fake::Secret(k, _) => {
                if !secrets.remove(k.as_str()) {
                    return Err(Diagnostic::new(
                        "E0301",
                        Some(span),
                        format!("unused fake_secret for '{k}'"),
                    ));
                }
            }
        }
    }
    if let Some(&missing_src) = sources.iter().next() {
        return Err(Diagnostic::new(
            "E0301",
            Some(span),
            format!(
                "missing test fixture for accessed source '{}'",
                p.1[missing_src].0
            ),
        ));
    }
    if let Some(&missing_sec) = secrets.iter().next() {
        return Err(Diagnostic::new(
            "E0301",
            Some(span),
            format!("missing fake_secret for '{missing_sec}'"),
        ));
    }
    Ok(())
}

pub(super) fn lock_entry_for_source<'a>(
    s: &SourceDecl,
    lock: Option<&'a SchemaLock>,
) -> Result<&'a EntryLock, Diagnostic> {
    let Some(lock) = lock else {
        return Err(Diagnostic::new(
            "E0203",
            Some(s.span),
            "missing schema.lock",
        ));
    };
    let entry = match &s.input {
        InputSpec::Db { conn, table, .. } => lock.lookup_db(&conn.name, table),
        InputSpec::File { path, .. } => lock.lookup_file(path),
        InputSpec::Https { host, path, .. } => lock.lookup_https(host, path),
    };
    entry.ok_or_else(|| {
        Diagnostic::new(
            "E0203",
            Some(s.span),
            format!(
                "source '{}' has no matching entry in schema.lock",
                s.name.name
            ),
        )
    })
}

pub(super) fn build_template_source(name: &str, schema: &SchemaDecl) -> Result<Source, Diagnostic> {
    let mut columns = Vec::new();
    for f in &schema.fields {
        let raw = f.alias.as_deref().unwrap_or(&f.name.name).to_owned();
        let mut tags = BTreeSet::new();
        let mut trust = Trust::Trusted;
        for lbl in &f.labels {
            if lbl.name == "untrusted" {
                trust = Trust::Untrusted;
            } else {
                tags.insert(lbl.name.clone());
            }
        }
        columns.push(Column(
            f.name.name.clone(),
            raw,
            f.ty,
            Label(tags.into_iter().collect(), trust),
            Risk::Current,
            false,
            None,
        ));
    }
    let keys: Vec<Vec<String>> = schema
        .keys
        .iter()
        .map(|(k, _)| k.iter().map(|i| i.name.clone()).collect())
        .collect();
    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    let fields: Vec<Field> = columns
        .iter()
        .map(|c| {
            Field(
                c.0.clone(),
                c.2,
                c.3.clone(),
                ColGrain(c.4, Vec::new()),
                Gen::Raw,
            )
        })
        .collect();
    let empty_lbl = Label(Vec::new(), Trust::Trusted);
    let mut ty = TableTy(
        fields,
        empty_lbl.clone(),
        empty_lbl.clone(),
        grain,
        empty_lbl,
    );
    ty.4 = ty.all();
    Ok(Source(
        name.to_owned(),
        SourceTy(Adapter::Db("template".into(), name.to_owned()), ty, None),
        columns,
        keys,
    ))
}

pub(super) fn build_source(
    s: &SourceDecl,
    schema: &SchemaDecl,
    lock: &EntryLock,
) -> Result<Source, Diagnostic> {
    let schema_raws: BTreeSet<&str> = schema
        .fields
        .iter()
        .map(|f| f.alias.as_deref().unwrap_or(f.name.name.as_str()))
        .collect();
    for lock_col in &lock.columns {
        if !schema_raws.contains(lock_col.name.as_str()) {
            return Err(Diagnostic::new(
                "E0203",
                Some(s.span),
                format!(
                    "schema '{}' is missing locked column '{}'",
                    schema.name.name, lock_col.name
                ),
            ));
        }
    }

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
        if f.ty.0 != col_lock.base || (f.ty.1 && !col_lock.nullable) {
            return Err(Diagnostic::new(
                "E0203",
                Some(f.span),
                format!(
                    "column '{}' type {:?}{} is incompatible with schema.lock",
                    f.name.name,
                    f.ty.0,
                    if f.ty.1 { "?" } else { "" }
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
        columns.push(Column(
            f.name.name.clone(),
            raw,
            f.ty,
            Label(tags.into_iter().collect(), trust),
            risk,
            col_lock.person_id,
            None,
        ));
    }

    let keys: Vec<Vec<String>> = schema
        .keys
        .iter()
        .map(|(k, _)| k.iter().map(|i| i.name.clone()).collect())
        .collect();
    if matches!(s.input, InputSpec::Db { .. }) {
        let raw_of = |logical: &str| -> Option<String> {
            columns.iter().find(|c| c.0 == logical).map(|c| c.1.clone())
        };
        for (k, sp) in &schema.keys {
            let mut k_raws = BTreeSet::new();
            for ident in k {
                if let Some(r) = raw_of(&ident.name) {
                    k_raws.insert(r);
                }
            }
            let covered = lock
                .keys
                .iter()
                .any(|lk| lk.iter().all(|x| k_raws.contains(x)));
            if !covered {
                return Err(Diagnostic::new(
                    "E0203",
                    Some(*sp),
                    "database schema key is not certified by schema.lock",
                ));
            }
        }
    }

    let mut grain = Grain(keys.clone(), false);
    grain.normalize();
    let fields: Vec<Field> = columns
        .iter()
        .map(|c| {
            Field(
                c.0.clone(),
                c.2,
                c.3.clone(),
                ColGrain(c.4, Vec::new()),
                Gen::Raw,
            )
        })
        .collect();

    let row_floor = Label(lock.row.clone(), Trust::Trusted);
    let order_floor = Label(lock.order.clone(), Trust::Trusted);
    let is_db = matches!(s.input, InputSpec::Db { .. });
    let is_https = matches!(s.input, InputSpec::Https { .. });

    let mut ok_ty = if is_db {
        let mut t = TableTy(
            fields,
            row_floor,
            order_floor.clone(),
            grain,
            Label(Vec::new(), Trust::Trusted),
        );
        let ordering = keys.first().cloned().unwrap_or_else(|| t.names());
        let order_cols = t
            .labels(&ordering)
            .map_err(|_| Diagnostic::new("E0101", Some(s.span), "invalid key column"))?;
        t.2 = order_floor.join(&order_cols);
        t.4 = t.all();
        t
    } else {
        let all_cols = fields
            .iter()
            .fold(Label(Vec::new(), Trust::Trusted), |acc, f| acc.join(&f.2));
        let mem = row_floor.join(&all_cols);
        let ord = order_floor.join(&all_cols);
        let mut t = TableTy(fields, mem, ord, grain, Label(Vec::new(), Trust::Trusted));
        let outcome = if is_https {
            t.all().join(&Label(Vec::new(), Trust::Untrusted))
        } else {
            t.all()
        };
        t.4 = outcome;
        t
    };

    let bad_ty = if is_db {
        None
    } else {
        let a = ok_ty.all();
        let q_fields = ["line", "column", "error_kind"]
            .into_iter()
            .map(|n| {
                Field(
                    n.into(),
                    ScalarTy(if n == "line" { Base::Int } else { Base::Text }, false),
                    a.clone(),
                    ColGrain(Risk::Current, Vec::new()),
                    Gen::Raw,
                )
            })
            .collect();
        Some(TableTy(
            q_fields,
            ok_ty.1.clone(),
            ok_ty.2.clone(),
            Grain(vec![vec!["line".into()]], false),
            ok_ty.4.clone(),
        ))
    };

    ok_ty.4 = if is_https {
        ok_ty.all().join(&Label(Vec::new(), Trust::Untrusted))
    } else {
        ok_ty.all()
    };

    let adapter = match &s.input {
        InputSpec::Db { conn, table, .. } => Adapter::Db(conn.name.clone(), table.clone()),
        InputSpec::File { path, .. } => Adapter::File(path.clone()),
        InputSpec::Https {
            host,
            path,
            auth_secret,
            paginate,
            allows,
            ..
        } => {
            let pages = match paginate {
                PagesSpec::Single { items, .. } => Pages::Single(items.clone()),
                PagesSpec::PageNumber {
                    param,
                    per_page,
                    items,
                    has_more,
                    max_pages,
                    span,
                } => Pages::PageNumber(
                    param.clone(),
                    parse_pos_usize(&per_page.raw, Some(*span))?,
                    items.clone(),
                    has_more.clone(),
                    parse_pos_usize(&max_pages.raw, Some(*span))?,
                ),
                PagesSpec::Cursor {
                    param,
                    items,
                    next,
                    max_pages,
                    span,
                } => Pages::Cursor(
                    param.clone(),
                    items.clone(),
                    next.clone(),
                    parse_pos_usize(&max_pages.raw, Some(*span))?,
                ),
                PagesSpec::LinkHeader {
                    items,
                    max_pages,
                    span,
                } => {
                    Pages::LinkHeader(items.clone(), parse_pos_usize(&max_pages.raw, Some(*span))?)
                }
            };
            let allows_tags = allows
                .as_ref()
                .map_or_else(Vec::new, |xs| xs.iter().map(|i| i.name.clone()).collect());
            Adapter::Https(
                host.clone(),
                path.clone(),
                auth_secret.clone(),
                pages,
                allows_tags,
            )
        }
    };

    Ok(Source(
        s.name.name.clone(),
        SourceTy(adapter, ok_ty, bad_ty),
        columns,
        keys,
    ))
}

pub(super) fn lower_table_cells(
    tbl: &TableLit,
    expected_ty: &TableTy,
    fns: &BTreeMap<String, &FnDecl>,
    vars: &BTreeMap<String, crate::ir::Expr>,
) -> Result<Vec<Vec<crate::ir::Expr>>, Diagnostic> {
    if tbl.headers.len() != expected_ty.0.len() {
        return Err(Diagnostic::new(
            "E0102",
            Some(tbl.span),
            format!(
                "table literal has {} column(s), expected {}",
                tbl.headers.len(),
                expected_ty.0.len()
            ),
        ));
    }
    let mut header_pos = BTreeMap::new();
    for (pos, h) in tbl.headers.iter().enumerate() {
        if expected_ty.field(&h.name).is_err() {
            return Err(Diagnostic::new(
                "E0102",
                Some(h.span),
                format!("unexpected column '{}' in table literal", h.name),
            ));
        }
        header_pos.insert(h.name.as_str(), pos);
    }
    let perm: Vec<usize> = expected_ty
        .0
        .iter()
        .map(|f| {
            header_pos.get(f.0.as_str()).copied().ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(tbl.span),
                    format!("table literal is missing column '{}'", f.0),
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let empty_fields: Vec<Field> = Vec::new();
    let ctx = ExprLowerCtx {
        fields: &empty_fields,
        vars,
        fns,
    };
    let mut rows = Vec::with_capacity(tbl.rows.len());
    for row in &tbl.rows {
        let mut reordered = Vec::with_capacity(expected_ty.0.len());
        for (f, &src_col) in expected_ty.0.iter().zip(&perm) {
            let cell = check_expr_ty(&row[src_col], f.1, &ctx)?;
            reordered.push(cell);
        }
        rows.push(reordered);
    }
    Ok(rows)
}
