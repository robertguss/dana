#![forbid(unsafe_code)]
use super::{LowerState, PlanMeta};
use crate::{
    discover::catalog::entry_tags_within_grant,
    frontend::{
        Diagnostic, Span,
        ast::*,
        privacy::plan_diagnostic,
        types::{ExprLowerCtx, IrBudget, check_expr_ty},
    },
    host::{
        lock::{EntryLock, SchemaLock},
        policy::Policy,
    },
    ir::{
        Adapter, Arm, Base, ColGrain, Column, Context, Field, Gen, Grain, Label, Op, Plan, Program,
        Risk, ScalarTy, Source, SourceTy, TableTy, Target, Test, Trust, Wire,
    },
};
use std::collections::{BTreeMap, BTreeSet};

#[path = "lower_source_build.rs"]
mod build;
pub(super) use build::build_source;

fn sort_wire_set(xs: &mut Vec<String>) {
    xs.sort_by_cached_key(Wire::render);
    xs.dedup();
}

fn source_target_and_label(s: &SourceDecl) -> (Target, String) {
    match &s.input {
        InputSpec::Db { conn, table, .. } => (
            Target::Db(conn.name.clone(), table.clone()),
            format!("db {} \"{table}\"", conn.name),
        ),
        InputSpec::File { path, .. } => {
            let p = path.concrete().unwrap_or("");
            (Target::File(p.to_owned()), format!("file \"{p}\""))
        }
    }
}

fn lookup_source_lock<'a>(
    s: &SourceDecl,
    lock: &'a SchemaLock,
) -> Result<Option<&'a EntryLock>, Diagnostic> {
    match &s.input {
        InputSpec::Db { conn, table, .. } => Ok(lock.lookup_db(&conn.name, table)),
        InputSpec::File { path, .. } => lock
            .lookup_file_checked(path.concrete().unwrap_or(""))
            .map_err(|msg| Diagnostic::new("E0203", Some(s.span), msg)),
    }
}

fn read_denied_diag(span: Span, label: &str) -> Diagnostic {
    Diagnostic::new(
        "E0203",
        Some(span),
        format!("missing or insufficient allow read grant for {label}"),
    )
}

pub(super) fn precheck_source_grants(
    source_decls: &[&SourceDecl],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<(), Diagnostic> {
    let mut seen_targets: BTreeSet<Target> = BTreeSet::new();
    for s in source_decls {
        let (target, label) = source_target_and_label(s);
        let grant_tags = policy
            .resolve_read_tags(&target)
            .map_err(|msg| Diagnostic::new("E0203", Some(s.span), msg))?;
        let Some(grant_tags) = grant_tags else {
            return Err(read_denied_diag(s.span, &label));
        };
        if let Some(lk) = lock
            && let Some(entry) = lookup_source_lock(s, lk)?
            && !entry_tags_within_grant(entry, &grant_tags)
        {
            return Err(read_denied_diag(s.span, &label));
        }
        if !seen_targets.insert(target) {
            return Err(Diagnostic::new(
                "E0203",
                Some(s.span),
                format!("duplicate source target {label}; declare one source and reuse it"),
            ));
        }
    }
    Ok(())
}

pub(super) fn check_unused_schema_constraints(
    schemas: &BTreeMap<String, &SchemaDecl>,
    source_decls: &[&SourceDecl],
    fns: &BTreeMap<String, &FnDecl>,
    ir_budget: &IrBudget,
) -> Result<(), Diagnostic> {
    let empty_vars = BTreeMap::new();
    let bound: BTreeSet<_> = source_decls
        .iter()
        .map(|source| &source.schema.name)
        .collect();
    for (name, s) in schemas {
        if bound.contains(name) {
            continue;
        }
        let fields: Vec<Field> = s
            .fields
            .iter()
            .map(|f| Field {
                name: f.name.name.clone(),
                ty: f.ty,
                label: Label {
                    tags: Vec::new(),
                    trust: Trust::Trusted,
                },
                grain: ColGrain {
                    risk: Risk::Current,
                    origins: Vec::new(),
                },
                generation: Gen::Raw,
            })
            .collect();
        let ctx = ExprLowerCtx {
            fields: &fields,
            vars: &empty_vars,
            fns,
            ir_budget,
        };
        for f in &s.fields {
            if let Some(cond) = &f.constraint {
                check_expr_ty(cond, ScalarTy::required(Base::Bool), &ctx)?;
            }
        }
    }
    Ok(())
}

pub(super) fn check_parameterized_templates<'a>(
    base: &LowerState<'a>,
    policy: &Policy,
) -> Result<(), Diagnostic> {
    let base_sources = &base.program.sources;
    let context = Context {
        minimum: policy.min_group_size,
        forbid_manual: policy.forbid_manual_declassify,
        export_enabled: false,
        grants: policy.to_grants(),
        approvals: vec![],
        coarser: vec![],
    };
    for p in base.pipelines.values() {
        if p.params.is_empty() {
            continue;
        }
        let mut sources = base_sources.to_vec();
        let mut source_schema_decls = base.source_schema_decls.clone();
        let mut template_params = BTreeMap::new();
        let mut plans = Vec::new();
        let mut read_cache = BTreeMap::new();
        let mut plan_spans = Vec::new();

        for (i, param) in p.params.iter().enumerate() {
            let s_idx = base_sources.len() + i;
            let schema = base
                .schemas
                .get(&param.schema.name)
                .copied()
                .ok_or_else(|| {
                    Diagnostic::new("E0101", Some(param.schema.span), "unknown schema")
                })?;
            let ir_src = build_template_source(&param.name.name, schema)?;
            let plan_ty = ir_src.ty.1.clone();
            sources.push(ir_src);
            source_schema_decls.push(schema);
            plans.push(Plan(plan_ty, Op::Read(s_idx, Arm::Ok)));
            plan_spans.push(param.span);
            read_cache.insert((s_idx, Arm::Ok), i);
            template_params.insert(param.name.name.clone(), i);
        }

        let mut scratch = LowerState {
            src_text: base.src_text,
            program: Program {
                tags: base.program.tags.clone(),
                sources,
                plans,
                sinks: Vec::new(),
                tests: Vec::new(),
            },
            meta: PlanMeta {
                plan_spans,
                source_spans: Vec::new(),
                sink_spans: Vec::new(),
                test_spans: Vec::new(),
                test_assertion_spans: Vec::new(),
                risk_causes: BTreeMap::new(),
                sink_dest_spans: Vec::new(),
            },
            schemas: base.schemas,
            fns: base.fns,
            ir_budget: base.ir_budget,
            pipelines: base.pipelines,
            source_idx_map: base.source_idx_map,
            source_schema_decls,
            read_cache,
            decl_cache: BTreeMap::new(),
            template_params,
            call_frames: Vec::new(),
            call_depth: 0,
        };
        for i in 0..p.params.len() {
            let s_idx = base_sources.len() + i;
            scratch.stamp_source_ok_origins(s_idx, i)?;
        }
        scratch.lower_flow(&p.flow)?;
        scratch.drain_unused_call_args()?;
        for (idx, plan_node) in scratch
            .program
            .plans
            .iter()
            .enumerate()
            .skip(p.params.len())
        {
            let span = scratch.meta.plan_spans.get(idx).copied();
            let op = &plan_node.1;
            if let Some(err) = template_policy_violation(op, &context) {
                let empty = BTreeSet::new();
                return Err(plan_diagnostic(op, idx, &empty, span, &context, "", &err));
            }
        }
    }
    Ok(())
}

fn template_policy_violation(
    op: &Op,
    ctx: &crate::ir::Context,
) -> Option<crate::ir::check::CheckErr> {
    use crate::ir::{Grant, check::CheckErr};
    match op {
        Op::Groups(_, k, ..) | Op::Cells(_, k, ..) if *k < ctx.minimum => {
            Some(CheckErr::SuppressionMinimum(*k))
        }
        Op::Declassify(..) if ctx.forbid_manual => Some(CheckErr::ManualDeclassifyForbidden),
        Op::Pseudonymize(_, _, key, _)
            if !ctx.grants.contains(&Grant::AllowSecret(key.clone())) =>
        {
            Some(CheckErr::MissingSecret)
        }
        _ => None,
    }
}

pub(super) fn validate_fake_secret_lengths(test: &Test, span: Span) -> Result<(), Diagnostic> {
    for fake in &test.1 {
        if let crate::ir::Fake::Secret(key, value) = fake
            && value.len() < 32
        {
            return Err(Diagnostic::new(
                "E0301",
                Some(span),
                format!("fake_secret for pseudonymize key '{key}' must be at least 32 bytes"),
            ));
        }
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
        InputSpec::File { path, .. } => lock
            .lookup_file_checked(path.concrete().unwrap_or(""))
            .map_err(|msg| Diagnostic::new("E0203", Some(s.span), msg))?,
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
            risk: Risk::Current,
            person: !f.ty.nullable,
            predicate: None,
        });
    }
    let keys: Vec<Vec<String>> = schema
        .keys
        .iter()
        .map(|(k, _)| {
            let mut tuple: Vec<String> = k.iter().map(|i| i.name.clone()).collect();
            sort_wire_set(&mut tuple);
            tuple
        })
        .collect();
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
    let empty_lbl = Label {
        tags: Vec::new(),
        trust: Trust::Trusted,
    };
    let mut ty = TableTy {
        fields,
        membership: empty_lbl.clone(),
        order: empty_lbl.clone(),
        grain,
        outcome: empty_lbl,
    };
    ty.outcome = ty.all();
    Ok(Source {
        name: name.to_owned(),
        ty: SourceTy(Adapter::Db("template".into(), name.to_owned()), ty, None),
        columns,
        keys,
    })
}

pub(super) fn lower_table_cells(
    tbl: &TableLit,
    expected_ty: &TableTy,
    fns: &BTreeMap<String, &FnDecl>,
    ir_budget: &IrBudget,
) -> Result<Vec<Vec<crate::ir::Expr>>, Diagnostic> {
    if tbl.headers.len() != expected_ty.fields.len() {
        return Err(Diagnostic::new(
            "E0102",
            Some(tbl.span),
            format!(
                "table literal has {} column(s), expected {}",
                tbl.headers.len(),
                expected_ty.fields.len()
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
        .fields
        .iter()
        .map(|f| {
            header_pos.get(f.name.as_str()).copied().ok_or_else(|| {
                Diagnostic::new(
                    "E0102",
                    Some(tbl.span),
                    format!("table literal is missing column '{}'", f.name),
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let empty_fields: Vec<Field> = Vec::new();
    let empty_vars = BTreeMap::new();
    let ctx = ExprLowerCtx {
        fields: &empty_fields,
        vars: &empty_vars,
        fns,
        ir_budget,
    };
    let mut rows = Vec::with_capacity(tbl.rows.len());
    for row in &tbl.rows {
        let mut reordered = Vec::with_capacity(expected_ty.fields.len());
        for (f, &src_col) in expected_ty.fields.iter().zip(&perm) {
            let cell = check_expr_ty(&row[src_col], f.ty, &ctx)?;
            reordered.push(cell);
        }
        rows.push(reordered);
    }
    Ok(rows)
}
