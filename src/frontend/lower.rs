#![forbid(unsafe_code)]
use super::{
    Diagnostic, Span,
    ast::*,
    grain::RiskCause,
    resolve::ResolvedProgram,
    types::{ExprLowerCtx, IrBudget, check_all_fns, check_expr_ty},
};
use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{
        Arm, Assertion, Base, Destination, Fake, Field, Op, Origin, Plan, Program, Risk, ScalarTy,
        Sink, SinkTy, TableTy, Test, Wire,
    },
};
use std::collections::BTreeMap;

#[path = "lower_sources.rs"]
mod lower_sources;
#[path = "lower_verbs.rs"]
mod lower_verbs;

#[derive(Clone, Debug, Default)]
pub struct PlanMeta {
    pub plan_spans: Vec<Span>,
    pub source_spans: Vec<Span>,
    pub sink_spans: Vec<Span>,
    pub test_spans: Vec<Span>,
    pub risk_causes: BTreeMap<(usize, String), RiskCause>,
    pub sink_dest_spans: Vec<Span>,
}

#[derive(Clone, Debug)]
pub struct LoweredProgram {
    pub program: Program,
    pub meta: PlanMeta,
    pub resolved_fakes: Vec<Vec<usize>>,
}

const MAX_PLAN_NODES: usize = 16_384;

pub fn lower_pre_clearance(
    src_text: &str,
    ast: &super::ast::Program,
    resolved: &ResolvedProgram,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<LoweredProgram, Diagnostic> {
    let mut schemas = BTreeMap::new();
    let mut fns = BTreeMap::new();
    let mut pipelines = BTreeMap::new();
    let mut source_decls = Vec::new();
    let mut sink_decls = Vec::new();
    let mut test_decls = Vec::new();

    for decl in &ast.decls {
        match decl {
            Decl::Tag(..) => (),
            Decl::Schema(s) => {
                schemas.insert(s.name.name.clone(), s);
            }
            Decl::Fn(f) => {
                fns.insert(f.name.name.clone(), f);
            }
            Decl::Pipeline(p) => {
                pipelines.insert(p.name.name.clone(), p);
            }
            Decl::Source(s) => source_decls.push(s),
            Decl::Sink(s) => sink_decls.push(s),
            Decl::Test(t) => test_decls.push(t),
        }
    }

    let ir_budget = IrBudget::default();
    check_all_fns(&fns, &ir_budget)?;
    lower_sources::check_unused_schema_constraints(&schemas, &fns, &ir_budget)?;
    lower_sources::precheck_source_grants(&source_decls, policy)?;

    let has_db_sink = sink_decls
        .iter()
        .any(|s| matches!(s.dest, DestSpec::DbUpsert { .. }));
    if (!source_decls.is_empty() || has_db_sink) && lock.is_none() {
        return Err(Diagnostic::new(
            "E0203",
            None,
            "schema.lock is required when reading sources or writing database targets",
        )
        .with_hint("pass --lock <path> or set DANA_LOCK"));
    }

    let mut source_idx_map = BTreeMap::new();
    let mut ir_sources = Vec::with_capacity(source_decls.len());
    let mut source_spans = Vec::with_capacity(source_decls.len());
    let mut source_schema_decls = Vec::with_capacity(source_decls.len());

    for (idx, s) in source_decls.iter().enumerate() {
        source_idx_map.insert(s.name.name.clone(), idx);
        let schema = schemas
            .get(&s.schema.name)
            .copied()
            .ok_or_else(|| Diagnostic::new("E0101", Some(s.schema.span), "unknown schema"))?;
        let lock_entry = lower_sources::lock_entry_for_source(s, lock)?;
        let ir_src = lower_sources::build_source(s, schema, lock_entry)?;
        ir_sources.push(ir_src);
        source_spans.push(s.span);
        source_schema_decls.push(schema);
    }

    let mut canonical_tags = resolved.tags.clone();
    canonical_tags.sort_by_cached_key(Wire::render);
    canonical_tags.dedup();

    let mut state = LowerState {
        src_text,
        program: Program(
            canonical_tags,
            ir_sources,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        ),
        meta: PlanMeta {
            plan_spans: Vec::new(),
            source_spans,
            sink_spans: Vec::new(),
            test_spans: Vec::new(),
            risk_causes: BTreeMap::new(),
            sink_dest_spans: Vec::new(),
        },
        schemas: &schemas,
        fns: &fns,
        ir_budget: &ir_budget,
        pipelines: &pipelines,
        source_idx_map: &source_idx_map,
        source_schema_decls,
        read_cache: BTreeMap::new(),
        decl_cache: BTreeMap::new(),
        template_params: BTreeMap::new(),
        call_frames: Vec::new(),
    };

    for sink_decl in &sink_decls {
        let plan_idx = state.lower_flow(&sink_decl.flow, None)?;
        let plan_ty = state.program.2[plan_idx].0.clone();
        let (dest, mut allows, dest_span) = match &sink_decl.dest {
            DestSpec::Stdout { span } => (Destination::Stdout, Vec::new(), *span),
            DestSpec::File {
                path,
                private,
                sanitize,
                allows,
                span,
            } => (
                Destination::File(
                    path.clone(),
                    private.unwrap_or(false),
                    sanitize.unwrap_or(false),
                ),
                allows
                    .as_ref()
                    .map_or_else(Vec::new, |xs| xs.iter().map(|i| i.name.clone()).collect()),
                *span,
            ),
            DestSpec::DbUpsert {
                conn,
                table,
                keys,
                allows,
                span,
            } => {
                let key_names: Vec<String> = keys.iter().map(|k| k.name.clone()).collect();
                for (i, k) in keys.iter().enumerate() {
                    if keys[..i].iter().any(|x| x.name == k.name) {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(k.span),
                            format!("duplicate key '.{}' in db_upsert", k.name),
                        ));
                    }
                    let Ok(f) = plan_ty.field(&k.name) else {
                        return Err(Diagnostic::new(
                            "E0101",
                            Some(k.span),
                            format!("unknown key column '.{}' in db_upsert input", k.name),
                        ));
                    };
                    if f.1.1 {
                        return Err(Diagnostic::new(
                            "E0102",
                            Some(k.span),
                            format!("db_upsert key '.{}' cannot be nullable", k.name),
                        ));
                    }
                }
                (
                    Destination::DbUpsert(conn.name.clone(), table.clone(), key_names),
                    allows
                        .as_ref()
                        .map_or_else(Vec::new, |xs| xs.iter().map(|i| i.name.clone()).collect()),
                    *span,
                )
            }
        };
        allows.sort_by_cached_key(Wire::render);
        allows.dedup();
        state.program.3.push(Sink(
            sink_decl.name.name.clone(),
            SinkTy(dest, plan_ty, allows),
            plan_idx,
        ));
        state.meta.sink_spans.push(sink_decl.span);
        state.meta.sink_dest_spans.push(dest_span);
    }

    let mut resolved_fakes = Vec::with_capacity(test_decls.len());
    for t in &test_decls {
        let mut fakes = Vec::with_capacity(t.fakes.len());
        let mut fake_sources = Vec::new();
        for f in &t.fakes {
            match f {
                FakeSpec::Db(src, tbl, _) | FakeSpec::File(src, tbl, _) => {
                    let s_idx = source_idx_map.get(&src.name).copied().ok_or_else(|| {
                        Diagnostic::new("E0101", Some(src.span), "unknown source")
                    })?;
                    let rows = lower_sources::lower_table_cells(
                        tbl,
                        &state.program.1[s_idx].1.1,
                        &fns,
                        &ir_budget,
                    )?;
                    fakes.push(Fake::Rows(s_idx, rows));
                    fake_sources.push(s_idx);
                }
                FakeSpec::Https(src, pages, _) => {
                    let s_idx = source_idx_map.get(&src.name).copied().ok_or_else(|| {
                        Diagnostic::new("E0101", Some(src.span), "unknown source")
                    })?;
                    fakes.push(Fake::Pages(s_idx, pages.clone()));
                    fake_sources.push(s_idx);
                }
                FakeSpec::Secret(key, val, _) => {
                    fakes.push(Fake::Secret(key.clone(), val.clone()));
                }
            }
        }
        let mut assertions = Vec::with_capacity(t.assertions.len());
        let empty_fields: Vec<Field> = Vec::new();
        let empty_vars = BTreeMap::new();
        let expr_ctx = ExprLowerCtx {
            fields: &empty_fields,
            vars: &empty_vars,
            fns: &fns,
            ir_budget: &ir_budget,
        };
        for a in &t.assertions {
            match a {
                AssertionSpec::Bool(e, _) => {
                    let ir_e = check_expr_ty(e, ScalarTy(Base::Bool, false), &expr_ctx)?;
                    assertions.push(Assertion::Assert(ir_e));
                }
                AssertionSpec::TableEq(r, tbl, _) => {
                    let plan_idx = state.lower_ref(r, None)?;
                    let target_ty = &state.program.2[plan_idx].0;
                    let rows = lower_sources::lower_table_cells(tbl, target_ty, &fns, &ir_budget)?;
                    assertions.push(Assertion::Equal(plan_idx, rows));
                }
            }
        }
        state
            .program
            .4
            .push(Test(t.title.clone(), fakes, assertions));
        state.meta.test_spans.push(t.span);
        resolved_fakes.push(fake_sources);
    }

    state.drain_unused_call_args()?;

    for &idx in &resolved.closed_pipelines {
        if let Decl::Pipeline(p) = &ast.decls[idx]
            && !state.decl_cache.contains_key(&p.name.name)
        {
            let plan_idx = state.lower_flow(&p.flow, None)?;
            state.decl_cache.insert(p.name.name.clone(), plan_idx);
        }
    }
    state.drain_unused_call_args()?;

    for i in 0..state.program.1.len() {
        state.annotate_source_constraints(i)?;
    }

    lower_sources::check_parameterized_templates(&state, policy)?;

    for (t_idx, test) in state.program.4.iter().enumerate() {
        lower_sources::validate_test_bindings(&state.program, test, state.meta.test_spans[t_idx])?;
    }

    Ok(LoweredProgram {
        program: state.program,
        meta: state.meta,
        resolved_fakes,
    })
}

pub(crate) struct CallFrame<'a> {
    pub(crate) pipe: &'a PipelineDecl,
    pub(crate) args: &'a [TableRef],
    pub(crate) parent: Option<usize>,
    pub(crate) resolved: Vec<Option<usize>>,
}

pub(crate) struct LowerState<'a> {
    pub(crate) src_text: &'a str,
    pub(crate) program: Program,
    pub(crate) meta: PlanMeta,
    pub(crate) schemas: &'a BTreeMap<String, &'a SchemaDecl>,
    pub(crate) fns: &'a BTreeMap<String, &'a FnDecl>,
    pub(crate) ir_budget: &'a IrBudget,
    pub(crate) pipelines: &'a BTreeMap<String, &'a PipelineDecl>,
    pub(crate) source_idx_map: &'a BTreeMap<String, usize>,
    pub(crate) source_schema_decls: Vec<&'a SchemaDecl>,
    pub(crate) read_cache: BTreeMap<(usize, Arm), usize>,
    pub(crate) decl_cache: BTreeMap<String, usize>,
    pub(crate) template_params: BTreeMap<String, usize>,
    pub(crate) call_frames: Vec<CallFrame<'a>>,
}

impl<'a> LowerState<'a> {
    pub(crate) fn stamp_source_ok_origins(
        &mut self,
        src_idx: usize,
        plan_idx: usize,
    ) -> Result<(), Diagnostic> {
        let s = &mut self.program.1[src_idx];
        let grain = &s.1.1.3;
        let origins = if grain.0.is_empty() {
            vec![Origin(plan_idx, Vec::new())]
        } else {
            grain
                .0
                .iter()
                .map(|k| Origin(plan_idx, k.clone()))
                .collect()
        };
        for f in &mut s.1.1.0 {
            f.3.1 = origins.clone();
        }
        self.program.2[plan_idx].0 = s.1.1.clone();
        self.annotate_source_constraints(src_idx)
    }

    pub(crate) fn stamp_source_bad_origins(&mut self, src_idx: usize, plan_idx: usize) {
        let s = &mut self.program.1[src_idx];
        if let Some(bad) = &mut s.1.2 {
            for f in &mut bad.0 {
                f.3.1 = vec![Origin(plan_idx, vec!["line".into()])];
            }
            self.program.2[plan_idx].0 = bad.clone();
        }
    }

    pub(crate) fn annotate_source_constraints(&mut self, src_idx: usize) -> Result<(), Diagnostic> {
        let schema = self.source_schema_decls[src_idx];
        let fields = self.program.1[src_idx].1.1.0.clone();
        let empty_vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &fields,
            vars: &empty_vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        for (col_idx, sf) in schema.fields.iter().enumerate() {
            if let Some(cond) = &sf.constraint {
                let ir_cond = check_expr_ty(cond, ScalarTy(Base::Bool, false), &ctx)?;
                self.program.1[src_idx].2[col_idx].6 = Some(ir_cond);
            }
        }
        Ok(())
    }

    pub(crate) fn ensure_plan_budget(&self, span: Span) -> Result<(), Diagnostic> {
        if self.program.2.len() >= MAX_PLAN_NODES {
            return Err(Diagnostic::new(
                "E0102",
                Some(span),
                "pipeline plan graph exceeds maximum node limit",
            ));
        }
        self.ir_budget.charge(1, span)
    }

    pub(crate) fn drain_unused_call_args(&mut self) -> Result<(), Diagnostic> {
        let mut fid = 0;
        while fid < self.call_frames.len() {
            let param_len = self.call_frames[fid].pipe.params.len();
            for p_idx in 0..param_len {
                if self.call_frames[fid].resolved[p_idx].is_none() {
                    let _ = self.resolve_frame_param(fid, p_idx)?;
                }
            }
            fid += 1;
        }
        Ok(())
    }

    fn resolve_frame_param(&mut self, fid: usize, p_idx: usize) -> Result<usize, Diagnostic> {
        if let Some(idx) = self.call_frames[fid].resolved[p_idx] {
            return Ok(idx);
        }
        let arg_ref = &self.call_frames[fid].args[p_idx];
        let parent_frame = self.call_frames[fid].parent;
        let schema_id = &self.call_frames[fid].pipe.params[p_idx].schema;
        let schema = self
            .schemas
            .get(&schema_id.name)
            .copied()
            .ok_or_else(|| Diagnostic::new("E0101", Some(schema_id.span), "unknown schema"))?;
        let arg_idx = self.lower_ref(arg_ref, parent_frame)?;
        check_pipeline_arg_matches_schema(
            &self.program.2[arg_idx].0,
            schema,
            super::parser::ref_span(arg_ref),
        )?;
        self.call_frames[fid].resolved[p_idx] = Some(arg_idx);
        Ok(arg_idx)
    }

    pub(crate) fn lower_flow(
        &mut self,
        flow: &'a Flow,
        frame: Option<usize>,
    ) -> Result<usize, Diagnostic> {
        let mut cur = self.lower_ref(&flow.head, frame)?;
        for verb in &flow.verbs {
            cur = self.lower_verb(cur, verb, frame)?;
        }
        Ok(cur)
    }

    pub(crate) fn lower_ref(
        &mut self,
        r: &'a TableRef,
        frame: Option<usize>,
    ) -> Result<usize, Diagnostic> {
        match r {
            TableRef::Name(id) => {
                if let Some(fid) = frame {
                    if let Some(p_idx) = self.call_frames[fid]
                        .pipe
                        .params
                        .iter()
                        .position(|p| p.name.name == id.name)
                    {
                        return self.resolve_frame_param(fid, p_idx);
                    }
                } else if let Some(&plan_idx) = self.template_params.get(&id.name) {
                    return Ok(plan_idx);
                }
                if let Some(&src_idx) = self.source_idx_map.get(&id.name) {
                    if let Some(&plan_idx) = self.read_cache.get(&(src_idx, Arm::Ok)) {
                        return Ok(plan_idx);
                    }
                    self.ensure_plan_budget(id.span)?;
                    let plan_idx = self.program.2.len();
                    let ty = self.program.1[src_idx].1.1.clone();
                    self.program.2.push(Plan(ty, Op::Read(src_idx, Arm::Ok)));
                    self.meta.plan_spans.push(id.span);
                    self.read_cache.insert((src_idx, Arm::Ok), plan_idx);
                    self.stamp_source_ok_origins(src_idx, plan_idx)?;
                    for col in &self.program.1[src_idx].2 {
                        if col.4 == Risk::NonAdditive {
                            self.meta.risk_causes.insert(
                                (plan_idx, col.0.clone()),
                                RiskCause::LockNonAdditive { col: col.0.clone() },
                            );
                        }
                    }
                    return Ok(plan_idx);
                }
                if let Some(&plan_idx) = self.decl_cache.get(&id.name) {
                    return Ok(plan_idx);
                }
                let pipe = self.pipelines.get(&id.name).copied().ok_or_else(|| {
                    Diagnostic::new("E0101", Some(id.span), "unknown pipeline reference")
                })?;
                let plan_idx = self.lower_flow(&pipe.flow, None)?;
                self.decl_cache.insert(id.name.clone(), plan_idx);
                Ok(plan_idx)
            }
            TableRef::Arm(id, arm, sp) => {
                let src_idx = self
                    .source_idx_map
                    .get(&id.name)
                    .copied()
                    .ok_or_else(|| Diagnostic::new("E0101", Some(id.span), "unknown source"))?;
                if let Some(&plan_idx) = self.read_cache.get(&(src_idx, *arm)) {
                    return Ok(plan_idx);
                }
                self.ensure_plan_budget(*sp)?;
                let plan_idx = self.program.2.len();
                let ty = match arm {
                    Arm::Ok => self.program.1[src_idx].1.1.clone(),
                    Arm::Bad => self.program.1[src_idx].1.2.clone().ok_or_else(|| {
                        Diagnostic::new("E0101", Some(*sp), "no quarantine arm on source")
                    })?,
                };
                self.program.2.push(Plan(ty, Op::Read(src_idx, *arm)));
                self.meta.plan_spans.push(*sp);
                self.read_cache.insert((src_idx, *arm), plan_idx);
                if *arm == Arm::Ok {
                    self.stamp_source_ok_origins(src_idx, plan_idx)?;
                    for col in &self.program.1[src_idx].2 {
                        if col.4 == Risk::NonAdditive {
                            self.meta.risk_causes.insert(
                                (plan_idx, col.0.clone()),
                                RiskCause::LockNonAdditive { col: col.0.clone() },
                            );
                        }
                    }
                } else {
                    self.stamp_source_bad_origins(src_idx, plan_idx);
                }
                Ok(plan_idx)
            }
            TableRef::Call(id, args, sp) => {
                let pipe = self.pipelines.get(&id.name).copied().ok_or_else(|| {
                    Diagnostic::new("E0101", Some(*sp), "unknown parameterized pipeline")
                })?;
                let fid = self.call_frames.len();
                self.call_frames.push(CallFrame {
                    pipe,
                    args,
                    parent: frame,
                    resolved: vec![None; args.len()],
                });
                self.lower_flow(&pipe.flow, Some(fid))
            }
        }
    }
}

fn check_pipeline_arg_matches_schema(
    actual: &TableTy,
    schema: &SchemaDecl,
    span: Span,
) -> Result<(), Diagnostic> {
    if actual.0.len() != schema.fields.len() {
        return Err(Diagnostic::new(
            "E0102",
            Some(span),
            format!(
                "pipeline argument has {} columns, expected schema '{}' with {}",
                actual.0.len(),
                schema.name.name,
                schema.fields.len()
            ),
        ));
    }
    for (f, sf) in actual.0.iter().zip(&schema.fields) {
        if f.0 != sf.name.name || f.1 != sf.ty {
            return Err(Diagnostic::new(
                "E0102",
                Some(span),
                format!(
                    "pipeline argument column '{}' does not match schema '{}' field '{}'",
                    f.0, schema.name.name, sf.name.name
                ),
            ));
        }
    }
    for (k, _) in &schema.keys {
        let key_names: Vec<String> = k.iter().map(|i| i.name.clone()).collect();
        if !actual.3.covers(&key_names) {
            return Err(Diagnostic::new(
                "E0204",
                Some(span),
                format!(
                    "pipeline argument does not guarantee schema '{}' key",
                    schema.name.name
                ),
            ));
        }
    }
    Ok(())
}
