#![forbid(unsafe_code)]
use super::{
    Diagnostic, SourceMap, Span,
    ast::*,
    grain::RiskCause,
    resolve::ResolvedProgram,
    types::{ExprLowerCtx, IrBudget, check_all_fns, check_expr_ty},
};
use crate::{
    host::{lock::SchemaLock, policy::Policy},
    ir::{Arm, Base, Op, Origin, Plan, Program, Risk, ScalarTy, Wire},
};
use std::collections::BTreeMap;

#[path = "lower_decls.rs"]
mod lower_decls;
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
    pub test_assertion_spans: Vec<Vec<Span>>,
    pub risk_causes: BTreeMap<(usize, String), RiskCause>,
    pub sink_dest_spans: Vec<Span>,
}

#[derive(Clone, Debug)]
pub struct LoweredProgram {
    pub program: Program,
    pub meta: PlanMeta,
}

const MAX_PLAN_NODES: usize = 16_384;
const MAX_PIPELINE_CALL_DEPTH: usize = 64;

struct PartitionedDecls<'a> {
    schemas: BTreeMap<String, &'a SchemaDecl>,
    fns: BTreeMap<String, &'a FnDecl>,
    pipelines: BTreeMap<String, &'a PipelineDecl>,
    source_decls: Vec<&'a SourceDecl>,
    sink_decls: Vec<&'a SinkDecl>,
    test_decls: Vec<&'a TestDecl>,
}

fn partition_decls(ast: &super::ast::Program) -> PartitionedDecls<'_> {
    let mut out = PartitionedDecls {
        schemas: BTreeMap::new(),
        fns: BTreeMap::new(),
        pipelines: BTreeMap::new(),
        source_decls: Vec::new(),
        sink_decls: Vec::new(),
        test_decls: Vec::new(),
    };
    for decl in &ast.decls {
        match decl {
            Decl::Tag(..) | Decl::Param(..) | Decl::Import(..) => (),
            Decl::Schema(s) => {
                out.schemas.insert(s.name.name.clone(), s);
            }
            Decl::Fn(f) => {
                out.fns.insert(f.name.name.clone(), f);
            }
            Decl::Pipeline(p) => {
                out.pipelines.insert(p.name.name.clone(), p);
            }
            Decl::Source(s) => out.source_decls.push(s),
            Decl::Sink(s) => out.sink_decls.push(s),
            Decl::Test(t) => out.test_decls.push(t),
        }
    }
    out
}

struct BuiltSources<'a> {
    idx_map: BTreeMap<String, usize>,
    ir_sources: Vec<crate::ir::Source>,
    spans: Vec<Span>,
    schemas: Vec<&'a SchemaDecl>,
}

fn build_ir_sources<'a>(
    decls: &PartitionedDecls<'a>,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<BuiltSources<'a>, Diagnostic> {
    let mut idx_map = BTreeMap::new();
    let mut ir_sources = Vec::with_capacity(decls.source_decls.len());
    let mut spans = Vec::with_capacity(decls.source_decls.len());
    let mut schemas = Vec::with_capacity(decls.source_decls.len());
    for (idx, s) in decls.source_decls.iter().enumerate() {
        idx_map.insert(s.name.name.clone(), idx);
        let schema = decls
            .schemas
            .get(&s.schema.name)
            .copied()
            .ok_or_else(|| Diagnostic::new("E0101", Some(s.schema.span), "unknown schema"))?;
        let lock_entry = lower_sources::lock_entry_for_source(s, lock)?;
        ir_sources.push(lower_sources::build_source(s, schema, lock_entry, policy)?);
        spans.push(s.span);
        schemas.push(schema);
    }
    Ok(BuiltSources {
        idx_map,
        ir_sources,
        spans,
        schemas,
    })
}

pub fn lower_pre_clearance(
    src_text: &SourceMap,
    ast: &super::ast::Program,
    resolved: &ResolvedProgram,
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<LoweredProgram, Diagnostic> {
    let decls = partition_decls(ast);
    let ir_budget = IrBudget::default();
    check_all_fns(&decls.fns, &ir_budget)?;
    lower_sources::check_unused_schema_constraints(
        &decls.schemas,
        &decls.source_decls,
        &decls.fns,
        &ir_budget,
    )?;
    lower_sources::precheck_source_grants(&decls.source_decls, policy, lock)?;

    let has_db_sink = decls
        .sink_decls
        .iter()
        .any(|s| matches!(s.dest, DestSpec::DbUpsert { .. }));
    if (!decls.source_decls.is_empty() || has_db_sink) && lock.is_none() {
        return Err(Diagnostic::new(
            "E0203",
            None,
            "schema.lock is required when reading sources or writing database targets",
        )
        .with_hint("pass --lock <path> or set DANA_LOCK"));
    }

    let built = build_ir_sources(&decls, policy, lock)?;
    let mut canonical_tags = resolved.tags.clone();
    canonical_tags.sort_by_cached_key(Wire::render);
    canonical_tags.dedup();

    let mut state = LowerState {
        src_text,
        program: Program {
            tags: canonical_tags,
            sources: built.ir_sources,
            plans: Vec::new(),
            sinks: Vec::new(),
            tests: Vec::new(),
        },
        meta: PlanMeta {
            source_spans: built.spans,
            ..PlanMeta::default()
        },
        schemas: &decls.schemas,
        fns: &decls.fns,
        ir_budget: &ir_budget,
        pipelines: &decls.pipelines,
        source_idx_map: &built.idx_map,
        source_schema_decls: built.schemas,
        read_cache: BTreeMap::new(),
        decl_cache: BTreeMap::new(),
        template_params: BTreeMap::new(),
        call_frames: Vec::new(),
        call_depth: 0,
    };

    for sink_decl in &decls.sink_decls {
        state.lower_sink_decl(sink_decl)?;
    }
    for test_decl in &decls.test_decls {
        state.lower_test_decl(test_decl)?;
    }
    state.drain_unused_call_args()?;

    for &idx in &resolved.closed_pipelines {
        if let Decl::Pipeline(p) = &ast.decls[idx]
            && !state.decl_cache.contains_key(&p.name.name)
        {
            let plan_idx = state.lower_flow(&p.flow)?;
            state.decl_cache.insert(p.name.name.clone(), plan_idx);
        }
    }
    state.drain_unused_call_args()?;

    for i in 0..state.program.sources.len() {
        state.annotate_source_constraints(i)?;
    }
    lower_sources::check_parameterized_templates(&state, policy)?;
    for (t_idx, test) in state.program.tests.iter().enumerate() {
        lower_sources::validate_fake_secret_lengths(test, state.meta.test_spans[t_idx])?;
    }

    Ok(LoweredProgram {
        program: state.program,
        meta: state.meta,
    })
}

pub(crate) struct CallFrame<'a> {
    pub(crate) pipe: &'a PipelineDecl,
    pub(crate) args: &'a [TableRef],
    pub(crate) parent: Option<usize>,
    pub(crate) resolved: Vec<Option<usize>>,
}

enum LowerWork<'a> {
    EvalRef {
        r: &'a TableRef,
        frame: Option<usize>,
    },
    FinishParam {
        fid: usize,
        p_idx: usize,
        schema: &'a SchemaDecl,
        arg_span: Span,
    },
    CacheDecl {
        name: &'a str,
    },
    RunVerbs {
        verbs: &'a [Verb],
        idx: usize,
        frame: Option<usize>,
    },
    FinishVerb {
        parent: usize,
        verb: &'a Verb,
        verbs: &'a [Verb],
        next_idx: usize,
        frame: Option<usize>,
    },
    PopDepth,
}

pub(crate) struct LowerState<'a> {
    pub(crate) src_text: &'a SourceMap,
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
    pub(crate) call_depth: usize,
}

impl<'a> LowerState<'a> {
    pub(crate) fn stamp_source_ok_origins(
        &mut self,
        src_idx: usize,
        plan_idx: usize,
    ) -> Result<(), Diagnostic> {
        let s = &mut self.program.sources[src_idx];
        let grain = &s.ty.1.grain;
        let origins = if grain.keys.is_empty() {
            vec![Origin {
                plan: plan_idx,
                stream: 0,
                determinant: Vec::new(),
            }]
        } else {
            grain
                .keys
                .iter()
                .map(|k| Origin {
                    plan: plan_idx,
                    stream: 0,
                    determinant: k.clone(),
                })
                .collect()
        };
        for f in &mut s.ty.1.fields {
            f.grain.origins = origins.clone();
        }
        self.program.plans[plan_idx].0 = s.ty.1.clone();
        self.annotate_source_constraints(src_idx)
    }

    pub(crate) fn stamp_source_bad_origins(&mut self, src_idx: usize, plan_idx: usize) {
        let s = &mut self.program.sources[src_idx];
        if let Some(bad) = &mut s.ty.2 {
            for f in &mut bad.fields {
                f.grain.origins = vec![Origin {
                    plan: plan_idx,
                    stream: 0,
                    determinant: vec!["line".into()],
                }];
            }
            self.program.plans[plan_idx].0 = bad.clone();
        }
    }

    pub(crate) fn annotate_source_constraints(&mut self, src_idx: usize) -> Result<(), Diagnostic> {
        let schema = self.source_schema_decls[src_idx];
        let fields = self.program.sources[src_idx].ty.1.fields.clone();
        let empty_vars = BTreeMap::new();
        let ctx = ExprLowerCtx {
            fields: &fields,
            vars: &empty_vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        for (col_idx, sf) in schema.fields.iter().enumerate() {
            if let Some(cond) = &sf.constraint {
                let ir_cond = check_expr_ty(cond, ScalarTy::required(Base::Bool), &ctx)?;
                self.program.sources[src_idx].columns[col_idx].predicate = Some(ir_cond);
            }
        }
        Ok(())
    }

    pub(crate) fn ensure_plan_budget(&self, span: Span) -> Result<(), Diagnostic> {
        if self.program.plans.len() >= MAX_PLAN_NODES {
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
                    let arg_ref = &self.call_frames[fid].args[p_idx];
                    let parent_frame = self.call_frames[fid].parent;
                    let schema_id = &self.call_frames[fid].pipe.params[p_idx].schema;
                    let schema = self.schemas.get(&schema_id.name).copied().ok_or_else(|| {
                        Diagnostic::new("E0101", Some(schema_id.span), "unknown schema")
                    })?;
                    let arg_span = super::parser::ref_span(arg_ref);
                    self.ir_budget.charge(1, arg_span)?;
                    let _ = self.run_lower_work(vec![
                        LowerWork::FinishParam {
                            fid,
                            p_idx,
                            schema,
                            arg_span,
                        },
                        LowerWork::EvalRef {
                            r: arg_ref,
                            frame: parent_frame,
                        },
                    ])?;
                }
            }
            fid += 1;
        }
        Ok(())
    }

    pub(crate) fn lower_flow(&mut self, flow: &'a Flow) -> Result<usize, Diagnostic> {
        let work = vec![
            LowerWork::RunVerbs {
                verbs: &flow.verbs,
                idx: 0,
                frame: None,
            },
            LowerWork::EvalRef {
                r: &flow.head,
                frame: None,
            },
        ];
        self.run_lower_work(work)
    }

    pub(crate) fn lower_ref(&mut self, r: &'a TableRef) -> Result<usize, Diagnostic> {
        self.run_lower_work(vec![LowerWork::EvalRef { r, frame: None }])
    }

    fn lower_source_read(
        &mut self,
        src_idx: usize,
        arm: Arm,
        span: Span,
    ) -> Result<usize, Diagnostic> {
        if let Some(&plan_idx) = self.read_cache.get(&(src_idx, arm)) {
            return Ok(plan_idx);
        }
        self.ensure_plan_budget(span)?;
        let plan_idx = self.program.plans.len();
        let ty = match arm {
            Arm::Ok => self.program.sources[src_idx].ty.1.clone(),
            Arm::Bad => self.program.sources[src_idx].ty.2.clone().ok_or_else(|| {
                Diagnostic::new("E0101", Some(span), "no quarantine arm on source")
            })?,
        };
        self.program.plans.push(Plan(ty, Op::Read(src_idx, arm)));
        self.meta.plan_spans.push(span);
        self.read_cache.insert((src_idx, arm), plan_idx);
        if arm == Arm::Ok {
            self.stamp_source_ok_origins(src_idx, plan_idx)?;
            for col in &self.program.sources[src_idx].columns {
                if col.risk == Risk::NonAdditive {
                    self.meta.risk_causes.insert(
                        (plan_idx, col.name.clone()),
                        RiskCause::LockNonAdditive {
                            col: col.name.clone(),
                        },
                    );
                }
            }
        } else {
            self.stamp_source_bad_origins(src_idx, plan_idx);
        }
        Ok(plan_idx)
    }

    fn eval_name_ref_work(
        &mut self,
        id: &'a Ident,
        frame: Option<usize>,
        values: &mut Vec<usize>,
        work: &mut Vec<LowerWork<'a>>,
    ) -> Result<(), Diagnostic> {
        if let Some(fid) = frame {
            if let Some(p_idx) = self.call_frames[fid]
                .pipe
                .params
                .iter()
                .position(|p| p.name.name == id.name)
            {
                if let Some(plan_idx) = self.call_frames[fid].resolved[p_idx] {
                    values.push(plan_idx);
                    return Ok(());
                }
                if self.call_depth >= MAX_PIPELINE_CALL_DEPTH {
                    return Err(Diagnostic::new(
                        "E0102",
                        Some(id.span),
                        "pipeline call nesting exceeds maximum depth",
                    ));
                }
                let arg_ref = &self.call_frames[fid].args[p_idx];
                let parent_frame = self.call_frames[fid].parent;
                let schema_id = &self.call_frames[fid].pipe.params[p_idx].schema;
                let schema = self.schemas.get(&schema_id.name).copied().ok_or_else(|| {
                    Diagnostic::new("E0101", Some(schema_id.span), "unknown schema")
                })?;
                let arg_span = super::parser::ref_span(arg_ref);
                self.ir_budget.charge(1, arg_span)?;
                self.call_depth += 1;
                work.push(LowerWork::PopDepth);
                work.push(LowerWork::FinishParam {
                    fid,
                    p_idx,
                    schema,
                    arg_span,
                });
                work.push(LowerWork::EvalRef {
                    r: arg_ref,
                    frame: parent_frame,
                });
                return Ok(());
            }
        } else if let Some(&plan_idx) = self.template_params.get(&id.name) {
            values.push(plan_idx);
            return Ok(());
        }
        if let Some(&src_idx) = self.source_idx_map.get(&id.name) {
            let plan_idx = self.lower_source_read(src_idx, Arm::Ok, id.span)?;
            values.push(plan_idx);
            return Ok(());
        }
        if let Some(&plan_idx) = self.decl_cache.get(&id.name) {
            values.push(plan_idx);
            return Ok(());
        }
        let pipe =
            self.pipelines.get(&id.name).copied().ok_or_else(|| {
                Diagnostic::new("E0101", Some(id.span), "unknown pipeline reference")
            })?;
        work.push(LowerWork::CacheDecl {
            name: pipe.name.name.as_str(),
        });
        work.push(LowerWork::RunVerbs {
            verbs: &pipe.flow.verbs,
            idx: 0,
            frame: None,
        });
        work.push(LowerWork::EvalRef {
            r: &pipe.flow.head,
            frame: None,
        });
        Ok(())
    }

    fn eval_call_ref_work(
        &mut self,
        id: &'a Ident,
        args: &'a [TableRef],
        sp: Span,
        frame: Option<usize>,
        work: &mut Vec<LowerWork<'a>>,
    ) -> Result<(), Diagnostic> {
        let pipe =
            self.pipelines.get(&id.name).copied().ok_or_else(|| {
                Diagnostic::new("E0101", Some(sp), "unknown parameterized pipeline")
            })?;
        if self.call_depth >= MAX_PIPELINE_CALL_DEPTH {
            return Err(Diagnostic::new(
                "E0102",
                Some(sp),
                "pipeline call nesting exceeds maximum depth",
            ));
        }
        self.ir_budget.charge_pipeline_call(sp)?;
        let fid = self.call_frames.len();
        self.call_frames.push(CallFrame {
            pipe,
            args,
            parent: frame,
            resolved: vec![None; args.len()],
        });
        self.call_depth += 1;
        work.push(LowerWork::PopDepth);
        work.push(LowerWork::RunVerbs {
            verbs: &pipe.flow.verbs,
            idx: 0,
            frame: Some(fid),
        });
        work.push(LowerWork::EvalRef {
            r: &pipe.flow.head,
            frame: Some(fid),
        });
        Ok(())
    }

    fn run_verbs_work(
        &mut self,
        verbs: &'a [Verb],
        idx: usize,
        frame: Option<usize>,
        values: &mut Vec<usize>,
        work: &mut Vec<LowerWork<'a>>,
    ) -> Result<(), Diagnostic> {
        let mut cur = values.pop().ok_or_else(|| {
            Diagnostic::new("E0102", None, "internal pipeline lowering stack underflow")
        })?;
        let mut i = idx;
        while i < verbs.len() {
            match &verbs[i].kind {
                VerbKind::Join(_, right_ref, _) | VerbKind::Union(right_ref) => {
                    work.push(LowerWork::FinishVerb {
                        parent: cur,
                        verb: &verbs[i],
                        verbs,
                        next_idx: i + 1,
                        frame,
                    });
                    work.push(LowerWork::EvalRef {
                        r: right_ref,
                        frame,
                    });
                    return Ok(());
                }
                _ => {
                    cur = self.lower_verb(cur, &verbs[i], None)?;
                    i += 1;
                }
            }
        }
        values.push(cur);
        Ok(())
    }

    fn run_lower_work(&mut self, mut work: Vec<LowerWork<'a>>) -> Result<usize, Diagnostic> {
        let mut values: Vec<usize> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                LowerWork::EvalRef { r, frame } => match r {
                    TableRef::Name(id) => {
                        self.eval_name_ref_work(id, frame, &mut values, &mut work)?;
                    }
                    TableRef::Arm(id, arm, sp) => {
                        let src_idx =
                            self.source_idx_map.get(&id.name).copied().ok_or_else(|| {
                                Diagnostic::new("E0101", Some(id.span), "unknown source")
                            })?;
                        values.push(self.lower_source_read(src_idx, *arm, *sp)?);
                    }
                    TableRef::Call(id, args, sp) => {
                        self.eval_call_ref_work(id, args, *sp, frame, &mut work)?;
                    }
                },
                LowerWork::FinishParam {
                    fid,
                    p_idx,
                    schema,
                    arg_span,
                } => {
                    let &arg_idx = values.last().ok_or_else(|| {
                        Diagnostic::new(
                            "E0102",
                            Some(arg_span),
                            "internal parameter stack underflow",
                        )
                    })?;
                    lower_verbs::check_pipeline_arg_matches_schema(
                        &self.program.plans[arg_idx].0,
                        schema,
                        arg_span,
                    )?;
                    self.call_frames[fid].resolved[p_idx] = Some(arg_idx);
                }
                LowerWork::PopDepth => {
                    self.call_depth = self.call_depth.saturating_sub(1);
                }
                LowerWork::CacheDecl { name } => {
                    let &plan_idx = values.last().ok_or_else(|| {
                        Diagnostic::new("E0102", None, "internal pipeline lowering stack underflow")
                    })?;
                    self.decl_cache.insert(name.to_owned(), plan_idx);
                }
                LowerWork::RunVerbs { verbs, idx, frame } => {
                    self.run_verbs_work(verbs, idx, frame, &mut values, &mut work)?;
                }
                LowerWork::FinishVerb {
                    parent,
                    verb,
                    verbs,
                    next_idx,
                    frame,
                } => {
                    let right = values.pop().ok_or_else(|| {
                        Diagnostic::new("E0102", Some(verb.span), "missing binary verb input")
                    })?;
                    let cur = self.lower_verb(parent, verb, Some(right))?;
                    values.push(cur);
                    if next_idx < verbs.len() {
                        work.push(LowerWork::RunVerbs {
                            verbs,
                            idx: next_idx,
                            frame,
                        });
                    }
                }
            }
        }
        values.pop().ok_or_else(|| {
            Diagnostic::new(
                "E0102",
                None,
                "internal pipeline lowering produced no result",
            )
        })
    }
}
