#![forbid(unsafe_code)]
use super::{LowerState, lower_sources};
use crate::{
    frontend::{
        Diagnostic,
        ast::*,
        types::{ExprLowerCtx, check_expr_ty},
    },
    ir::{Assertion, Base, Destination, Fake, Field, ScalarTy, Sink, SinkTy, Test, Wire},
};
use std::collections::BTreeMap;

impl<'a> LowerState<'a> {
    pub(super) fn lower_sink_decl(&mut self, sink_decl: &'a SinkDecl) -> Result<(), Diagnostic> {
        let plan_idx = self.lower_flow(&sink_decl.flow)?;
        let plan_ty = self.program.plans[plan_idx].0.clone();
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
                    path.concrete().unwrap_or("").to_owned(),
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
                    if f.ty.nullable {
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
        self.program.sinks.push(Sink {
            name: sink_decl.name.name.clone(),
            ty: SinkTy(dest, plan_ty, allows),
            plan: plan_idx,
        });
        self.meta.sink_spans.push(sink_decl.span);
        self.meta.sink_dest_spans.push(dest_span);
        Ok(())
    }

    pub(super) fn lower_test_decl(&mut self, t: &'a TestDecl) -> Result<(), Diagnostic> {
        let mut fakes = Vec::with_capacity(t.fakes.len());
        for f in &t.fakes {
            match f {
                FakeSpec::Db(src, tbl, _) | FakeSpec::File(src, tbl, _) => {
                    let s_idx = self.source_idx_map.get(&src.name).copied().ok_or_else(|| {
                        Diagnostic::new("E0101", Some(src.span), "unknown source")
                    })?;
                    let rows = lower_sources::lower_table_cells(
                        tbl,
                        &self.program.sources[s_idx].ty.1,
                        self.fns,
                        self.ir_budget,
                    )?;
                    fakes.push(Fake::Rows(s_idx, rows));
                }
                FakeSpec::Secret(key, val, _) => {
                    fakes.push(Fake::Secret(key.clone(), val.clone()));
                }
            }
        }
        let mut assertions = Vec::with_capacity(t.assertions.len());
        let mut assertion_spans = Vec::with_capacity(t.assertions.len());
        let empty_fields: Vec<Field> = Vec::new();
        let empty_vars = BTreeMap::new();
        let expr_ctx = ExprLowerCtx {
            fields: &empty_fields,
            vars: &empty_vars,
            fns: self.fns,
            ir_budget: self.ir_budget,
        };
        for a in &t.assertions {
            match a {
                AssertionSpec::Bool(e, sp) => {
                    let ir_e = check_expr_ty(e, ScalarTy::required(Base::Bool), &expr_ctx)?;
                    assertions.push(Assertion::Assert(ir_e));
                    assertion_spans.push(*sp);
                }
                AssertionSpec::TableEq(r, tbl, sp) => {
                    let plan_idx = self.lower_ref(r)?;
                    let target_ty = &self.program.plans[plan_idx].0;
                    let rows =
                        lower_sources::lower_table_cells(tbl, target_ty, self.fns, self.ir_budget)?;
                    assertions.push(Assertion::Equal(plan_idx, rows));
                    assertion_spans.push(*sp);
                }
            }
        }
        self.program
            .tests
            .push(Test(t.title.clone(), fakes, assertions));
        self.meta.test_spans.push(t.span);
        self.meta.test_assertion_spans.push(assertion_spans);
        Ok(())
    }
}
