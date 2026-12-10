#![forbid(unsafe_code)]

pub mod pushdown;
mod sql_agg;
mod sql_expr;
pub mod sql_gen;
mod sql_order;
pub mod window_post;

use crate::db::{SqlDialect, SqlParam};
use dana_core::host::lock::SchemaLock;
use dana_core::ir::{Program, ScalarTy};
use std::collections::BTreeSet;
use window_post::WindowPostOp;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlGroup {
    pub root_step: usize,
    pub db_conn: String,
    pub dialect: SqlDialect,
    pub tables: Vec<(String, usize)>,
    pub pushed_steps: Vec<usize>,
    pub sql: String,
    pub params: Vec<SqlParam>,
    pub sql_col_tys: Vec<ScalarTy>,
    pub out_col_tys: Vec<ScalarTy>,
    pub post_ops: Vec<WindowPostOp>,
    pub has_fallible: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepDecision {
    Pushed {
        group_root: usize,
        db_conn: String,
        dialect: SqlDialect,
    },
    Vm {
        reason: String,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PlanAnalysis {
    pub groups: Vec<SqlGroup>,
    pub step_decisions: Vec<StepDecision>,
    pub absorbed_steps: BTreeSet<usize>,
}

impl PlanAnalysis {
    #[must_use]
    pub fn group_for_root(&self, step: usize) -> Option<&SqlGroup> {
        self.groups.iter().find(|g| g.root_step == step)
    }

    #[must_use]
    pub fn is_absorbed(&self, step: usize) -> bool {
        self.absorbed_steps.contains(&step)
    }
}

#[must_use]
pub fn analyze_program(program: &Program, lock: Option<&SchemaLock>) -> PlanAnalysis {
    pushdown::analyze_program(program, lock)
}
