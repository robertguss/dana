//! Execution IR (`ir`), Core IR v1.0 lowering (`lower_core`), and runtime evaluator (`exec`).

pub mod exec;
pub mod ir;
mod lower_core;

pub use exec::{
    AttestCollector, AttestWrittenFile, EvalProgramResult, RunConfig, RunResult, TestOutcome,
    eval_exec_entry, record_thread_suppressed_rows, run_exec_program, run_program_tests,
};
pub use ir::{
    CompiledSchema, DedupeKeep, ExecAggItem, ExecAggOp, ExecCaseArm, ExecDeriveItem, ExecExpr,
    ExecFun, ExecHostOp, ExecPlan, ExecPrimOp, ExecProgram, ExecPromise, ExecRowExpr,
    PseudonymizeMode, StructLayout,
};
