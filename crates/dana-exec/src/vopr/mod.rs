#![forbid(unsafe_code)]

pub mod diff;
pub mod fault_sim;
pub mod noninterference;
pub mod rng;
pub mod scenario;

use crate::runtime::fault::{SimReport, SimScope};
use diff::run_diff_scenario;
use fault_sim::run_fault_seed;
use noninterference::run_ni_scenario;
use scenario::{Scenario, generate_scenario, render_file_scenario, shrink_scenario};
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VoprSuite {
    All,
    Diff,
    NonInterference,
    Fault,
}

#[derive(Clone, Debug)]
pub struct VoprConfig {
    pub start_seed: u64,
    pub seeds: u64,
    pub suite: VoprSuite,
    pub lean_bin: Option<PathBuf>,
    pub pg_uri: Option<String>,
    pub shrink: bool,
    pub require_coverage: bool,
}

#[derive(Clone, Debug)]
pub struct VoprFailure {
    pub seed: u64,
    pub engine: &'static str,
    pub message: String,
    pub shrunk_dana: Option<String>,
    pub shrunk_facts: Option<usize>,
    pub shrunk_dims: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct VoprSummary {
    pub seeds_run: u64,
    pub report: SimReport,
}

pub const REQUIRED_DIFF_EVENTS: &[&str] = &[
    "vm_oracle_parity_checked",
    "sqlite_runtime_parity_checked",
    "postgres_sql_plan_generated",
    "set_ops_decimal_verified",
    "suppression_primary",
    "suppression_complementary",
    "quarantine_row_emitted",
    "vopr_rejection_verified",
];

pub const REQUIRED_NI_EVENTS: &[&str] = &[
    "ni_secret_mutation_verified",
    "ni_order_permutation_verified",
    "ni_oom_channel_checked",
    "ni_suppressed_group_verified",
];

pub const REQUIRED_FAULT_EVENTS: &[&str] = &[
    "fault_stage_create",
    "fault_commit_rename",
    "fault_ledger_append_write",
    "fault_ledger_append_sync",
    "fault_ledger_partial_write",
    "fault_memory_reserve",
    "torn_ledger_fail_closed",
    "ledger_resume_used",
    "idempotency_replay_hit",
];

pub fn run_vopr(cfg: &VoprConfig) -> Result<VoprSummary, VoprFailure> {
    let mut aggregate = SimReport::default();

    for offset in 0..cfg.seeds {
        let seed = cfg.start_seed.wrapping_add(offset);
        let scenario = generate_scenario(seed, None);

        if matches!(cfg.suite, VoprSuite::All | VoprSuite::Diff) {
            let scope = SimScope::observe_only();
            let res = run_diff_scenario(&scenario, cfg.lean_bin.as_deref(), cfg.pg_uri.as_deref());
            aggregate.merge(&scope.finish());
            if let Err(msg) = res {
                return Err(build_scenario_failure(
                    seed,
                    "diff",
                    msg,
                    &scenario,
                    cfg.shrink,
                    |cand| {
                        run_diff_scenario(cand, cfg.lean_bin.as_deref(), cfg.pg_uri.as_deref())
                            .is_err()
                    },
                ));
            }
        }

        if matches!(cfg.suite, VoprSuite::All | VoprSuite::NonInterference) {
            let scope = SimScope::observe_only();
            let res = run_ni_scenario(&scenario);
            aggregate.merge(&scope.finish());
            if let Err(msg) = res {
                return Err(build_scenario_failure(
                    seed,
                    "noninterference",
                    msg,
                    &scenario,
                    cfg.shrink,
                    |cand| run_ni_scenario(cand).is_err(),
                ));
            }
        }

        if matches!(cfg.suite, VoprSuite::All | VoprSuite::Fault)
            && let Err(msg) = run_fault_seed(seed, &mut aggregate)
        {
            return Err(VoprFailure {
                seed,
                engine: "fault",
                message: msg,
                shrunk_dana: None,
                shrunk_facts: None,
                shrunk_dims: None,
            });
        }
    }

    if cfg.require_coverage {
        verify_required_coverage(cfg, &aggregate)?;
    }

    Ok(VoprSummary {
        seeds_run: cfg.seeds,
        report: aggregate,
    })
}

fn verify_required_coverage(cfg: &VoprConfig, report: &SimReport) -> Result<(), VoprFailure> {
    let mut missing = Vec::new();
    if matches!(cfg.suite, VoprSuite::All | VoprSuite::Diff) {
        for &tag in REQUIRED_DIFF_EVENTS {
            if report.event_count(tag) == 0 {
                missing.push(tag);
            }
        }
        if cfg.lean_bin.is_some() && report.event_count("lean_differential_checked") == 0 {
            missing.push("lean_differential_checked");
        }
        if cfg.pg_uri.is_some() {
            if report.event_count("postgres_live_pushdown_verified") == 0 {
                missing.push("postgres_live_pushdown_verified");
            }
            if report.event_count("sql_pushdown_executed") == 0 {
                missing.push("sql_pushdown_executed");
            }
        }
    }
    if matches!(cfg.suite, VoprSuite::All | VoprSuite::NonInterference) {
        for &tag in REQUIRED_NI_EVENTS {
            if report.event_count(tag) == 0 {
                missing.push(tag);
            }
        }
    }
    if matches!(cfg.suite, VoprSuite::All | VoprSuite::Fault) {
        for &tag in REQUIRED_FAULT_EVENTS {
            if report.event_count(tag) == 0 {
                missing.push(tag);
            }
        }
    }
    if !missing.is_empty() {
        return Err(VoprFailure {
            seed: cfg.start_seed,
            engine: "coverage",
            message: format!(
                "sometimes! coverage gate failed — 0 hits for rare events: {}",
                missing.join(", ")
            ),
            shrunk_dana: None,
            shrunk_facts: None,
            shrunk_dims: None,
        });
    }
    Ok(())
}

fn build_scenario_failure<F>(
    seed: u64,
    engine: &'static str,
    message: String,
    scenario: &Scenario,
    shrink: bool,
    predicate: F,
) -> VoprFailure
where
    F: FnMut(&Scenario) -> bool,
{
    if shrink {
        let minimal = shrink_scenario(scenario, predicate);
        let rendered = render_file_scenario(&minimal);
        VoprFailure {
            seed,
            engine,
            message,
            shrunk_dana: Some(rendered.dana_src),
            shrunk_facts: Some(minimal.facts.len()),
            shrunk_dims: Some(minimal.dims.len()),
        }
    } else {
        VoprFailure {
            seed,
            engine,
            message,
            shrunk_dana: None,
            shrunk_facts: None,
            shrunk_dims: None,
        }
    }
}
