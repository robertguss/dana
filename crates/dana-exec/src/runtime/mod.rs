#![forbid(unsafe_code)]

pub(crate) mod args;
mod db_session;
pub mod dry_run;
mod execute;
pub mod explain;
pub mod fault;
pub mod infer_schema;
pub mod ledger;
mod ledger_codec;
pub mod loader;
mod preflight;
mod redact;
pub mod schema_sync;
mod schema_sync_files;
pub mod sinks;
pub mod versions;

pub use args::{
    DryRunConfig, DurabilityConfig, ExplainArgs, PreviewMode, RunConfig, SourceArgs,
    load_host_policy_and_lock, parse_dry_run_args, parse_explain_args, parse_run_args,
    parse_source_args,
};
pub(crate) use args::{HostConfigKind, read_host_policy_and_lock};
pub use ledger_codec::{ledger_cli, render_ledger_status};
pub use loader::load_entry_workspace;
pub(crate) use redact::{
    build_operator_secret_rules, redact_operator_diagnostic_with, redact_operator_error_with,
};

use dana_core::frontend::check_bundle_with_export;
use dana_core::ir::hex;
use dana_core::ir::integrity::{job_outcome, sink_residual_outcome};
use execute::{ExecuteCtx, execute_checked};
use ledger::{collect_run_budget_targets, is_valid_run_id, validate_idempotency_key};
use preflight::validate_supported_adapters;
use std::io::{self, Write};
use versions::{
    canonical_lock_fallback_sha256, canonical_policy_fallback_sha256, verify_expected_digests,
};

pub fn run_cli(rest: &[String]) -> Result<(), String> {
    let cfg = parse_run_args(rest)?;
    let stdout = io::stdout();
    let mut handle = stdout.lock();
    run_with_config_to_writer(&cfg, true, &mut handle)
}

pub fn run_with_config(cfg: &RunConfig) -> Result<String, String> {
    run_with_config_opts(cfg, true)
}

pub fn run_with_config_to_writer(
    cfg: &RunConfig,
    enable_pushdown: bool,
    out_writer: &mut dyn Write,
) -> Result<(), String> {
    let trailing = run_with_config_inner(cfg, enable_pushdown, Some(out_writer))?;
    if !trailing.is_empty() {
        out_writer
            .write_all(trailing.as_bytes())
            .and_then(|_| out_writer.flush())
            .map_err(|e| format!("write error: {e}"))?;
    }
    Ok(())
}

pub fn run_with_config_opts(cfg: &RunConfig, enable_pushdown: bool) -> Result<String, String> {
    run_with_config_inner(cfg, enable_pushdown, None)
}

fn validate_durability_config(
    cfg: &RunConfig,
    requires_export: bool,
    has_governed_budget: bool,
) -> Result<(), String> {
    if requires_export && !cfg.allow_export {
        return Err("export denied: regulated job requires --allow-export".into());
    }
    if requires_export && cfg.durability.ledger.is_none() {
        return Err("regulated run requires --ledger PATH or DANA_LEDGER".into());
    }
    if has_governed_budget && cfg.durability.ledger.is_none() {
        return Err("release_budget requires --ledger PATH or DANA_LEDGER".into());
    }
    if cfg.durability.resume_run_id.is_some() && cfg.durability.idempotency_key.is_some() {
        return Err("--resume and --idempotency-key cannot be combined".into());
    }
    if cfg.durability.resume_run_id.is_some() && cfg.durability.ledger.is_none() {
        return Err("--resume requires --ledger PATH or DANA_LEDGER".into());
    }
    if cfg.durability.idempotency_key.is_some() && cfg.durability.ledger.is_none() {
        return Err("--idempotency-key requires --ledger PATH or DANA_LEDGER".into());
    }
    if let Some(ref rid) = cfg.durability.resume_run_id
        && !is_valid_run_id(rid)
    {
        return Err("invalid --resume RUN_ID: expected 32 lowercase hex digits".into());
    }
    if let Some(ref key) = cfg.durability.idempotency_key {
        validate_idempotency_key(key)?;
    }
    Ok(())
}

fn run_with_config_inner(
    cfg: &RunConfig,
    enable_pushdown: bool,
    stdout_writer: Option<&mut dyn Write>,
) -> Result<String, String> {
    let secret_rules = build_operator_secret_rules(cfg);
    let bundle = load_entry_workspace(&cfg.file)
        .map_err(|e| redact_operator_error_with(&e, &secret_rules))?;
    let unit = check_bundle_with_export(
        &bundle,
        &cfg.params,
        &cfg.policy,
        cfg.lock.as_ref(),
        cfg.allow_export,
    )
    .map_err(|d| redact_operator_diagnostic_with(&d.render(), &secret_rules))?;

    let upsert_conflict =
        dana_core::frontend::policy::upsert_conflict_outcome(&unit.program, cfg.lock.as_ref());
    let requires_export = !job_outcome(&unit.program)
        .join(&upsert_conflict)
        .within(&Vec::new())
        || !unit.context.approvals.is_empty();
    let sink_withhold_stdout: Vec<bool> = unit
        .program
        .sinks
        .iter()
        .map(|s| {
            !sink_residual_outcome(&unit.program, Some(&unit.context), s.plan)
                .join(&upsert_conflict)
                .within(&Vec::new())
        })
        .collect();
    let run_budget_targets = collect_run_budget_targets(&unit.program);
    let has_governed_budget = run_budget_targets
        .iter()
        .any(|t| !cfg.policy.matching_release_budgets(t).is_empty());
    validate_durability_config(cfg, requires_export, has_governed_budget)?;

    let policy_sha256 = cfg
        .durability
        .policy_sha256
        .clone()
        .unwrap_or_else(|| canonical_policy_fallback_sha256(&cfg.policy));
    let lock_sha256 = cfg
        .durability
        .lock_sha256
        .clone()
        .or_else(|| cfg.lock.as_ref().map(canonical_lock_fallback_sha256));
    let preflight_err = |m: String| {
        let clean = redact_operator_error_with(&m, &secret_rules);
        if requires_export {
            format!("execution failed [stage=preflight]: {clean}")
        } else {
            clean
        }
    };
    verify_expected_digests(
        &policy_sha256,
        lock_sha256.as_deref(),
        cfg.durability.expected_policy_sha256.as_deref(),
        cfg.durability.expected_lock_sha256.as_deref(),
    )
    .map_err(&preflight_err)?;
    validate_supported_adapters(&unit.program, cfg).map_err(&preflight_err)?;
    let ctx = ExecuteCtx {
        program: &unit.program,
        context: &unit.context,
        program_digest: hex(&unit.digest),
        policy_sha256,
        lock_sha256,
        requires_export,
        sink_withhold_stdout: &sink_withhold_stdout,
        enable_pushdown,
        run_budget_targets,
    };
    match execute_checked(cfg, &ctx, stdout_writer) {
        Ok(out) => Ok(out),
        Err(failure) => {
            if requires_export {
                Err(failure.render_operator(&secret_rules))
            } else {
                Err(failure.render_public(&secret_rules))
            }
        }
    }
}
