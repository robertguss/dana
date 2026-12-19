#![forbid(unsafe_code)]

#[path = "common/repo.rs"]
mod repo;

use dana_exec::vopr::{VoprConfig, VoprSuite, run_vopr};
use std::error::Error;

#[test]
fn vopr_ci_smoke_all_engines_with_coverage_gate() -> Result<(), Box<dyn Error>> {
    let lean_candidate = repo::repo_root().join("formal/.lake/build/bin/danacore");
    let lean_bin = lean_candidate.is_file().then_some(lean_candidate);
    let cfg = VoprConfig {
        start_seed: 1,
        seeds: 30,
        suite: VoprSuite::All,
        lean_bin,
        pg_uri: None,
        shrink: true,
        require_coverage: true,
    };
    let summary = run_vopr(&cfg).map_err(|f| {
        let mut msg = format!(
            "VOPR failure [engine={} seed={}]: {}",
            f.engine, f.seed, f.message
        );
        if let Some(dana) = f.shrunk_dana {
            msg.push_str(&format!("\nShrunk reproducer:\n{dana}"));
        }
        msg
    })?;
    assert_eq!(summary.seeds_run, 30);
    assert!(summary.report.event_count("vm_oracle_parity_checked") > 0);
    assert!(summary.report.event_count("ni_secret_mutation_verified") > 0);
    assert!(summary.report.event_count("fault_commit_rename") > 0);
    assert!(summary.report.event_count("torn_ledger_fail_closed") > 0);
    Ok(())
}
