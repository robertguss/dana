#![forbid(unsafe_code)]

use crate::runtime::ledger::{
    LEDGER_VERSION, LedgerRecord, LedgerRelease, LedgerSinkSpec, PreparedRecord, RunState,
    effective_ledger_path, is_valid_run_id, open_ledger_file, read_ledger_state,
};
use crate::runtime::versions::InputVersion;
use dana_core::firewall::FirewallRules;
use dana_core::frontend::json::{Json, parse as parse_json};
use dana_core::host::is_valid_digest_hex;
use dana_core::ir::quote;
use std::fmt::Write as _;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

pub(crate) fn record_to_json(rec: &LedgerRecord) -> Json {
    match rec {
        LedgerRecord::Prepared(p) => prepared_record_to_json(p),
        LedgerRecord::SinkCommitted {
            run_id,
            ts_utc,
            sink_index,
            sink_name,
            target,
        } => Json::Object(vec![
            ("v".into(), Json::Number(LEDGER_VERSION.to_string())),
            ("event".into(), Json::String("sink_committed".into())),
            ("run_id".into(), Json::String(run_id.clone())),
            ("ts_utc".into(), Json::String(ts_utc.clone())),
            ("sink_index".into(), Json::Number(sink_index.to_string())),
            ("sink_name".into(), Json::String(sink_name.clone())),
            ("target".into(), Json::String(target.clone())),
        ]),
        LedgerRecord::Committed { run_id, ts_utc } => Json::Object(vec![
            ("v".into(), Json::Number(LEDGER_VERSION.to_string())),
            ("event".into(), Json::String("committed".into())),
            ("run_id".into(), Json::String(run_id.clone())),
            ("ts_utc".into(), Json::String(ts_utc.clone())),
        ]),
        LedgerRecord::Failed {
            run_id,
            ts_utc,
            failed_sink,
            stage,
        } => Json::Object(vec![
            ("v".into(), Json::Number(LEDGER_VERSION.to_string())),
            ("event".into(), Json::String("failed".into())),
            ("run_id".into(), Json::String(run_id.clone())),
            ("ts_utc".into(), Json::String(ts_utc.clone())),
            ("failed_sink".into(), opt_string_json(failed_sink)),
            ("stage".into(), Json::String(stage.clone())),
        ]),
    }
}

fn opt_string_json(val: &Option<String>) -> Json {
    match val {
        Some(s) => Json::String(s.clone()),
        None => Json::Null,
    }
}

fn prepared_record_to_json(p: &PreparedRecord) -> Json {
    let releases = p
        .releases
        .iter()
        .map(|r| {
            Json::Object(vec![
                ("sink".into(), Json::String(r.sink.clone())),
                ("plan".into(), Json::Number(r.plan.to_string())),
                ("reason".into(), Json::String(r.reason.clone())),
                (
                    "tags".into(),
                    Json::Array(r.tags.iter().map(|t| Json::String(t.clone())).collect()),
                ),
            ])
        })
        .collect();
    let sinks = p
        .sinks
        .iter()
        .map(|s| {
            Json::Object(vec![
                ("index".into(), Json::Number(s.index.to_string())),
                ("name".into(), Json::String(s.name.clone())),
                ("target".into(), Json::String(s.target.clone())),
                ("staged_sha256".into(), opt_string_json(&s.staged_sha256)),
            ])
        })
        .collect();
    Json::Object(vec![
        ("v".into(), Json::Number(LEDGER_VERSION.to_string())),
        ("event".into(), Json::String("prepared".into())),
        ("run_id".into(), Json::String(p.run_id.clone())),
        ("ts_utc".into(), Json::String(p.ts_utc.clone())),
        (
            "idempotency_key".into(),
            opt_string_json(&p.idempotency_key),
        ),
        (
            "program_digest".into(),
            Json::String(p.program_digest.clone()),
        ),
        (
            "policy_sha256".into(),
            Json::String(p.policy_sha256.clone()),
        ),
        ("lock_sha256".into(), opt_string_json(&p.lock_sha256)),
        (
            "input_versions".into(),
            Json::Array(p.input_versions.iter().map(InputVersion::to_json).collect()),
        ),
        ("releases".into(), Json::Array(releases)),
        (
            "budget_targets".into(),
            Json::Array(
                p.budget_targets
                    .iter()
                    .map(|t| Json::String(t.clone()))
                    .collect(),
            ),
        ),
        ("sinks".into(), Json::Array(sinks)),
    ])
}

pub(crate) fn parse_ledger_record(line: &str) -> Result<LedgerRecord, String> {
    let val = parse_json(line)?;
    let v = json_u64(&val, "v")?;
    if v != LEDGER_VERSION {
        return Err(format!("unsupported ledger record version {v}"));
    }
    let event = json_str(&val, "event")?;
    let run_id = json_str(&val, "run_id")?;
    if !is_valid_run_id(&run_id) {
        return Err("invalid run_id format".into());
    }
    let ts_utc = json_str(&val, "ts_utc")?;
    match event.as_str() {
        "prepared" => parse_prepared_record(&val, run_id, ts_utc),
        "sink_committed" => Ok(LedgerRecord::SinkCommitted {
            run_id,
            ts_utc,
            sink_index: json_usize(&val, "sink_index")?,
            sink_name: json_str(&val, "sink_name")?,
            target: json_str(&val, "target")?,
        }),
        "committed" => Ok(LedgerRecord::Committed { run_id, ts_utc }),
        "failed" => Ok(LedgerRecord::Failed {
            run_id,
            ts_utc,
            failed_sink: json_opt_str(&val, "failed_sink")?,
            stage: json_str(&val, "stage")?,
        }),
        _ => Err(format!("unknown ledger event '{}'", quote(&event))),
    }
}

fn parse_prepared_record(
    val: &Json,
    run_id: String,
    ts_utc: String,
) -> Result<LedgerRecord, String> {
    let idempotency_key = json_opt_str(val, "idempotency_key")?;
    let program_digest = json_str(val, "program_digest")?;
    let policy_sha256 = json_str(val, "policy_sha256")?;
    let lock_sha256 = json_opt_str(val, "lock_sha256")?;
    if !is_valid_digest_hex(&program_digest) || !is_valid_digest_hex(&policy_sha256) {
        return Err("invalid digest hex in prepared record".into());
    }
    if let Some(ref lh) = lock_sha256
        && !is_valid_digest_hex(lh)
    {
        return Err("invalid lock_sha256 hex in prepared record".into());
    }
    let input_versions = json_array(val, "input_versions")?
        .iter()
        .map(InputVersion::from_json)
        .collect::<Result<Vec<_>, _>>()?;
    let releases = json_array(val, "releases")?
        .iter()
        .map(parse_ledger_release)
        .collect::<Result<Vec<_>, _>>()?;
    let budget_targets = json_array(val, "budget_targets")?
        .iter()
        .map(|t| match t {
            Json::String(s) => Ok(s.clone()),
            _ => Err("non-string budget_target".to_owned()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let sinks = json_array(val, "sinks")?
        .iter()
        .map(parse_ledger_sink_spec)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(LedgerRecord::Prepared(PreparedRecord {
        run_id,
        ts_utc,
        idempotency_key,
        program_digest,
        policy_sha256,
        lock_sha256,
        input_versions,
        releases,
        budget_targets,
        sinks,
    }))
}

fn parse_ledger_release(r: &Json) -> Result<LedgerRelease, String> {
    let tags = json_array(r, "tags")?
        .iter()
        .map(|t| match t {
            Json::String(s) => Ok(s.clone()),
            _ => Err("non-string release tag".to_owned()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(LedgerRelease {
        sink: json_str(r, "sink")?,
        plan: json_usize(r, "plan")?,
        reason: json_str(r, "reason")?,
        tags,
    })
}

fn parse_ledger_sink_spec(s: &Json) -> Result<LedgerSinkSpec, String> {
    let staged_sha256 = json_opt_str(s, "staged_sha256")?;
    if let Some(ref sh) = staged_sha256
        && !is_valid_digest_hex(sh)
    {
        return Err("invalid staged_sha256 hex".to_owned());
    }
    Ok(LedgerSinkSpec {
        index: json_usize(s, "index")?,
        name: json_str(s, "name")?,
        target: json_str(s, "target")?,
        staged_sha256,
    })
}

fn json_str(obj: &Json, key: &str) -> Result<String, String> {
    match obj.obj_get(key) {
        Some(Json::String(s)) => Ok(s.clone()),
        _ => Err(format!("missing or invalid string field '{key}'")),
    }
}

fn json_opt_str(obj: &Json, key: &str) -> Result<Option<String>, String> {
    match obj.obj_get(key) {
        Some(Json::Null) => Ok(None),
        Some(Json::String(s)) => Ok(Some(s.clone())),
        _ => Err(format!("missing or invalid optional string field '{key}'")),
    }
}

fn json_u64(obj: &Json, key: &str) -> Result<u64, String> {
    match obj.obj_get(key) {
        Some(Json::Number(n)) => n
            .parse::<u64>()
            .map_err(|_| format!("invalid integer field '{key}'")),
        _ => Err(format!("missing or invalid integer field '{key}'")),
    }
}

fn json_usize(obj: &Json, key: &str) -> Result<usize, String> {
    let v = json_u64(obj, key)?;
    usize::try_from(v).map_err(|_| format!("integer overflow for field '{key}'"))
}

fn json_array<'a>(obj: &'a Json, key: &str) -> Result<&'a [Json], String> {
    match obj.obj_get(key) {
        Some(Json::Array(items)) => Ok(items.as_slice()),
        _ => Err(format!("missing or invalid array field '{key}'")),
    }
}

pub fn ledger_cli(rest: &[String]) -> Result<(), String> {
    let Some(sub) = rest.first().map(String::as_str) else {
        return Err("usage: dana ledger status [--ledger PATH] [--json]".into());
    };
    if sub != "status" {
        return Err("usage: dana ledger status [--ledger PATH] [--json]".into());
    }
    let mut ledger_path: Option<PathBuf> = None;
    let mut json_mode = false;
    let mut i = 1;
    while i < rest.len() {
        match rest[i].as_str() {
            "--ledger" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --ledger".to_owned())?;
                if ledger_path.is_some() {
                    return Err("duplicate --ledger flag".into());
                }
                ledger_path = Some(PathBuf::from(val));
            }
            "--json" => json_mode = true,
            other => {
                return Err(format!(
                    "unknown argument '{}' for dana ledger status",
                    FirewallRules::<Vec<u8>>::default().scrub_error(other)
                ));
            }
        }
        i += 1;
    }
    let Some(path) = effective_ledger_path(ledger_path)? else {
        return Err("dana ledger status requires --ledger PATH or DANA_LEDGER".into());
    };
    let output = render_ledger_status(&path, json_mode)?;
    io::stdout()
        .write_all(output.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

struct LedgerStatusSummary<'a> {
    total_runs: usize,
    committed_runs: usize,
    failed_runs: usize,
    in_progress_runs: usize,
    budget_usage: &'a std::collections::BTreeMap<String, usize>,
    incomplete: Vec<&'a RunState>,
}

pub fn render_ledger_status(path: &Path, json_mode: bool) -> Result<String, String> {
    let (mut file, _) = open_ledger_file(path, false)?;
    file.lock_shared()
        .map_err(|e| format!("failed to lock ledger for reading: {e}"))?;
    let state = read_ledger_state(&mut file)?;
    let mut committed_runs = 0usize;
    let mut failed_runs = 0usize;
    let mut in_progress_runs = 0usize;
    let mut incomplete: Vec<&RunState> = Vec::new();
    for id in &state.run_order {
        if let Some(run) = state.runs.get(id) {
            if run.committed {
                committed_runs += 1;
            } else if run.failed {
                failed_runs += 1;
                incomplete.push(run);
            } else {
                in_progress_runs += 1;
                incomplete.push(run);
            }
        }
    }
    let summary = LedgerStatusSummary {
        total_runs: state.runs.len(),
        committed_runs,
        failed_runs,
        in_progress_runs,
        budget_usage: &state.budget_usage,
        incomplete,
    };
    if json_mode {
        Ok(render_ledger_status_json(&summary))
    } else {
        Ok(render_ledger_status_text(&summary))
    }
}

fn render_ledger_status_json(summary: &LedgerStatusSummary<'_>) -> String {
    let budget_entries: Vec<(String, Json)> = summary
        .budget_usage
        .iter()
        .map(|(k, v)| (k.clone(), Json::Number(v.to_string())))
        .collect();
    let inc_items: Vec<Json> = summary
        .incomplete
        .iter()
        .map(|run| {
            let committed_sinks: Vec<Json> = run
                .prepared
                .sinks
                .iter()
                .filter(|s| run.committed_sinks.contains(&s.index))
                .map(|s| Json::String(s.name.clone()))
                .collect();
            let pending_sinks: Vec<Json> = run
                .prepared
                .sinks
                .iter()
                .filter(|s| !run.committed_sinks.contains(&s.index))
                .map(|s| Json::String(s.name.clone()))
                .collect();
            Json::Object(vec![
                ("run_id".into(), Json::String(run.prepared.run_id.clone())),
                (
                    "status".into(),
                    Json::String(if run.failed { "failed" } else { "in_progress" }.into()),
                ),
                ("ts_utc".into(), Json::String(run.prepared.ts_utc.clone())),
                (
                    "idempotency_key".into(),
                    opt_string_json(&run.prepared.idempotency_key),
                ),
                (
                    "program_digest".into(),
                    Json::String(run.prepared.program_digest.clone()),
                ),
                ("committed_sinks".into(), Json::Array(committed_sinks)),
                ("pending_sinks".into(), Json::Array(pending_sinks)),
                ("failed_sink".into(), opt_string_json(&run.failed_sink)),
            ])
        })
        .collect();
    let root = Json::Object(vec![
        (
            "total_runs".into(),
            Json::Number(summary.total_runs.to_string()),
        ),
        (
            "committed_runs".into(),
            Json::Number(summary.committed_runs.to_string()),
        ),
        (
            "failed_runs".into(),
            Json::Number(summary.failed_runs.to_string()),
        ),
        (
            "in_progress_runs".into(),
            Json::Number(summary.in_progress_runs.to_string()),
        ),
        ("budget_usage".into(), Json::Object(budget_entries)),
        ("incomplete_runs".into(), Json::Array(inc_items)),
    ]);
    let mut s = root.to_json_string();
    s.push('\n');
    s
}

fn render_ledger_status_text(summary: &LedgerStatusSummary<'_>) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "runs: total={} committed={} failed={} in_progress={}",
        summary.total_runs, summary.committed_runs, summary.failed_runs, summary.in_progress_runs
    );
    if !summary.budget_usage.is_empty() {
        out.push_str("budget_usage:\n");
        for (target, count) in summary.budget_usage {
            let _ = writeln!(out, "  {target}: {count}");
        }
    }
    if !summary.incomplete.is_empty() {
        out.push_str("incomplete_runs:\n");
        for run in &summary.incomplete {
            let status = if run.failed { "failed" } else { "in_progress" };
            let committed_names: Vec<&str> = run
                .prepared
                .sinks
                .iter()
                .filter(|s| run.committed_sinks.contains(&s.index))
                .map(|s| s.name.as_str())
                .collect();
            let pending_names: Vec<&str> = run
                .prepared
                .sinks
                .iter()
                .filter(|s| !run.committed_sinks.contains(&s.index))
                .map(|s| s.name.as_str())
                .collect();
            let _ = writeln!(
                out,
                "  run_id={} status={} committed=[{}] pending=[{}]",
                run.prepared.run_id,
                status,
                committed_names.join(","),
                pending_names.join(",")
            );
        }
    }
    out
}
