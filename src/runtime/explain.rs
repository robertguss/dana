#![forbid(unsafe_code)]

use crate::frontend::check_source;
use crate::host::lock::{SchemaLock, parse_lock};
use crate::host::policy::{Policy, intersect_policies, parse_policy};
use crate::host::sanitize_display;
use crate::ir::integrity::job_outcome;
use crate::ir::{Adapter, Destination, Label, Op, Program, Trust, hex};
use crate::plan::{StepDecision, analyze_program};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;

pub fn explain_cli(rest: &[String]) -> Result<(), String> {
    let (file, policy, lock) = parse_explain_args(rest)?;
    let bytes =
        fs::read(&file).map_err(|e| format!("failed to read file {}: {e}", file.display()))?;
    let out = explain_source(&bytes, &policy, lock.as_ref())?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

fn parse_explain_args(rest: &[String]) -> Result<(PathBuf, Policy, Option<SchemaLock>), String> {
    let mut policy_paths: Vec<PathBuf> = Vec::new();
    let mut lock_path: Option<PathBuf> = None;
    let mut file: Option<PathBuf> = None;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--policy" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --policy".to_owned())?;
                policy_paths.push(PathBuf::from(val));
            }
            "--lock" => {
                i += 1;
                let val = rest
                    .get(i)
                    .ok_or_else(|| "missing path after --lock".to_owned())?;
                if lock_path.is_some() {
                    return Err("duplicate --lock flag".into());
                }
                lock_path = Some(PathBuf::from(val));
            }
            arg if arg.starts_with('-') => {
                return Err(format!("unknown flag '{arg}' for dana explain"));
            }
            arg => {
                if file.is_some() {
                    return Err(format!("unexpected extra argument '{arg}'"));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }
    let file =
        file.ok_or_else(|| "usage: dana explain [--policy PATH]... [--lock PATH] FILE".to_owned())?;

    let mut all_policy_paths: Vec<PathBuf> = Vec::new();
    if let Some(env_pol) = env::var_os("DANA_POLICY")
        && !env_pol.is_empty()
    {
        all_policy_paths.extend(env::split_paths(&env_pol));
    }
    all_policy_paths.extend(policy_paths);

    if let Some(env_lock) = env::var_os("DANA_LOCK")
        && !env_lock.is_empty()
    {
        let env_lp = PathBuf::from(env_lock);
        match &lock_path {
            Some(cli_lp) if cli_lp != &env_lp => {
                return Err("conflicting --lock flag and DANA_LOCK environment variable".into());
            }
            None => lock_path = Some(env_lp),
            _ => {}
        }
    }

    let mut parsed_policies = Vec::with_capacity(all_policy_paths.len());
    for p in all_policy_paths {
        let bytes =
            fs::read(&p).map_err(|e| format!("failed to read policy {}: {e}", p.display()))?;
        parsed_policies.push(
            parse_policy(&bytes).map_err(|e| format!("policy error in {}: {e}", p.display()))?,
        );
    }
    let policy = intersect_policies(&parsed_policies);

    let lock = if let Some(lp) = lock_path {
        let bytes =
            fs::read(&lp).map_err(|e| format!("failed to read lock {}: {e}", lp.display()))?;
        Some(parse_lock(&bytes).map_err(|e| format!("lock error in {}: {e}", lp.display()))?)
    } else {
        None
    };

    Ok((file, policy, lock))
}

pub fn explain_source(
    bytes: &[u8],
    policy: &Policy,
    lock: Option<&SchemaLock>,
) -> Result<String, String> {
    let unit = check_source(bytes, policy, lock).map_err(|d| {
        let txt = std::str::from_utf8(bytes).ok();
        d.render(txt)
    })?;
    let analysis = analyze_program(&unit.program, lock);
    Ok(render_explain(
        &unit.program,
        &unit.context,
        &unit.digest,
        &analysis,
    ))
}

fn render_explain(
    program: &Program,
    context: &crate::ir::Context,
    digest: &crate::ir::Digest,
    analysis: &crate::plan::PlanAnalysis,
) -> String {
    let mut out = String::new();
    let outcome = job_outcome(program);
    let protected = !outcome.within(&Vec::new());

    let _ = writeln!(out, "digest: {}", hex(digest));
    let _ = writeln!(
        out,
        "outcome: {} ({})",
        fmt_label(&outcome),
        if protected { "protected" } else { "public" }
    );

    out.push_str("\nsources:\n");
    if program.1.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (si, src) in program.1.iter().enumerate() {
            let adapter = match &src.1.0 {
                Adapter::Db(conn, tbl) => format!("db({conn}, \"{}\")", sanitize_display(tbl)),
                Adapter::File(path) => format!("file(\"{}\")", sanitize_display(path)),
                Adapter::Https(host, path, cred, _, _) => {
                    let c = cred.as_deref().map_or_else(
                        || "none".to_owned(),
                        |k| format!("secret(\"{}\")", sanitize_display(k)),
                    );
                    format!(
                        "https(\"{}\", \"{}\", auth={c})",
                        sanitize_display(host),
                        sanitize_display(path)
                    )
                }
            };
            let keys = fmt_keys(&src.3);
            let _ = writeln!(
                out,
                "  s{si} {}: {adapter} row={} order={} keys={keys}",
                sanitize_display(&src.0),
                fmt_label(&src.1.1.1),
                fmt_label(&src.1.1.2)
            );
        }
    }

    out.push_str("\nplan:\n");
    if program.2.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (pi, plan) in program.2.iter().enumerate() {
            let op_desc = fmt_op_static(&plan.1);
            let keys = fmt_keys(&plan.0.3.0);
            let singleton = if plan.0.3.1 { " singleton" } else { "" };
            let exec = match analysis.step_decisions.get(pi) {
                Some(StepDecision::Pushed {
                    group_root,
                    db_conn,
                    dialect,
                }) => format!(
                    "sql-pushdown(group=p{group_root}, db={db_conn}, dialect={})",
                    dialect.as_str()
                ),
                Some(StepDecision::Vm { reason }) => {
                    format!("vm({})", sanitize_display(reason))
                }
                None => "vm".to_owned(),
            };
            let _ = writeln!(
                out,
                "  p{pi}: {op_desc} | row={} order={} outcome={} | keys={keys}{singleton} | {exec}",
                fmt_label(&plan.0.1),
                fmt_label(&plan.0.2),
                fmt_label(&plan.0.4),
            );
        }
    }

    out.push_str("\nsql_pushdown_groups:\n");
    if analysis.groups.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for g in &analysis.groups {
            let steps: Vec<String> = g.pushed_steps.iter().map(|s| format!("p{s}")).collect();
            let _ = writeln!(
                out,
                "  group p{} (db={}, dialect={}, steps=[{}], bound_params={}, post_ops={}):",
                g.root_step,
                g.db_conn,
                g.dialect.as_str(),
                steps.join(", "),
                g.params.len(),
                g.post_ops.len()
            );
            let _ = writeln!(out, "    sql: {}", sanitize_display(&g.sql));
        }
    }

    out.push_str("\nreleases:\n");
    let mut any_release = false;
    for (pi, plan) in program.2.iter().enumerate() {
        let kind = match &plan.1 {
            Op::Redact(_, cols) => Some(("redact", cols.join(","))),
            Op::Pseudonymize(_, col, key, ver) => {
                Some(("pseudonymize", format!("{col} key={key} v={ver}")))
            }
            Op::Groups(_, k, person, mode) => Some((
                "suppression",
                format!("groups min={k} distinct_by={person} mode={mode:?}"),
            )),
            Op::Cells(_, k, person, cols) => Some((
                "suppression",
                format!(
                    "cells min={k} distinct_by={person} cols=[{}]",
                    cols.join(",")
                ),
            )),
            Op::Shuffle(_) => Some(("shuffle", String::new())),
            Op::Declassify(_, col, reason) => Some((
                "declassify",
                format!("{col} reason=\"{}\"", sanitize_display(reason)),
            )),
            _ => None,
        };
        if let Some((reason_kind, detail)) = kind {
            any_release = true;
            let approved: Vec<String> = context
                .4
                .iter()
                .filter(|a| a.0 == pi)
                .map(|a| format!("{} [{}]", sanitize_display(&a.1), a.2.join(", ")))
                .collect();
            let approval_str = if approved.is_empty() {
                "none".to_owned()
            } else {
                approved.join("; ")
            };
            let _ = writeln!(
                out,
                "  p{pi} {reason_kind} ({detail}) | approvals: {approval_str}"
            );
        }
    }
    if !any_release {
        out.push_str("  (none)\n");
    }

    out.push_str("\nsinks:\n");
    if program.3.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (si, sink) in program.3.iter().enumerate() {
            let dest = match &sink.1.0 {
                Destination::Stdout => "stdout".to_owned(),
                Destination::File(path, priv_flag, san_flag) => format!(
                    "file(\"{}\", private={priv_flag}, sanitize_formulas={san_flag})",
                    sanitize_display(path)
                ),
                Destination::DbUpsert(conn, tbl, keys) => format!(
                    "db_upsert({conn}, \"{}\", key=[{}])",
                    sanitize_display(tbl),
                    keys.join(", ")
                ),
            };
            let allows = sink.1.2.join(", ");
            let all_lbl = sink.1.1.all();
            let needs_export = !all_lbl.within(&Vec::new()) || protected;
            let _ = writeln!(
                out,
                "  k{si} {}: {dest} from p{} allows=[{allows}] effective={} export_gate={}",
                sanitize_display(&sink.0),
                sink.2,
                fmt_label(&all_lbl),
                if needs_export {
                    "required"
                } else {
                    "not_required"
                }
            );
        }
    }

    out
}

fn fmt_label(l: &Label) -> String {
    let trust = match l.1 {
        Trust::Trusted => "trusted",
        Trust::Untrusted => "untrusted",
    };
    format!("[{}]:{trust}", l.0.join(","))
}

fn fmt_keys(keys: &[Vec<String>]) -> String {
    if keys.is_empty() {
        return "[]".to_owned();
    }
    let parts: Vec<String> = keys.iter().map(|k| format!("({})", k.join(","))).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_op_static(op: &Op) -> String {
    match op {
        Op::Read(s, arm) => format!("read(s{s}, {arm:?})"),
        Op::Where(j, _) => format!("where(p{j})"),
        Op::Select(j, cols) => format!("select(p{j}, [{}])", cols.join(",")),
        Op::Drop(j, cols) => format!("drop(p{j}, [{}])", cols.join(",")),
        Op::Rename(j, pairs) => {
            let ps: Vec<String> = pairs.iter().map(|(n, o)| format!("{n}<-{o}")).collect();
            format!("rename(p{j}, [{}])", ps.join(","))
        }
        Op::Derive(j, assigns) => {
            let ns: Vec<&str> = assigns.iter().map(|(n, _)| n.as_str()).collect();
            format!("derive(p{j}, [{}])", ns.join(","))
        }
        Op::Sort(j, orders) => format!("sort(p{j}, n={})", orders.len()),
        Op::Limit(j, _) => format!("limit(p{j})"),
        Op::Distinct(j) => format!("distinct(p{j})"),
        Op::Dedupe(j, cols) => format!("dedupe_by(p{j}, [{}])", cols.join(",")),
        Op::Join(kind, a, b, keys) => format!("join({kind:?}, p{a}, p{b}, [{}])", keys.join(",")),
        Op::Union(a, b) => format!("union(p{a}, p{b})"),
        Op::Summarize(j, keys, aggs) => {
            let ns: Vec<&str> = aggs.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "summarize(p{j}, by=[{}], aggs=[{}])",
                keys.join(","),
                ns.join(",")
            )
        }
        Op::Window(j, parts, _, wins) => {
            let ns: Vec<&str> = wins.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "window(p{j}, part=[{}], wins=[{}])",
                parts.join(","),
                ns.join(",")
            )
        }
        Op::Wider(j, n, v, cols) => {
            format!("pivot_wider(p{j}, {n}, {v}, [{}])", cols.join(","))
        }
        Op::Longer(j, cols, n, v) => {
            format!("pivot_longer(p{j}, [{}], {n}, {v})", cols.join(","))
        }
        Op::Redact(j, cols) => format!("redact(p{j}, [{}])", cols.join(",")),
        Op::Pseudonymize(j, col, key, v) => format!("pseudonymize(p{j}, {col}, key={key}, v={v})"),
        Op::Groups(j, k, person, mode) => {
            format!("suppress_small_groups(p{j}, min={k}, distinct_by={person}, mode={mode:?})")
        }
        Op::Cells(j, k, person, cols) => {
            format!(
                "suppress_small_cells(p{j}, min={k}, distinct_by={person}, cols=[{}])",
                cols.join(",")
            )
        }
        Op::Shuffle(j) => format!("shuffle(p{j})"),
        Op::Declassify(j, col, _) => format!("declassify(p{j}, {col})"),
    }
}
