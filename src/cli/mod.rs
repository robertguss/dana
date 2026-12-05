//! Zero-crate CLI entry point for the `dana` toolchain binary.
//!
//! Subcommands:
//! - `dana check [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--policy FILE] [--json] <FILE...>`
//! - `dana run [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--emit-core] [--json] <FILE> [-- ARGS...]`
//! - `dana dry-run [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--json] <FILE> [-- ARGS...]`
//! - `dana kernel [--host 127.0.0.1] [--port N] [--token TOK] [--ready-file PATH] [--work-dir DIR] [--policy FILE] [--schema-lock FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--show-sensitive TAGS]`
//! - `dana schema-sync --db Name=URI [--db Name2=URI2 ...] [--attach [DB:]schema=PATH]... [--schemas s1,s2,...] [--out schema.lock]`
//! - `dana explain [--dialect sqlite|postgres] [--schema-lock FILE] [--policy FILE] <FILE>`
//! - `dana repl [--policy FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--show-sensitive TAGS] [--eval EXPR]`
//! - `dana vendor pin|verify [--dir PATH]`
//! - `dana test [--oracle] [--policy FILE] [--filter SUBSTR] [PATH...]`
//! - `dana format [--check] <PATH...>`
//! - `dana guide [SECTION]`
//! - `dana infer-schema` / `dana fake`

pub mod diff;
pub mod graduate;
pub mod peek;
pub mod query;
pub mod trace;
pub mod twin;

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{self, BufWriter, Cursor, IsTerminal, Read};
use std::path::{Path, PathBuf};

use crate::attest::{
    AttestationPayload, load_or_generate_keypair, prepare_attestation, sha256_file_hex,
    unix_timestamp_now, verify_artifact_trusted,
};
use crate::base::{
    DiagCode, Diagnostic, Severity, SourceMap, render_diagnostic, render_diagnostics_json,
};
use crate::check::{
    check_resolved, check_resolved_with_lock, expected_vendor_module_rel_path, parse_policy,
    pin_vendor_dir, resolve_path, verify_vendor_dir,
};
use crate::core::syntax::{Ident, Policy, TableTy, TagSet, Ty};
use crate::core::text::print_program;
use crate::db::schema_lock::{
    SchemaLock, SchemaLockFile, format_schema_lock, merge_schema_lock, parse_schema_lock,
};
use crate::db::{SqlDialect, open_connection, parse_attach_spec};
use crate::formats::compress::{AutoEncodeWriter, detect_compression_path, strip_compression_ext};
use crate::formats::fake::{FakeFormat, write_fake_rows};
use crate::formats::infer::{InferFormat, default_schema_name_from_path, infer_schema_from_file};
use crate::formats::json::{JsonValue, to_json_compact};
use crate::formats::parquet::infer_parquet_schema_from_file;
use crate::formats::xlsx::infer_xlsx_schema_from_file;
use crate::kernel::{KernelConfig, run_kernel_blocking};
use crate::lower::lower_program;
use crate::mcp::{McpConfig, run_mcp_stdio_signed};
use crate::oracle::cli::parse_comma_tags;
use crate::plan::{
    bind_exec_plan_sources, bind_lty_in_scope, exec_plan_db_names,
    explain_exec_plan_with_pushdown_scoped,
};
use crate::repl::{ReplConfig, ReplSession, run_repl_reader, run_repl_stdio};
use crate::runtime::{RunConfig, RunResult, run_exec_program, run_program_tests};
use crate::syntax::{format_module, parse_module};
use crate::vm::{VmConfig, run_exec_program_vm, run_program_tests_vm};

/// Authoritative Dana Language Reference v0.7 embedded for offline `dana guide`.
pub const EMBEDDED_GUIDE: &str = include_str!("../../docs/reference/README.md");

const USAGE: &str = "\
dana — fast, private, database-native data language toolchain (v0.7)

USAGE:
  dana <COMMAND> [OPTIONS]

COMMANDS:
  check [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--policy FILE] [--json] <FILE...>
      Parse, type-check, privacy-check, and verify Dana source file(s) (with offline schema.lock).
  run [--threads N] [--memory-limit SIZE] [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--local-http Name=URL|ready:FILE]... [--local-socket Name=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--attest] [--attest-key FILE] [--ephemeral-dev-key] [--emit-core] [--json] <FILE> [-- ARGS...]
      Compile and execute a Dana program's `main` function (vectorized columnar VM + SQL pushdown
      by default; pass `--oracle` for the reference row-by-row engine or `--json` for structured
      JSON output). `Secret(\"name\")` resolves from uppercase environment variable `NAME` (e.g.
      `FERPA_SALT=...` for `Secret(\"ferpa_salt\")`).
  dry-run [--threads N] [--memory-limit SIZE] [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--local-http Name=URL|ready:FILE]... [--local-socket Name=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--json] <FILE> [-- ARGS...]
      Execute strictly read-only, printing redacted WriteTable diffs and suppressing disk/DB/network writes.
  kernel [--host 127.0.0.1] [--port N] [--token TOK] [--ready-file PATH] [--work-dir DIR] [--policy FILE] [--schema-lock FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--show-sensitive TAGS]
      Start a reactive, privacy-redacted loopback HTTP/JSON kernel for notebooks and tooling.
  mcp [--work-dir DIR] [--policy FILE] [--schema-lock FILE] [--db Name=URI]...
      Start the zero-crate JSON-RPC 2.0 MCP privacy-firewall server over stdio.
  schema-sync --db Name=URI [--db Name2=URI2 ...] [--attach [DB:]schema=PATH]... [--schemas s1,s2,...] [--out schema.lock]
      Introspect live SQLite/PostgreSQL databases and update schema.lock while preserving sensitivity tags.
  explain [--dialect sqlite|postgres] [--schema-lock FILE] [--policy FILE] <FILE>
      Show logical/optimized plans, parameterized SQL pushdown, boundary reasons, and sensitivity provenance.
  repl [--policy FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--show-sensitive TAGS] [--eval EXPR]
      Start a safe read-only, privacy-redacted interactive REPL (or run a one-liner via `--eval`).
  peek <SOURCE> [--policy FILE] [--show-sensitive TAGS] [--sheet NAME] [--hive|--no-hive] [--union-by-name] [--eject-out FILE.dana]
      Launch the zero-boilerplate interactive TUI data explorer with auto-PII masking and `e` Eject Button.
  q [--threads N] [--memory-limit SIZE] [--from SOURCE] [--with NAME=SOURCE]... [--format table|csv|jsonl|json|parquet|arrow] [--out PATH] [--policy FILE] [--show-sensitive TAGS] [--hive|--no-hive] [--union-by-name] [--graduate OUT.dana] [SOURCE] [\"<pipeline>\"]
      Run a privacy-checked Dana pipeline directly over files, globs, stdin (`-`), SQLite (`file.db::table`), or Postgres.
  diff [--key .col] [--format terminal|markdown|html|json] [--policy FILE] [--show-sensitive TAGS] [--fail-on-regression] <LEFT> <RIGHT>
      Compare datasets (schema, key rows, KS/PSI statistical drift, privacy regressions) or git revisions (`--git REV1 REV2 -- script.dana`).
  twin [--from SOURCE]... [--db URI] [--fk child.col=parent.col]... [--rows N] [--scale F] [--seed S] [--min-group-size K] [--epsilon E] [--format sqlite|parquet|csv] --out PATH
      Synthesize a privacy-safe, FK-coherent, Gaussian-copula synthetic twin from aggregates only (zero real sensitive rows copied).
  metric eval <FILE> <METRIC> [--inputs JSON] [--db Name=URI] [--attest-key FILE | --ephemeral-dev-key] [--out-receipt PATH]
      Evaluate a checked metric, optionally with an Ed25519 receipt.
  verify <ARTIFACT> [--pubkey HEX_OR_FILE] [--policy FILE] [--json]
      Verify an Ed25519 proof-carrying attestation receipt embedded in Parquet/HTML or sidecar `.dana-receipt.json`.
  trace [--from SOURCE] [--why-dropped col=val] [--blame-null .col] [--watch] [--json] [--policy FILE] [SOURCE] \"<pipeline>\"
      Trace pipeline stage waterfall, pinpoint dropped rows & null origins, or hot-reload incrementally with `--watch`.
  lsp [--work-dir DIR] [--policy FILE] [--schema-lock FILE]
      Start the zero-crate JSON-RPC 2.0 LSP server over stdio (diagnostics, hover, inlay hints, completions, quick-fixes, CodeLens).
  lineage [--format mermaid|html|json|openlineage] [--out FILE] <PATH...>
      Export multi-file column-level lineage and sensitivity-flow graphs.
  index [--json] [PATH...]
      Emit a zero-LLM symbol, schema, key, relation, and sink index for the codebase.
  replay <QUARANTINE.jsonl> --schema-file <FILE.dana> --schema <SchemaName> [--fix col=val]... [--fix-row N:col=val]... [--out PATH] [--json]
      Apply targeted fixes to quarantined rows and re-validate incrementally without re-scanning good rows.
  vendor pin|verify [--dir PATH]
      Pin or verify SHA-256 hashes of pure-by-default vendored modules in `vendor/vendor.lock`.
  test [--oracle] [--oracle-steps N] [--policy FILE] [--filter SUBSTR] [PATH...]
      Run all inline `examples` and `test` blocks across file(s) or directory.
  format [--check] <PATH...>
      Format Dana source file(s) canonically with 2-space indentation.
  guide [SECTION]
      Print the embedded Dana Language Reference (optionally filtered by section).
  infer-schema <DATA_FILE> [--name Schema] [--sample-rows N] [--format csv|tsv|jsonl|parquet|xlsx] [--sheet NAME] [--hints]
      Infer a typed Dana schema from CSV/TSV/JSONL/Parquet/XLSX (supports .gz and .zst transparently).
  fake <FILE.dana> [--schema Name] [--rows N] [--seed S] [--format csv|tsv|jsonl] [--out PATH]
      Generate deterministic synthetic constraint-satisfying test data.
  --version, -V
      Show the `dana` toolchain version.
  help, --help, -h
      Show this help message.
";

/// Run the `dana` CLI with process arguments (excluding `argv[0]`), returning an exit code.
#[must_use]
pub fn run_cli(args: &[String]) -> i32 {
    let Some(cmd) = args.first() else {
        eprint!("{USAGE}");
        return 2;
    };
    let rest = &args[1..];
    match cmd.as_str() {
        "help" | "--help" | "-h" => {
            print!("{USAGE}");
            0
        }
        "--version" | "-V" => {
            println!("dana v{}", env!("CARGO_PKG_VERSION"));
            0
        }
        "guide" => cmd_guide(rest),
        "format" => cmd_format(rest),
        "check" => cmd_check(rest),
        "test" => cmd_test(rest),
        "run" => cmd_run_impl(rest, false),
        "dry-run" => cmd_run_impl(rest, true),
        "schema-sync" => cmd_schema_sync(rest),
        "explain" => cmd_explain(rest),
        "repl" => cmd_repl(rest),
        "peek" => peek::cmd_peek(rest),
        "q" => query::cmd_query(rest),
        "diff" => diff::cmd_diff(rest),
        "twin" => twin::cmd_twin(rest),
        "verify" => cmd_verify(rest),
        "metric" => cmd_metric(rest),
        "trace" => trace::cmd_trace(rest),
        "lsp" => cmd_lsp(rest),
        "lineage" => cmd_lineage(rest),
        "index" => cmd_index(rest),
        "replay" => cmd_replay(rest),
        "kernel" => cmd_kernel(rest),
        "mcp" => cmd_mcp(rest),
        "vendor" => cmd_vendor(rest),
        "infer-schema" => cmd_infer_schema(rest),
        "fake" => cmd_fake(rest),
        other if std::env::current_dir().is_ok_and(|cwd| query::is_source_arg(other, &cwd)) => {
            peek::cmd_peek(args)
        }
        other => {
            eprintln!("dana: unknown command `{other}`\n\n{USAGE}");
            2
        }
    }
}

fn cmd_guide(args: &[String]) -> i32 {
    if args.len() == 1 && matches!(args[0].as_str(), "--help" | "-h") {
        println!("usage: dana guide [SECTION]");
        return 0;
    }
    if args.is_empty() {
        print!("{EMBEDDED_GUIDE}");
        return 0;
    }
    let query = args.join(" ").to_ascii_lowercase();
    let mut sections: Vec<(String, String)> = Vec::new();
    let mut cur_heading = String::new();
    let mut cur_body = String::new();
    for line in EMBEDDED_GUIDE.lines() {
        if line.starts_with("## ") {
            if !cur_heading.is_empty() {
                sections.push((cur_heading, cur_body));
            }
            cur_heading = line.to_string();
            cur_body = format!("{line}\n");
        } else if !cur_heading.is_empty() {
            cur_body.push_str(line);
            cur_body.push('\n');
        }
    }
    if !cur_heading.is_empty() {
        sections.push((cur_heading, cur_body));
    }

    let mut matched: Vec<&str> = sections
        .iter()
        .filter(|(h, _)| h.to_ascii_lowercase().contains(&query))
        .map(|(_, body)| body.as_str())
        .collect();
    if matched.is_empty() {
        matched = sections
            .iter()
            .filter(|(_, body)| body.to_ascii_lowercase().contains(&query))
            .map(|(_, body)| body.as_str())
            .collect();
    }
    if matched.is_empty() {
        eprintln!("dana guide: no section matching `{query}`");
        return 1;
    }
    for (idx, body) in matched.iter().enumerate() {
        if idx > 0 {
            println!();
        }
        print!("{body}");
    }
    0
}

fn cmd_format(args: &[String]) -> i32 {
    use std::io::Read as _;

    let mut check_only = false;
    let mut from_stdin = false;
    let mut to_stdout = false;
    let mut json_out = false;
    let mut paths = Vec::new();
    for a in args {
        if matches!(a.as_str(), "--help" | "-h") {
            println!("usage: dana format [--check] [--stdin] [--stdout] [--json] [PATH...]");
            return 0;
        } else if a == "--check" {
            check_only = true;
        } else if a == "--stdin" {
            from_stdin = true;
        } else if a == "--stdout" {
            to_stdout = true;
        } else if a == "--json" {
            json_out = true;
        } else if a.starts_with('-') {
            eprintln!("dana format: unknown flag `{a}`");
            return 2;
        } else {
            paths.push(PathBuf::from(a));
        }
    }
    if from_stdin {
        let mut src = String::new();
        if let Err(e) = io::stdin().read_to_string(&mut src) {
            eprintln!("dana format: cannot read stdin: {e}");
            return 2;
        }
        let mut sm = SourceMap::new();
        let fid = sm.add_file("<stdin>".to_string(), src.clone());
        let module = match parse_module(fid, &src) {
            Ok(m) => m,
            Err(d) => {
                if json_out {
                    println!("{}", render_diagnostics_json(&[d], &sm));
                } else {
                    eprint!("{}", render_diagnostic(&d, &sm));
                }
                return 1;
            }
        };
        let formatted = format_module(&module);
        let changed = formatted != src;
        if check_only {
            if json_out {
                println!(
                    "{}",
                    to_json_compact(&JsonValue::Object(vec![
                        ("ok".to_string(), JsonValue::Bool(!changed)),
                        ("changed".to_string(), JsonValue::Bool(changed)),
                    ]))
                );
            } else if changed {
                eprintln!("would reformat <stdin>");
                eprint!("{}", render_format_diff(&src, &formatted));
            }
            return if changed { 1 } else { 0 };
        }
        print!("{formatted}");
        return 0;
    }

    if paths.is_empty() {
        eprintln!("dana format: provide at least one `.dana` file or directory (or `--stdin`)");
        return 2;
    }
    let files = match expand_dana_paths(&paths) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("dana format: {e}");
            return 2;
        }
    };

    let mut sm = SourceMap::new();
    let mut changed_files: Vec<String> = Vec::new();
    for path in files {
        let src = match fs::read_to_string(&path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("dana format: cannot read `{}`: {e}", path.display());
                return 2;
            }
        };
        let fid = sm.add_file(path.display().to_string(), src.clone());
        let module = match parse_module(fid, &src) {
            Ok(m) => m,
            Err(d) => {
                if json_out {
                    println!("{}", render_diagnostics_json(&[d], &sm));
                } else {
                    eprint!("{}", render_diagnostic(&d, &sm));
                }
                return 1;
            }
        };
        let formatted = format_module(&module);
        if to_stdout {
            print!("{formatted}");
            continue;
        }
        if formatted != src {
            changed_files.push(path.display().to_string());
            if check_only {
                if !json_out {
                    eprintln!("would reformat {}", path.display());
                    eprint!("{}", render_format_diff(&src, &formatted));
                }
            } else if let Err(e) = fs::write(&path, formatted) {
                eprintln!("dana format: cannot write `{}`: {e}", path.display());
                return 2;
            }
        }
    }
    if json_out {
        println!(
            "{}",
            to_json_compact(&JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(changed_files.is_empty())),
                ("check".to_string(), JsonValue::Bool(check_only)),
                (
                    "changed_files".to_string(),
                    JsonValue::Array(changed_files.iter().cloned().map(JsonValue::Str).collect()),
                ),
            ]))
        );
    }
    if check_only && !changed_files.is_empty() {
        1
    } else {
        0
    }
}

const MAX_FORMAT_DIFF_LINES: usize = 40;
const MAX_LCS_CELLS: usize = 250_000;

#[derive(Clone, Copy)]
enum FormatDiffOp {
    Equal(usize, usize),
    Delete(usize),
    Insert(usize),
}

/// Render a compact, line-numbered diff between an unformatted file (`actual`) and its
/// canonical `dana format` output (`expected`), capped cleanly at 40 changed lines.
#[must_use]
pub fn render_format_diff(actual: &str, expected: &str) -> String {
    if actual == expected {
        return String::new();
    }

    let a_lines: Vec<&str> = actual.lines().collect();
    let b_lines: Vec<&str> = expected.lines().collect();
    if a_lines == b_lines {
        if !actual.ends_with('\n') && expected.ends_with('\n') {
            return "  (missing trailing newline)\n".to_string();
        }
        if actual.contains("\r\n") && !expected.contains("\r\n") {
            return "  (CRLF line endings; canonical format uses LF)\n".to_string();
        }
        return "  (trailing newline/whitespace differs)\n".to_string();
    }

    let mut prefix = 0usize;
    while prefix < a_lines.len() && prefix < b_lines.len() && a_lines[prefix] == b_lines[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < a_lines.len() - prefix
        && suffix < b_lines.len() - prefix
        && a_lines[a_lines.len() - 1 - suffix] == b_lines[b_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let a_mid = &a_lines[prefix..a_lines.len() - suffix];
    let b_mid = &b_lines[prefix..b_lines.len() - suffix];
    let ops = compute_format_diff_ops(a_mid, b_mid, prefix);

    let total_changed = ops
        .iter()
        .filter(|op| !matches!(op, FormatDiffOp::Equal(_, _)))
        .count();
    let num_w = a_lines.len().max(b_lines.len()).max(1).to_string().len();

    let mut out = String::new();
    let mut printed = 0usize;
    let mut idx = 0usize;
    let mut cur_a = prefix + 1;
    let mut cur_b = prefix + 1;

    while idx < ops.len() && printed < MAX_FORMAT_DIFF_LINES {
        match ops[idx] {
            FormatDiffOp::Equal(al, bl) => {
                cur_a = al + 1;
                cur_b = bl + 1;
                idx += 1;
            }
            FormatDiffOp::Delete(_) | FormatDiffOp::Insert(_) => {
                let hunk_a_start = cur_a;
                let hunk_b_start = cur_b;
                let mut dels = Vec::new();
                let mut ins = Vec::new();
                while idx < ops.len() {
                    match ops[idx] {
                        FormatDiffOp::Delete(al) => {
                            dels.push(al);
                            cur_a = al + 1;
                            idx += 1;
                        }
                        FormatDiffOp::Insert(bl) => {
                            ins.push(bl);
                            cur_b = bl + 1;
                            idx += 1;
                        }
                        FormatDiffOp::Equal(_, _) => break,
                    }
                }
                let _ = writeln!(
                    out,
                    "  @@ -{hunk_a_start},{} +{hunk_b_start},{} @@",
                    dels.len(),
                    ins.len()
                );
                for ln in dels {
                    if printed >= MAX_FORMAT_DIFF_LINES {
                        break;
                    }
                    let _ = writeln!(out, "  {ln:>num_w$} - {}", a_lines[ln - 1]);
                    printed += 1;
                }
                for ln in ins {
                    if printed >= MAX_FORMAT_DIFF_LINES {
                        break;
                    }
                    let _ = writeln!(out, "  {ln:>num_w$} + {}", b_lines[ln - 1]);
                    printed += 1;
                }
            }
        }
    }

    if total_changed > printed {
        let more = total_changed - printed;
        let noun = if more == 1 { "line" } else { "lines" };
        let _ = writeln!(out, "  ... ({more} more differing {noun})");
    } else if !actual.ends_with('\n') && expected.ends_with('\n') {
        out.push_str("  (missing trailing newline)\n");
    }

    out
}

fn compute_format_diff_ops(a_mid: &[&str], b_mid: &[&str], prefix: usize) -> Vec<FormatDiffOp> {
    let m = a_mid.len();
    let n = b_mid.len();
    if m.saturating_mul(n) <= MAX_LCS_CELLS {
        let stride = n + 1;
        let mut dp = vec![0u32; (m + 1) * stride];
        for i in (0..m).rev() {
            for j in (0..n).rev() {
                dp[i * stride + j] = if a_mid[i] == b_mid[j] {
                    dp[(i + 1) * stride + (j + 1)] + 1
                } else {
                    dp[(i + 1) * stride + j].max(dp[i * stride + (j + 1)])
                };
            }
        }
        let mut ops = Vec::with_capacity(m.max(n));
        let mut i = 0usize;
        let mut j = 0usize;
        while i < m && j < n {
            if a_mid[i] == b_mid[j] {
                ops.push(FormatDiffOp::Equal(prefix + i + 1, prefix + j + 1));
                i += 1;
                j += 1;
            } else if dp[(i + 1) * stride + j] >= dp[i * stride + (j + 1)] {
                ops.push(FormatDiffOp::Delete(prefix + i + 1));
                i += 1;
            } else {
                ops.push(FormatDiffOp::Insert(prefix + j + 1));
                j += 1;
            }
        }
        while i < m {
            ops.push(FormatDiffOp::Delete(prefix + i + 1));
            i += 1;
        }
        while j < n {
            ops.push(FormatDiffOp::Insert(prefix + j + 1));
            j += 1;
        }
        return ops;
    }

    // Linear-space fallback for very large differing spans.
    let mut ops = Vec::with_capacity(m + n);
    let shared = m.min(n);
    for k in 0..shared {
        if a_mid[k] == b_mid[k] {
            ops.push(FormatDiffOp::Equal(prefix + k + 1, prefix + k + 1));
        } else {
            ops.push(FormatDiffOp::Delete(prefix + k + 1));
            ops.push(FormatDiffOp::Insert(prefix + k + 1));
        }
    }
    for k in shared..m {
        ops.push(FormatDiffOp::Delete(prefix + k + 1));
    }
    for k in shared..n {
        ops.push(FormatDiffOp::Insert(prefix + k + 1));
    }
    ops
}

fn cmd_check(args: &[String]) -> i32 {
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut db_specs: Vec<(String, String)> = Vec::new();
    let mut sqlite_attachments: Vec<(Option<String>, String, String)> = Vec::new();
    let mut json_out = false;
    let mut files = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--db=") {
            match parse_db_binding(val) {
                Ok(pair) => db_specs.push(pair),
                Err(e) => {
                    eprintln!("dana check: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--attach=") {
            match crate::db::parse_attach_spec(val) {
                Ok(spec) => sqlite_attachments.push(spec),
                Err(e) => {
                    eprintln!("dana check: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--policy" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana check: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(p));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana check: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(p));
                }
                "--db" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana check: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(raw) {
                        Ok(pair) => db_specs.push(pair),
                        Err(e) => {
                            eprintln!("dana check: {e}");
                            return 2;
                        }
                    }
                }
                "--attach" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana check: `--attach` requires `[DB:]schema=PATH`");
                        return 2;
                    };
                    match crate::db::parse_attach_spec(raw) {
                        Ok(spec) => sqlite_attachments.push(spec),
                        Err(e) => {
                            eprintln!("dana check: {e}");
                            return 2;
                        }
                    }
                }
                "--json" => json_out = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana check [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--policy FILE] [--json] <FILE...>"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana check: unknown flag `{flag}`");
                    return 2;
                }
                path => files.push(PathBuf::from(path)),
            }
        }
        i += 1;
    }
    if files.is_empty() {
        eprintln!("dana check: provide at least one `.dana` file");
        return 2;
    }
    let expanded = match expand_dana_paths(&files) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("dana check: {e}");
            return 2;
        }
    };

    let live_dbs: Result<Vec<crate::db::schema_lock::LockedDb>, Diagnostic> = if db_specs.is_empty()
    {
        Ok(Vec::new())
    } else {
        let mut dbs = Vec::with_capacity(db_specs.len());
        for (db_name, uri) in &db_specs {
            let introspected = open_connection(uri).and_then(|mut c| {
                if c.dialect() == SqlDialect::Sqlite {
                    for (filter, schema, path) in &sqlite_attachments {
                        if filter.is_none() || filter.as_deref() == Some(db_name.as_str()) {
                            c.attach_database(schema, path)?;
                        }
                    }
                }
                c.introspect_schema(db_name)
            });
            match introspected {
                Ok(locked_db) => dbs.push(locked_db),
                Err(e) => {
                    let diag = Diagnostic::error(
                        DiagCode::IoError,
                        format!("live DB introspection failed for `{db_name}`: {e}"),
                    );
                    if json_out {
                        println!("{}", render_diagnostics_json(&[diag], &SourceMap::new()));
                    } else {
                        eprint!("{}", render_diagnostic(&diag, &SourceMap::new()));
                    }
                    return 1;
                }
            }
        }
        Ok(dbs)
    };
    let live_dbs = live_dbs.unwrap_or_default();

    let mut sm = SourceMap::new();
    let mut all_diags = Vec::new();
    let mut tiers = Vec::new();
    for path in expanded {
        let policy = match load_policy_for(&path, policy_path.as_deref(), &mut sm) {
            Ok(p) => p,
            Err(d) => {
                all_diags.push(d);
                continue;
            }
        };
        let base_lock = match load_schema_lock_for(&path, lock_path.as_deref()) {
            Ok(l) => l,
            Err(d) => {
                all_diags.push(d);
                continue;
            }
        };
        let effective_lock = if live_dbs.is_empty() {
            base_lock
        } else {
            let mut merged = base_lock.unwrap_or_default();
            for ldb in &live_dbs {
                let live_schemas: std::collections::HashSet<&str> = ldb
                    .tables
                    .iter()
                    .filter_map(|t| t.name.split_once('.').map(|(s, _)| s))
                    .collect();
                let preserved_unattached: Vec<crate::db::schema_lock::LockedTable> = merged
                    .find_db(&ldb.name)
                    .map(|existing_db| {
                        existing_db
                            .tables
                            .iter()
                            .filter(|t| {
                                t.name
                                    .split_once('.')
                                    .is_some_and(|(s, _)| !live_schemas.contains(s))
                            })
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default();
                let mut combined = ldb.clone();
                combined.tables.extend(preserved_unattached);
                let (next_lock, _) = merge_schema_lock(&merged, &combined);
                merged = next_lock;
            }
            Some(merged)
        };
        match resolve_path(&path, policy, &mut sm) {
            Ok(resolved) => {
                match check_resolved_with_lock(&resolved, &sm, effective_lock.as_ref()) {
                    Ok(checked) => {
                        all_diags.extend(checked.warnings.iter().cloned());
                        match lower_program(checked) {
                            Ok(lowered) if json_out => {
                                tiers.push(to_json_compact(&JsonValue::Object(vec![
                                    ("code".to_string(), JsonValue::Str("tier".to_string())),
                                    ("severity".to_string(), JsonValue::Str("info".to_string())),
                                    (
                                        "message".to_string(),
                                        JsonValue::Str(lowered.tier_summary()),
                                    ),
                                    (
                                        "file".to_string(),
                                        JsonValue::Str(path.display().to_string()),
                                    ),
                                    (
                                        "formal_tier".to_string(),
                                        JsonValue::Str(lowered.formal_tier().to_string()),
                                    ),
                                    (
                                        "outside_core_reason".to_string(),
                                        lowered
                                            .outside_core_reason
                                            .map_or(JsonValue::Null, JsonValue::Str),
                                    ),
                                ])))
                            }
                            Ok(lowered) => {
                                println!("{}: {}", path.display(), lowered.tier_summary());
                            }
                            Err(d) => all_diags.push(d),
                        }
                    }
                    Err(ds) => all_diags.extend(ds),
                }
            }
            Err(ds) => all_diags.extend(ds),
        }
    }

    if json_out {
        let diags_json = render_diagnostics_json(&all_diags, &sm);
        let diags = diags_json
            .strip_prefix('[')
            .and_then(|rest| rest.strip_suffix(']'))
            .filter(|inner| !inner.is_empty());
        let entries: Vec<&str> = diags
            .into_iter()
            .chain(tiers.iter().map(String::as_str))
            .collect();
        println!("[{}]", entries.join(","));
    } else {
        for d in &all_diags {
            eprint!("{}", render_diagnostic(d, &sm));
        }
    }
    if all_diags.iter().any(|d| d.severity() == Severity::Error) {
        1
    } else {
        0
    }
}

fn parse_positive_usize_flag(cmd_name: &str, flag: &str, raw: &str) -> Result<usize, String> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "{cmd_name}: `{flag}` requires a positive integer, got `{raw}`"
        ));
    }
    let parsed: usize = raw
        .parse()
        .map_err(|_| format!("{cmd_name}: `{flag}` value `{raw}` overflows step counter"))?;
    if parsed == 0 {
        return Err(format!("{cmd_name}: `{flag}` must be at least 1"));
    }
    Ok(parsed)
}

pub(crate) fn parse_memory_limit(raw: &str) -> Result<usize, String> {
    let end = raw.find(|c: char| !c.is_ascii_digit()).unwrap_or(raw.len());
    let scale = match raw[end..].to_ascii_lowercase().as_str() {
        "" | "b" => 1,
        "k" | "kb" | "kib" => 1 << 10,
        "m" | "mb" | "mib" => 1 << 20,
        "g" | "gb" | "gib" => 1 << 30,
        _ => return Err("expected a positive size in bytes, KiB, MiB, or GiB".to_string()),
    };
    raw[..end]
        .parse::<usize>()
        .ok()
        .and_then(|n| n.checked_mul(scale))
        .filter(|&n| n > 0)
        .ok_or_else(|| "expected a positive size in bytes, KiB, MiB, or GiB".to_string())
}

fn cmd_test(args: &[String]) -> i32 {
    let mut use_oracle = false;
    let mut oracle_steps: Option<usize> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut filter: Option<String> = None;
    let mut json_out = false;
    let mut junit_out = false;
    let mut paths = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--oracle-steps=") {
            if oracle_steps.is_some() {
                eprintln!("dana test: duplicate `--oracle-steps` flag");
                return 2;
            }
            match parse_positive_usize_flag("dana test", "--oracle-steps", val) {
                Ok(n) => oracle_steps = Some(n),
                Err(e) => {
                    eprintln!("{e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--filter=") {
            filter = Some(val.to_string());
        } else {
            match arg {
                "--oracle" => use_oracle = true,
                "--json" => json_out = true,
                "--junit" => junit_out = true,
                "--oracle-steps" => {
                    if oracle_steps.is_some() {
                        eprintln!("dana test: duplicate `--oracle-steps` flag");
                        return 2;
                    }
                    i += 1;
                    let Some(val) = args.get(i) else {
                        eprintln!("dana test: `--oracle-steps` requires a positive integer");
                        return 2;
                    };
                    match parse_positive_usize_flag("dana test", "--oracle-steps", val) {
                        Ok(n) => oracle_steps = Some(n),
                        Err(e) => {
                            eprintln!("{e}");
                            return 2;
                        }
                    }
                }
                "--policy" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana test: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(p));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana test: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(p));
                }
                "--filter" => {
                    i += 1;
                    let Some(f) = args.get(i) else {
                        eprintln!("dana test: `--filter` requires a pattern");
                        return 2;
                    };
                    filter = Some(f.clone());
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana test [--oracle] [--oracle-steps N] [--policy FILE] [--schema-lock FILE] [--filter SUBSTR] [--json] [--junit] [PATH...]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana test: unknown flag `{flag}`");
                    return 2;
                }
                p => paths.push(PathBuf::from(p)),
            }
        }
        i += 1;
    }
    if paths.is_empty() {
        paths.push(PathBuf::from("."));
    }
    let files = match expand_dana_paths(&paths) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("dana test: {e}");
            return 2;
        }
    };

    let mut sm = SourceMap::new();
    let mut total = 0usize;
    let mut failed = 0usize;
    let mut records: Vec<(String, String, bool, Option<String>)> = Vec::new();
    let def_cfg = RunConfig::default();
    let cfg = RunConfig {
        fuel: oracle_steps.unwrap_or(def_cfg.fuel),
        ..def_cfg
    };
    let vm_cfg = VmConfig::default();

    for path in files {
        let p_str = path.display().to_string();
        let policy = match load_policy_for(&path, policy_path.as_deref(), &mut sm) {
            Ok(p) => p,
            Err(d) => {
                let msg = render_diagnostic(&d, &sm);
                if !json_out && !junit_out {
                    eprint!("{msg}");
                }
                total += 1;
                failed += 1;
                records.push((p_str, "<policy>".to_string(), false, Some(msg)));
                continue;
            }
        };
        let schema_lock = match load_schema_lock_for(&path, lock_path.as_deref()) {
            Ok(l) => l,
            Err(d) => {
                let msg = render_diagnostic(&d, &sm);
                if !json_out && !junit_out {
                    eprint!("{msg}");
                }
                total += 1;
                failed += 1;
                records.push((p_str, "<schema.lock>".to_string(), false, Some(msg)));
                continue;
            }
        };
        let resolved = match resolve_path(&path, policy, &mut sm) {
            Ok(r) => r,
            Err(ds) => {
                let msg: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
                if !json_out && !junit_out {
                    eprint!("{msg}");
                }
                total += 1;
                failed += 1;
                records.push((p_str, "<resolve>".to_string(), false, Some(msg)));
                continue;
            }
        };
        let checked = match check_resolved_with_lock(&resolved, &sm, schema_lock.as_ref()) {
            Ok(c) => c,
            Err(ds) => {
                let msg: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
                if !json_out && !junit_out {
                    eprint!("{msg}");
                }
                total += 1;
                failed += 1;
                records.push((p_str, "<check>".to_string(), false, Some(msg)));
                continue;
            }
        };
        if !json_out && !junit_out {
            for w in &checked.warnings {
                eprint!("{}", render_diagnostic(w, &sm));
            }
        }
        let lowered = match lower_program(checked) {
            Ok(l) => l,
            Err(d) => {
                let msg = render_diagnostic(&d, &sm);
                if !json_out && !junit_out {
                    eprint!("{msg}");
                }
                total += 1;
                failed += 1;
                records.push((p_str, "<lower>".to_string(), false, Some(msg)));
                continue;
            }
        };
        let outcomes = if use_oracle {
            run_program_tests(&lowered.exec, filter.as_deref(), &cfg)
        } else {
            run_program_tests_vm(&lowered.exec, filter.as_deref(), &cfg, &vm_cfg)
        };
        for o in outcomes {
            total += 1;
            if o.passed {
                if !json_out && !junit_out {
                    println!("ok   {} :: {}", path.display(), o.name);
                }
                records.push((p_str.clone(), o.name, true, None));
            } else {
                failed += 1;
                if !json_out && !junit_out {
                    eprintln!(
                        "FAIL {} :: {}: {}",
                        path.display(),
                        o.name,
                        o.message.as_deref().unwrap_or("failed")
                    );
                }
                records.push((p_str.clone(), o.name, false, o.message));
            }
        }
    }

    if json_out {
        let cases: Vec<JsonValue> = records
            .iter()
            .map(|(file, name, passed, msg)| {
                let mut fields = vec![
                    ("file".to_string(), JsonValue::Str(file.clone())),
                    ("name".to_string(), JsonValue::Str(name.clone())),
                    ("passed".to_string(), JsonValue::Bool(*passed)),
                ];
                if let Some(m) = msg {
                    fields.push(("message".to_string(), JsonValue::Str(m.clone())));
                }
                JsonValue::Object(fields)
            })
            .collect();
        println!(
            "{}",
            to_json_compact(&JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(failed == 0)),
                ("total".to_string(), JsonValue::Number(total.to_string())),
                (
                    "passed".to_string(),
                    JsonValue::Number((total - failed).to_string())
                ),
                ("failed".to_string(), JsonValue::Number(failed.to_string())),
                ("tests".to_string(), JsonValue::Array(cases)),
            ]))
        );
    } else if junit_out {
        println!(
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<testsuite name=\"dana\" tests=\"{total}\" failures=\"{failed}\">"
        );
        for (file, name, passed, msg) in &records {
            let cf = xml_attr_esc(file);
            let cn = xml_attr_esc(name);
            if *passed {
                println!("  <testcase classname=\"{cf}\" name=\"{cn}\" />");
            } else {
                let m = xml_attr_esc(msg.as_deref().unwrap_or("failed"));
                println!(
                    "  <testcase classname=\"{cf}\" name=\"{cn}\"><failure message=\"{m}\" /></testcase>"
                );
            }
        }
        println!("</testsuite>");
    } else {
        println!(
            "\ntest result: {}. {} passed; {} failed",
            if failed == 0 { "ok" } else { "FAILED" },
            total - failed,
            failed
        );
    }
    if failed == 0 { 0 } else { 1 }
}

fn xml_attr_esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn cmd_run_impl(args: &[String], dry_run: bool) -> i32 {
    let cmd_name = if dry_run { "dana dry-run" } else { "dana run" };
    let mut use_oracle = false;
    let mut oracle_steps: Option<usize> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut attest = false;
    let mut attest_key_path: Option<PathBuf> = None;
    let mut ephemeral_dev_key = false;
    let mut lock_path: Option<PathBuf> = None;
    let mut db_bindings: HashMap<String, String> = HashMap::new();
    let mut local_http_bindings: HashMap<String, String> = HashMap::new();
    let mut local_socket_bindings: HashMap<String, String> = HashMap::new();
    let mut secret_bindings: HashMap<String, String> = HashMap::new();
    let mut sqlite_attachments: Vec<(Option<String>, String, String)> = Vec::new();
    let mut allow_export = TagSet::empty();
    let mut emit_core = false;
    let mut json_out = false;
    let mut script_path: Option<PathBuf> = None;
    let mut prog_args = Vec::new();
    let mut i = 0;
    let mut max_threads = None;
    let mut memory_limit = None;

    while i < args.len() {
        let arg = args[i].as_str();
        let flag = arg.split_once('=').map_or(arg, |(name, _)| name);
        if matches!(flag, "--threads" | "--memory-limit") {
            let raw = if let Some((_, value)) = arg.split_once('=') {
                Some(value)
            } else {
                i += 1;
                args.get(i).map(String::as_str)
            };
            let result = match (flag, raw) {
                ("--threads", Some(raw)) => {
                    parse_positive_usize_flag(cmd_name, flag, raw).map(|n| max_threads = Some(n))
                }
                ("--memory-limit", Some(raw)) => {
                    parse_memory_limit(raw).map(|n| memory_limit = Some(n))
                }
                _ => Err("missing flag value".to_string()),
            };
            if let Err(e) = result {
                eprintln!("{cmd_name}: {flag}: {e}");
                return 2;
            }
        } else if let Some(val) = arg.strip_prefix("--oracle-steps=") {
            if oracle_steps.is_some() {
                eprintln!("{cmd_name}: duplicate `--oracle-steps` flag");
                return 2;
            }
            match parse_positive_usize_flag(cmd_name, "--oracle-steps", val) {
                Ok(n) => oracle_steps = Some(n),
                Err(e) => {
                    eprintln!("{e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--db=") {
            match parse_db_binding(val) {
                Ok((name, uri)) => {
                    db_bindings.insert(name, uri);
                }
                Err(e) => {
                    eprintln!("{cmd_name}: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--local-http=") {
            match parse_cap_kv_binding(val, "--local-http", "Name=http://127.0.0.1:PORT|ready:FILE")
            {
                Ok((name, target)) => {
                    local_http_bindings.insert(name, target);
                }
                Err(e) => {
                    eprintln!("{cmd_name}: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--local-socket=") {
            match parse_cap_kv_binding(val, "--local-socket", "Name=/path/to/socket.sock") {
                Ok((name, target)) => {
                    local_socket_bindings.insert(name, target);
                }
                Err(e) => {
                    eprintln!("{cmd_name}: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--secret-file=") {
            match read_secret_file_binding(val) {
                Ok((name, secret)) => {
                    secret_bindings.insert(name, secret);
                }
                Err(e) => {
                    eprintln!("{cmd_name}: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--attach=") {
            match crate::db::parse_attach_spec(val) {
                Ok(spec) => sqlite_attachments.push(spec),
                Err(e) => {
                    eprintln!("{cmd_name}: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--attest-key=") {
            attest = true;
            attest_key_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--allow-export=") {
            match parse_comma_tags(val) {
                Ok(tags) => allow_export = allow_export.union(&tags),
                Err(e) => {
                    eprintln!("{cmd_name}: invalid `--allow-export`: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--" => {
                    prog_args.extend(args[i + 1..].iter().cloned());
                    break;
                }
                "--oracle" => use_oracle = true,
                "--oracle-steps" => {
                    if oracle_steps.is_some() {
                        eprintln!("{cmd_name}: duplicate `--oracle-steps` flag");
                        return 2;
                    }
                    i += 1;
                    let Some(val) = args.get(i) else {
                        eprintln!("{cmd_name}: `--oracle-steps` requires a positive integer");
                        return 2;
                    };
                    match parse_positive_usize_flag(cmd_name, "--oracle-steps", val) {
                        Ok(n) => oracle_steps = Some(n),
                        Err(e) => {
                            eprintln!("{e}");
                            return 2;
                        }
                    }
                }
                "--emit-core" if !dry_run => emit_core = true,
                "--json" => json_out = true,
                "--attach" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("{cmd_name}: `--attach` requires `[DB:]schema=PATH`");
                        return 2;
                    };
                    match crate::db::parse_attach_spec(raw) {
                        Ok(spec) => sqlite_attachments.push(spec),
                        Err(e) => {
                            eprintln!("{cmd_name}: {e}");
                            return 2;
                        }
                    }
                }
                "--policy" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("{cmd_name}: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(p));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("{cmd_name}: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(p));
                }
                "--db" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("{cmd_name}: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(raw) {
                        Ok((name, uri)) => {
                            db_bindings.insert(name, uri);
                        }
                        Err(e) => {
                            eprintln!("{cmd_name}: {e}");
                            return 2;
                        }
                    }
                }
                "--local-http" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!(
                            "{cmd_name}: `--local-http` requires `Name=http://127.0.0.1:PORT|ready:FILE`"
                        );
                        return 2;
                    };
                    match parse_cap_kv_binding(
                        raw,
                        "--local-http",
                        "Name=http://127.0.0.1:PORT|ready:FILE",
                    ) {
                        Ok((name, target)) => {
                            local_http_bindings.insert(name, target);
                        }
                        Err(e) => {
                            eprintln!("{cmd_name}: {e}");
                            return 2;
                        }
                    }
                }
                "--local-socket" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!(
                            "{cmd_name}: `--local-socket` requires `Name=/path/to/socket.sock`"
                        );
                        return 2;
                    };
                    match parse_cap_kv_binding(raw, "--local-socket", "Name=/path/to/socket.sock") {
                        Ok((name, target)) => {
                            local_socket_bindings.insert(name, target);
                        }
                        Err(e) => {
                            eprintln!("{cmd_name}: {e}");
                            return 2;
                        }
                    }
                }
                "--secret-file" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("{cmd_name}: `--secret-file` requires `Name=PATH`");
                        return 2;
                    };
                    match read_secret_file_binding(raw) {
                        Ok((name, secret)) => {
                            secret_bindings.insert(name, secret);
                        }
                        Err(e) => {
                            eprintln!("{cmd_name}: {e}");
                            return 2;
                        }
                    }
                }
                "--attest" => attest = true,
                "--ephemeral-dev-key" => ephemeral_dev_key = true,
                "--attest-key" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("{cmd_name}: `--attest-key` requires a key file path");
                        return 2;
                    };
                    attest = true;
                    attest_key_path = Some(PathBuf::from(p));
                }
                "--allow-export" => {
                    i += 1;
                    let Some(ts) = args.get(i) else {
                        eprintln!("{cmd_name}: `--allow-export` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(ts) {
                        Ok(tags) => allow_export = allow_export.union(&tags),
                        Err(e) => {
                            eprintln!("{cmd_name}: invalid `--allow-export`: {e}");
                            return 2;
                        }
                    }
                }
                "--help" | "-h" if script_path.is_none() => {
                    if dry_run {
                        println!(
                            "usage: dana dry-run [--threads N] [--memory-limit SIZE] [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--local-http Name=URL|ready:FILE]... [--local-socket Name=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--json] <FILE> [-- ARGS...]"
                        );
                    } else {
                        println!(
                            "usage: dana run [--threads N] [--memory-limit SIZE] [--oracle] [--oracle-steps N] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--local-http Name=URL|ready:FILE]... [--local-socket Name=PATH]... [--secret-file Name=PATH]... [--schema-lock FILE] [--policy FILE] [--allow-export TAGS] [--attest (--attest-key FILE | --ephemeral-dev-key)] [--emit-core] [--json] <FILE> [-- ARGS...]"
                        );
                    }
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("{cmd_name}: unknown flag `{flag}`");
                    return 2;
                }
                p if script_path.is_none() => script_path = Some(PathBuf::from(p)),
                other => prog_args.push(other.to_string()),
            }
        }
        i += 1;
    }

    let Some(path) = script_path else {
        eprintln!("{cmd_name}: missing `.dana` file path");
        return 2;
    };

    let emit_diag_err = |diags: &[Diagnostic], sm: &SourceMap| -> i32 {
        if json_out {
            let diag_json = render_diagnostics_json(diags, sm);
            println!(
                "{{\"ok\":false,\"exit_code\":1,\"stdout\":[],\"stderr\":[],\"diagnostics\":{diag_json}}}"
            );
        } else {
            for d in diags {
                eprint!("{}", render_diagnostic(d, sm));
            }
        }
        1
    };

    let mut sm = SourceMap::new();
    let policy = match load_policy_for(&path, policy_path.as_deref(), &mut sm) {
        Ok(p) => p,
        Err(d) => return emit_diag_err(&[d], &sm),
    };
    let require_attest = policy.as_ref().is_some_and(|p| p.require_attestation);
    if require_attest && !dry_run && !attest {
        let diag = Diagnostic::error(
            DiagCode::PolicyError,
            "`dana.policy` sets `require attestation`: pass `--attest --attest-key FILE` to `dana run` (`--ephemeral-dev-key` is for local development only)",
        );
        return emit_diag_err(&[diag], &sm);
    }
    let policy_min_k = policy
        .as_ref()
        .and_then(|p| p.min_group_size.to_i64())
        .and_then(|v| usize::try_from(v).ok());
    let signing_pins = policy
        .as_ref()
        .map(|p| p.trusted_pubkeys.clone())
        .unwrap_or_default();
    let schema_lock = match load_schema_lock_for(&path, lock_path.as_deref()) {
        Ok(l) => l,
        Err(d) => return emit_diag_err(&[d], &sm),
    };
    let resolved = match resolve_path(&path, policy, &mut sm) {
        Ok(r) => r,
        Err(ds) => return emit_diag_err(&ds, &sm),
    };
    let checked = match check_resolved_with_lock(&resolved, &sm, schema_lock.as_ref()) {
        Ok(c) => c,
        Err(ds) => return emit_diag_err(&ds, &sm),
    };
    if !json_out {
        for w in &checked.warnings {
            eprint!("{}", render_diagnostic(w, &sm));
        }
    }
    let lowered = match lower_program(checked) {
        Ok(l) => l,
        Err(d) => return emit_diag_err(&[d], &sm),
    };

    if emit_core {
        match &lowered.verified_core {
            Some(cp) => {
                println!("{}", print_program(cp));
                return 0;
            }
            None => {
                eprintln!(
                    "dana run --emit-core: internal error — Core IR v1.0 program was not materialized"
                );
                return 1;
            }
        }
    }

    if attest && !dry_run && attest_key_path.is_none() && !ephemeral_dev_key {
        eprintln!(
            "{cmd_name}: `--attest` requires `--attest-key <FILE>` (or pass `--ephemeral-dev-key` for local development)"
        );
        return 2;
    }

    let keypair = if attest && !dry_run {
        let kp = match load_or_generate_keypair(attest_key_path.as_deref()) {
            Ok(kp) => kp,
            Err(err) => {
                eprintln!("{cmd_name} --attest: {err}");
                return 1;
            }
        };
        if require_attest && !signing_pins.is_empty() {
            let pk = crate::formats::crypto::to_hex_lower(&kp.public_key_bytes());
            if !signing_pins.iter().any(|pin| pin.eq_ignore_ascii_case(&pk)) {
                eprintln!("{cmd_name} --attest: signing key is not trusted by `dana.policy`");
                return 1;
            }
        }
        Some(std::sync::Arc::new(kp))
    } else {
        None
    };

    let report_metric_signer = if let Some(key) = &keypair
        && !lowered.exec.metrics.is_empty()
    {
        let directory = path
            .parent()
            .filter(|dir| !dir.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let active_policy = policy_path
            .clone()
            .or_else(|| discover_policy_path(directory));
        let active_lock = lock_path.clone().or_else(|| {
            crate::db::schema_lock::discover_schema_lock(directory)
                .ok()
                .flatten()
        });
        let hashes = match crate::metric::metric_input_hashes(
            &path,
            &resolved,
            &sm,
            active_policy.as_deref(),
            active_lock.as_deref(),
        ) {
            Ok(hashes) => hashes,
            Err(err) => {
                eprintln!("{cmd_name}: {err}");
                return 1;
            }
        };
        Some(crate::metric::ReportMetricSigner {
            key: std::sync::Arc::clone(key),
            hashes,
        })
    } else {
        None
    };
    let attest_sink = keypair.as_ref().map(|_| {
        let collector = crate::runtime::AttestCollector {
            report_metric_signer,
            ..crate::runtime::AttestCollector::default()
        };
        std::sync::Arc::new(std::sync::Mutex::new(collector))
    });
    let def_cfg = RunConfig::default();
    let cfg = RunConfig {
        args: prog_args,
        memory_limit,
        allow_export,
        work_dir: None,
        live_io: true,
        fuel: oracle_steps.unwrap_or(def_cfg.fuel),
        secret_bindings,
        db_bindings,
        local_http_bindings,
        local_socket_bindings,
        sqlite_attachments,
        schema_lock,
        dry_run,
        attest_sink: attest_sink.clone(),
        ..def_cfg
    };
    if let Err(message) = validate_required_entry_secrets(&lowered.exec, &cfg) {
        if json_out {
            let res = RunResult::Failed {
                message,
                stdout: Vec::new(),
                stderr: Vec::new(),
            };
            return emit_run_result_json(&res, lowered.formal_tier());
        }
        eprintln!("{cmd_name}: {message}");
        return 1;
    }
    let res = if use_oracle {
        run_exec_program(&lowered.exec, &cfg)
    } else {
        let vm_cfg = VmConfig {
            max_threads,
            ..VmConfig::default()
        };
        run_exec_program_vm(&lowered.exec, &cfg, &vm_cfg)
    };
    if let (Some(sink), Some(keypair), RunResult::Ok { exit_code: 0, .. }) =
        (&attest_sink, &keypair, &res)
    {
        let Ok(mut collector) = sink.lock() else {
            eprintln!("{cmd_name} --attest: attestation collector unavailable");
            return 1;
        };
        let collected = std::mem::take(&mut *collector);
        drop(collector);
        if !collected.written.is_empty() {
            let src_hash = sha256_file_hex(&path);
            let pol_hash = policy_path.as_deref().and_then(sha256_file_hex);
            let lock_hash = lock_path.as_deref().and_then(sha256_file_hex);
            let vendor_hash = path
                .parent()
                .map(|d| d.join("vendor/vendor.lock"))
                .as_deref()
                .and_then(sha256_file_hex);
            let mut prepared = Vec::with_capacity(collected.written.len());
            for entry in collected.written {
                let artifact = entry.path;
                let publish_provenance = entry.is_private
                    || !(collected.has_confidential_inputs || collected.has_untracked_inputs);
                let payload = AttestationPayload {
                    schema_version: "dana.attestation.v1".to_string(),
                    artifact_path: artifact.display().to_string(),
                    artifact_sha256: String::new(),
                    source_sha256: src_hash.clone(),
                    vendor_lock_sha256: vendor_hash.clone(),
                    schema_lock_sha256: lock_hash.clone(),
                    policy_sha256: pol_hash.clone(),
                    formal_tier: lowered.formal_tier().to_string(),
                    min_group_size: policy_min_k,
                    suppressed_rows: if publish_provenance {
                        collected.suppressed_rows
                    } else {
                        0
                    },
                    inputs: if publish_provenance {
                        collected.inputs.clone()
                    } else {
                        Vec::new()
                    },
                    provenance_complete: Some(
                        publish_provenance && !collected.has_untracked_inputs,
                    ),
                    created_at_unix: unix_timestamp_now(),
                    metric_name: None,
                    metric_sha256: None,
                    metric_value: None,
                    input_rows: None,
                };
                let target = entry.staged.target.clone();
                let mut magic = [0; 6];
                let is_arrow = File::open(entry.staged.path())
                    .and_then(|mut file| file.read_exact(&mut magic))
                    .is_ok()
                    && &magic == b"ARROW1";
                match prepare_attestation(entry.staged, payload, keypair, entry.is_private) {
                    Ok(attestation) => {
                        prepared.push((entry.is_private, is_arrow, target, attestation))
                    }
                    Err(err) => {
                        eprintln!(
                            "{cmd_name} --attest: failed to attest `{}`: {err}",
                            artifact.display()
                        );
                        return 1;
                    }
                }
            }
            for (is_private, is_arrow, target, attestation) in prepared {
                match attestation.publish().and_then(|receipt| {
                    if is_arrow {
                        crate::runtime::exec::write_arrow_signature(&target, &receipt, is_private)
                            .map_err(|e| e.to_string())?;
                    }
                    Ok(())
                }) {
                    Ok(()) => {}
                    Err(err) => {
                        eprintln!("{cmd_name} --attest: failed to publish: {err}");
                        return 1;
                    }
                }
            }
        }
    }
    if json_out {
        return emit_run_result_json(&res, lowered.formal_tier());
    }
    match res {
        RunResult::Ok {
            exit_code,
            stdout,
            stderr,
        } => {
            for line in stdout {
                println!("{line}");
            }
            for line in stderr {
                eprintln!("{line}");
            }
            i32::try_from(exit_code).unwrap_or(1)
        }
        RunResult::Stopped {
            bug,
            stdout,
            stderr,
        } => {
            for line in stdout {
                println!("{line}");
            }
            for line in stderr {
                eprintln!("{line}");
            }
            eprintln!("dana runtime stop ({:?}): {}", bug.kind, bug.message);
            1
        }
        RunResult::Failed {
            message,
            stdout,
            stderr,
        } => {
            for line in stdout {
                println!("{line}");
            }
            for line in stderr {
                eprintln!("{line}");
            }
            eprintln!("dana runtime error: {message}");
            1
        }
    }
}

fn emit_run_result_json(res: &RunResult, formal_tier: &str) -> i32 {
    let str_arr = |lines: &[String]| -> JsonValue {
        JsonValue::Array(lines.iter().cloned().map(JsonValue::Str).collect())
    };
    let tier = || {
        (
            "formal_tier".to_string(),
            JsonValue::Str(formal_tier.to_string()),
        )
    };
    match res {
        RunResult::Ok {
            exit_code,
            stdout,
            stderr,
        } => {
            let code = i32::try_from(*exit_code).unwrap_or(1);
            let obj = JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(code == 0)),
                ("exit_code".to_string(), JsonValue::Number(code.to_string())),
                ("stdout".to_string(), str_arr(stdout)),
                ("stderr".to_string(), str_arr(stderr)),
                tier(),
            ]);
            println!("{}", to_json_compact(&obj));
            code
        }
        RunResult::Stopped {
            bug,
            stdout,
            stderr,
        } => {
            let bug_obj = JsonValue::Object(vec![
                (
                    "kind".to_string(),
                    JsonValue::Str(format!("{:?}", bug.kind)),
                ),
                ("message".to_string(), JsonValue::Str(bug.message.clone())),
            ]);
            let obj = JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(false)),
                ("exit_code".to_string(), JsonValue::Number("1".to_string())),
                ("stdout".to_string(), str_arr(stdout)),
                ("stderr".to_string(), str_arr(stderr)),
                ("bug".to_string(), bug_obj),
                tier(),
            ]);
            println!("{}", to_json_compact(&obj));
            1
        }
        RunResult::Failed {
            message,
            stdout,
            stderr,
        } => {
            let obj = JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(false)),
                ("exit_code".to_string(), JsonValue::Number("1".to_string())),
                ("stdout".to_string(), str_arr(stdout)),
                ("stderr".to_string(), str_arr(stderr)),
                ("error".to_string(), JsonValue::Str(message.clone())),
                tier(),
            ]);
            println!("{}", to_json_compact(&obj));
            1
        }
    }
}

fn parse_schema_list(raw: &str) -> Result<Vec<String>, String> {
    if raw.is_empty() {
        return Err("`--schemas` requires at least one non-empty schema name".to_string());
    }
    let mut out = Vec::new();
    for part in raw.split(',') {
        let s = part.trim();
        if s.is_empty()
            || s.contains(char::is_whitespace)
            || s.as_bytes().contains(&0)
            || s.chars().any(char::is_control)
        {
            return Err(format!("invalid schema name `{part}` in `--schemas`"));
        }
        if !out.iter().any(|existing| existing == s) {
            out.push(s.to_string());
        }
    }
    if out.is_empty() {
        return Err("`--schemas` requires at least one non-empty schema name".to_string());
    }
    Ok(out)
}

fn cmd_schema_sync(args: &[String]) -> i32 {
    let mut db_specs: Vec<(String, String)> = Vec::new();
    let mut modb_specs: Vec<(String, String)> = Vec::new();
    let mut sqlite_attachments: Vec<(Option<String>, String, String)> = Vec::new();
    let mut schemas: Vec<String> = Vec::new();
    let mut out_path = PathBuf::from("schema.lock");
    let mut json_out = false;
    let mut i = 0;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--db=") {
            match parse_db_binding(val) {
                Ok(pair) => db_specs.push(pair),
                Err(e) => {
                    eprintln!("dana schema-sync: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--modb=") {
            let (name, url) = match val.split_once('=') {
                Some((n, u)) if !n.contains("://") => (n.to_string(), u.to_string()),
                _ => ("MoDB".to_string(), val.to_string()),
            };
            modb_specs.push((name, url));
        } else if let Some(val) = arg.strip_prefix("--attach=") {
            match parse_attach_spec(val) {
                Ok(spec) => sqlite_attachments.push(spec),
                Err(e) => {
                    eprintln!("dana schema-sync: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--schemas=") {
            match parse_schema_list(val) {
                Ok(list) => {
                    for s in list {
                        if !schemas.contains(&s) {
                            schemas.push(s);
                        }
                    }
                }
                Err(e) => {
                    eprintln!("dana schema-sync: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--out=") {
            out_path = PathBuf::from(val);
        } else {
            match arg {
                "--db" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana schema-sync: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(raw) {
                        Ok(pair) => db_specs.push(pair),
                        Err(e) => {
                            eprintln!("dana schema-sync: {e}");
                            return 2;
                        }
                    }
                }
                "--attach" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana schema-sync: `--attach` requires `[DB:]schema=PATH`");
                        return 2;
                    };
                    match parse_attach_spec(raw) {
                        Ok(spec) => sqlite_attachments.push(spec),
                        Err(e) => {
                            eprintln!("dana schema-sync: {e}");
                            return 2;
                        }
                    }
                }
                "--schemas" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!(
                            "dana schema-sync: `--schemas` requires comma-separated schema names"
                        );
                        return 2;
                    };
                    match parse_schema_list(raw) {
                        Ok(list) => {
                            for s in list {
                                if !schemas.contains(&s) {
                                    schemas.push(s);
                                }
                            }
                        }
                        Err(e) => {
                            eprintln!("dana schema-sync: {e}");
                            return 2;
                        }
                    }
                }
                "--out" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana schema-sync: `--out` requires a file path");
                        return 2;
                    };
                    out_path = PathBuf::from(p);
                }
                "--modb" => {
                    i += 1;
                    let Some(val) = args.get(i) else {
                        eprintln!("dana schema-sync: `--modb` requires `[Name=]URL`");
                        return 2;
                    };
                    let (name, url) = match val.split_once('=') {
                        Some((n, u)) if !n.contains("://") => (n.to_string(), u.to_string()),
                        _ => ("MoDB".to_string(), val.clone()),
                    };
                    modb_specs.push((name, url));
                }
                "--json" => json_out = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana schema-sync --db Name=URI [--modb [Name=]URL]... [--attach [DB:]schema=PATH]... [--schemas s1,s2,...] [--out schema.lock] [--json]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana schema-sync: unknown flag `{flag}`");
                    return 2;
                }
                other => {
                    eprintln!("dana schema-sync: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    if db_specs.is_empty() && modb_specs.is_empty() {
        eprintln!("dana schema-sync: provide at least one `--db Name=URI` or `--modb [Name=]URL`");
        return 2;
    }

    let mut lock = if out_path.is_file() {
        let src = match fs::read_to_string(&out_path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!(
                    "dana schema-sync: cannot read existing `{}`: {e}",
                    out_path.display()
                );
                return 1;
            }
        };
        match parse_schema_lock(&src) {
            Ok(existing) => existing,
            Err(e) => {
                eprintln!(
                    "dana schema-sync: failed to parse `{}`: {e}",
                    out_path.display()
                );
                return 1;
            }
        }
    } else {
        SchemaLock::default()
    };

    for (db_name, uri) in &db_specs {
        let mut conn = match open_connection(uri) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("dana schema-sync: failed connecting to `{db_name}`: {e}");
                return 1;
            }
        };
        if conn.dialect() == SqlDialect::Sqlite {
            for (filter, schema, path) in &sqlite_attachments {
                if (filter.is_none() || filter.as_deref() == Some(db_name.as_str()))
                    && let Err(e) = conn.attach_database(schema, path)
                {
                    eprintln!("dana schema-sync: failed attaching `{schema}` to `{db_name}`: {e}");
                    return 1;
                }
            }
        }
        let fresh = if schemas.is_empty() {
            conn.introspect_schema(db_name)
        } else {
            conn.introspect_schema_with_schemas(db_name, &schemas)
        };
        let fresh = match fresh {
            Ok(f) => f,
            Err(e) => {
                eprintln!("dana schema-sync: failed introspecting `{db_name}`: {e}");
                return 1;
            }
        };
        let (merged, report) = merge_schema_lock(&lock, &fresh);
        lock = merged;
        if !json_out {
            print!("{report}");
        }
    }
    for (db_name, url) in &modb_specs {
        let fresh = match crate::lineage::fetch_modb_locked_db(db_name, url) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("dana schema-sync --modb: {e}");
                return 1;
            }
        };
        let (merged, report) = merge_schema_lock(&lock, &fresh);
        lock = merged;
        if !json_out {
            print!("{report}");
        }
    }

    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::create_dir_all(parent)
    {
        eprintln!(
            "dana schema-sync: cannot create directory `{}`: {e}",
            parent.display()
        );
        return 1;
    }
    let rendered = format_schema_lock(&lock);
    if let Err(e) = fs::write(&out_path, rendered) {
        eprintln!(
            "dana schema-sync: cannot write `{}`: {e}",
            out_path.display()
        );
        return 1;
    }
    if json_out {
        println!(
            "{}",
            to_json_compact(&JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(true)),
                (
                    "out".to_string(),
                    JsonValue::Str(out_path.display().to_string())
                ),
                (
                    "db_count".to_string(),
                    JsonValue::Number(lock.dbs.len().to_string())
                ),
            ]))
        );
    } else {
        println!("wrote {}", out_path.display());
    }
    0
}

struct ScopedExecPlan<'a> {
    plan: &'a crate::runtime::ExecPlan,
    var_tags: HashMap<Ident, TagSet>,
    table_vars: HashMap<Ident, TableTy>,
}

fn collect_exec_plans_with_scope<'a>(
    expr: &'a crate::runtime::ExecExpr,
    var_tags: &HashMap<Ident, TagSet>,
    table_vars: &HashMap<Ident, TableTy>,
    out: &mut Vec<ScopedExecPlan<'a>>,
) {
    use crate::runtime::ExecExpr;
    match expr {
        ExecExpr::Rel(plan) => out.push(ScopedExecPlan {
            plan,
            var_tags: var_tags.clone(),
            table_vars: table_vars.clone(),
        }),
        ExecExpr::LetE {
            name,
            lty,
            bound,
            body,
        } => {
            collect_exec_plans_with_scope(bound, var_tags, table_vars, out);
            let mut next_var_tags = var_tags.clone();
            let mut next_table_vars = table_vars.clone();
            bind_lty_in_scope(name, lty, &mut next_var_tags, &mut next_table_vars);
            collect_exec_plans_with_scope(body, &next_var_tags, &next_table_vars, out);
        }
        ExecExpr::Join {
            params, rhs, body, ..
        } => {
            let mut rhs_var_tags = var_tags.clone();
            let mut rhs_table_vars = table_vars.clone();
            for (pname, plty) in params {
                bind_lty_in_scope(pname, plty, &mut rhs_var_tags, &mut rhs_table_vars);
            }
            collect_exec_plans_with_scope(rhs, &rhs_var_tags, &rhs_table_vars, out);
            collect_exec_plans_with_scope(body, var_tags, table_vars, out);
        }
        ExecExpr::IfE {
            cond,
            then_br,
            else_br,
        } => {
            collect_exec_plans_with_scope(cond, var_tags, table_vars, out);
            collect_exec_plans_with_scope(then_br, var_tags, table_vars, out);
            collect_exec_plans_with_scope(else_br, var_tags, table_vars, out);
        }
        ExecExpr::CaseE { scrut, arms } => {
            collect_exec_plans_with_scope(scrut, var_tags, table_vars, out);
            for a in arms {
                collect_exec_plans_with_scope(&a.body, var_tags, table_vars, out);
            }
        }
        ExecExpr::ForLoop {
            iter_expr,
            state_vars,
            body,
            after,
            ..
        } => {
            collect_exec_plans_with_scope(iter_expr, var_tags, table_vars, out);
            let mut loop_var_tags = var_tags.clone();
            let mut loop_table_vars = table_vars.clone();
            for (sname, slty) in state_vars {
                bind_lty_in_scope(sname, slty, &mut loop_var_tags, &mut loop_table_vars);
            }
            collect_exec_plans_with_scope(body, &loop_var_tags, &loop_table_vars, out);
            collect_exec_plans_with_scope(after, &loop_var_tags, &loop_table_vars, out);
        }
        ExecExpr::WhileLoop {
            cond,
            state_vars,
            body,
            after,
            ..
        } => {
            let mut loop_var_tags = var_tags.clone();
            let mut loop_table_vars = table_vars.clone();
            for (sname, slty) in state_vars {
                bind_lty_in_scope(sname, slty, &mut loop_var_tags, &mut loop_table_vars);
            }
            collect_exec_plans_with_scope(cond, &loop_var_tags, &loop_table_vars, out);
            collect_exec_plans_with_scope(body, &loop_var_tags, &loop_table_vars, out);
            collect_exec_plans_with_scope(after, &loop_var_tags, &loop_table_vars, out);
        }
        ExecExpr::App { fn_expr, args } => {
            collect_exec_plans_with_scope(fn_expr, var_tags, table_vars, out);
            for a in args {
                collect_exec_plans_with_scope(a, var_tags, table_vars, out);
            }
        }
        ExecExpr::Call { args, .. }
        | ExecExpr::Jump { args, .. }
        | ExecExpr::Tuple(args)
        | ExecExpr::Ctor { args, .. }
        | ExecExpr::Prim { args, .. }
        | ExecExpr::Host { args, .. } => {
            for a in args {
                collect_exec_plans_with_scope(a, var_tags, table_vars, out);
            }
        }
        ExecExpr::Proj { tup: e, .. } | ExecExpr::Assert { cond: e, .. } | ExecExpr::Fail(e) => {
            collect_exec_plans_with_scope(e, var_tags, table_vars, out);
        }
        ExecExpr::Lam { params, body, .. } => {
            let mut lam_var_tags = var_tags.clone();
            let mut lam_table_vars = table_vars.clone();
            for (pname, plty) in params {
                bind_lty_in_scope(pname, plty, &mut lam_var_tags, &mut lam_table_vars);
            }
            collect_exec_plans_with_scope(body, &lam_var_tags, &lam_table_vars, out);
        }
        ExecExpr::Stop { detail, .. } => {
            if let Some(d) = detail {
                collect_exec_plans_with_scope(d, var_tags, table_vars, out);
            }
        }
        ExecExpr::Lit(_)
        | ExecExpr::Var(_)
        | ExecExpr::ConstRef(_)
        | ExecExpr::TableLit { .. }
        | ExecExpr::CheckPromise { .. } => {}
    }
}

fn collect_call_db_bindings(
    prog: &crate::runtime::ExecProgram,
) -> HashMap<String, HashMap<String, crate::runtime::ExecPlan>> {
    use crate::runtime::ExecExpr;

    let mut fn_bindings: HashMap<String, HashMap<String, crate::runtime::ExecPlan>> =
        HashMap::new();

    for f in &prog.funs {
        if f.kind.is_spec() {
            continue;
        }
        let mut local_plans: HashMap<String, crate::runtime::ExecPlan> = HashMap::new();
        let mut stack = vec![&f.body];
        while let Some(cur) = stack.pop() {
            match cur {
                ExecExpr::LetE {
                    name, bound, body, ..
                } => {
                    if let ExecExpr::Rel(plan) = bound.as_ref() {
                        let resolved = bind_exec_plan_sources(plan, &local_plans);
                        if !exec_plan_db_names(&resolved, prog).is_empty() {
                            local_plans.insert(name.clone(), resolved);
                        }
                    }
                    stack.push(body);
                    stack.push(bound);
                }
                ExecExpr::Call { fn_name, args } => {
                    if let Some(callee) = prog.find_fun(fn_name)
                        && !callee.kind.is_spec()
                    {
                        for (arg, (pname, _)) in args.iter().zip(&callee.params) {
                            let resolved = match arg {
                                ExecExpr::Rel(plan) => {
                                    let b = bind_exec_plan_sources(plan, &local_plans);
                                    if exec_plan_db_names(&b, prog).is_empty() {
                                        None
                                    } else {
                                        Some(b)
                                    }
                                }
                                ExecExpr::Var(v) => local_plans.get(v).cloned(),
                                _ => None,
                            };
                            if let Some(plan) = resolved {
                                fn_bindings
                                    .entry(callee.name.clone())
                                    .or_default()
                                    .entry(pname.clone())
                                    .or_insert(plan);
                            }
                        }
                    }
                    for a in args {
                        stack.push(a);
                    }
                }
                ExecExpr::Join { rhs, body, .. } => {
                    stack.push(body);
                    stack.push(rhs);
                }
                ExecExpr::IfE {
                    cond,
                    then_br,
                    else_br,
                } => {
                    stack.push(else_br);
                    stack.push(then_br);
                    stack.push(cond);
                }
                ExecExpr::CaseE { scrut, arms } => {
                    for a in arms {
                        stack.push(&a.body);
                    }
                    stack.push(scrut);
                }
                ExecExpr::ForLoop {
                    iter_expr,
                    body,
                    after,
                    ..
                } => {
                    stack.push(after);
                    stack.push(body);
                    stack.push(iter_expr);
                }
                ExecExpr::WhileLoop {
                    cond, body, after, ..
                } => {
                    stack.push(after);
                    stack.push(body);
                    stack.push(cond);
                }
                ExecExpr::App { fn_expr, args } => {
                    for a in args {
                        stack.push(a);
                    }
                    stack.push(fn_expr);
                }
                ExecExpr::Jump { args, .. }
                | ExecExpr::Tuple(args)
                | ExecExpr::Ctor { args, .. }
                | ExecExpr::Prim { args, .. }
                | ExecExpr::Host { args, .. } => {
                    for a in args {
                        stack.push(a);
                    }
                }
                ExecExpr::Proj { tup: e, .. }
                | ExecExpr::Assert { cond: e, .. }
                | ExecExpr::Fail(e) => stack.push(e),
                ExecExpr::Lam { body, .. } => stack.push(body),
                ExecExpr::Stop {
                    detail: Some(d), ..
                } => stack.push(d),
                ExecExpr::Lit(_)
                | ExecExpr::Var(_)
                | ExecExpr::ConstRef(_)
                | ExecExpr::TableLit { .. }
                | ExecExpr::Rel(_)
                | ExecExpr::CheckPromise { .. }
                | ExecExpr::Stop { detail: None, .. } => {}
            }
        }
    }
    fn_bindings
}

fn collect_local_db_plans(
    expr: &crate::runtime::ExecExpr,
    prog: &crate::runtime::ExecProgram,
    initial: &HashMap<String, crate::runtime::ExecPlan>,
) -> HashMap<String, crate::runtime::ExecPlan> {
    use crate::runtime::ExecExpr;
    let mut map = initial.clone();
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        if let ExecExpr::LetE {
            name, bound, body, ..
        } = cur
        {
            if let ExecExpr::Rel(plan) = bound.as_ref() {
                let resolved = bind_exec_plan_sources(plan, &map);
                if !exec_plan_db_names(&resolved, prog).is_empty() {
                    map.insert(name.clone(), resolved);
                }
            }
            stack.push(body);
            stack.push(bound);
        }
    }
    map
}

/// Render a complete `dana explain` report (logical plan, optimized plan, parameterized SQL
/// pushdown, boundary reasons, local VM suffix, and sensitivity provenance) for `prog`.
#[must_use]
pub fn render_explain_report(
    prog: &crate::runtime::ExecProgram,
    explicit_dialect: Option<SqlDialect>,
    schema_lock: Option<&SchemaLockFile>,
    display_path: &Path,
) -> String {
    let (opt_prog, _) = crate::plan::optimize_exec_program(prog);
    let prog = &opt_prog;
    let fn_bindings = collect_call_db_bindings(prog);
    let mut out = String::new();
    let mut found_any = false;

    for include_spec in [false, true] {
        if include_spec && found_any {
            break;
        }
        for f in &prog.funs {
            if f.kind.is_spec() != include_spec {
                continue;
            }
            let mut base_var_tags = HashMap::new();
            let mut base_table_vars = HashMap::new();
            for (pname, plty) in &f.params {
                bind_lty_in_scope(pname, plty, &mut base_var_tags, &mut base_table_vars);
            }
            let mut plans = Vec::new();
            collect_exec_plans_with_scope(&f.body, &base_var_tags, &base_table_vars, &mut plans);
            if plans.is_empty() {
                continue;
            }
            found_any = true;
            let base_bindings = fn_bindings.get(&f.name).cloned().unwrap_or_default();
            let combined = collect_local_db_plans(&f.body, prog, &base_bindings);
            let _ = writeln!(out, "== fn {} ==", f.name);
            for (idx, scoped) in plans.iter().enumerate() {
                let bound = if combined.is_empty() {
                    scoped.plan.clone()
                } else {
                    bind_exec_plan_sources(scoped.plan, &combined)
                };
                let db_names = exec_plan_db_names(&bound, prog);
                let db_name = db_names.first().cloned().unwrap_or_default();
                let dialect = explicit_dialect
                    .or_else(|| {
                        schema_lock
                            .and_then(|l| {
                                if !db_name.is_empty() {
                                    l.find_db(&db_name)
                                } else {
                                    None
                                }
                                .or_else(|| l.dbs.first())
                            })
                            .map(|d| d.dialect)
                    })
                    .unwrap_or(SqlDialect::Postgres);
                let _ = writeln!(out, "-- plan #{idx} (dialect: {dialect}) --");
                let explained = explain_exec_plan_with_pushdown_scoped(
                    &bound,
                    prog,
                    &db_name,
                    dialect,
                    schema_lock,
                    &scoped.var_tags,
                    &scoped.table_vars,
                );
                out.push_str(&explained);
            }
        }
    }

    if !found_any {
        let _ = writeln!(out, "no relational plans in {}", display_path.display());
    }
    out
}

fn cmd_explain(args: &[String]) -> i32 {
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut explicit_dialect: Option<SqlDialect> = None;
    let mut json_out = false;
    let mut script_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--dialect=") {
            match parse_dialect(val) {
                Ok(d) => explicit_dialect = Some(d),
                Err(e) => {
                    eprintln!("dana explain: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--json" => json_out = true,
                "--policy" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana explain: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(p));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana explain: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(p));
                }
                "--dialect" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana explain: `--dialect` requires `sqlite` or `postgres`");
                        return 2;
                    };
                    match parse_dialect(raw) {
                        Ok(d) => explicit_dialect = Some(d),
                        Err(e) => {
                            eprintln!("dana explain: {e}");
                            return 2;
                        }
                    }
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana explain [--dialect sqlite|postgres] [--schema-lock FILE] [--policy FILE] [--json] <FILE>"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana explain: unknown flag `{flag}`");
                    return 2;
                }
                p if script_path.is_none() => script_path = Some(PathBuf::from(p)),
                other => {
                    eprintln!("dana explain: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }
    let Some(path) = script_path else {
        eprintln!("dana explain: missing `.dana` file path");
        return 2;
    };
    let mut sm = SourceMap::new();
    let policy = match load_policy_for(&path, policy_path.as_deref(), &mut sm) {
        Ok(p) => p,
        Err(d) => {
            if json_out {
                println!("{}", render_diagnostics_json(&[d], &sm));
            } else {
                eprint!("{}", render_diagnostic(&d, &sm));
            }
            return 1;
        }
    };
    let schema_lock = match load_schema_lock_for(&path, lock_path.as_deref()) {
        Ok(l) => l,
        Err(d) => {
            if json_out {
                println!("{}", render_diagnostics_json(&[d], &sm));
            } else {
                eprint!("{}", render_diagnostic(&d, &sm));
            }
            return 1;
        }
    };
    let resolved = match resolve_path(&path, policy, &mut sm) {
        Ok(r) => r,
        Err(ds) => {
            if json_out {
                println!("{}", render_diagnostics_json(&ds, &sm));
            } else {
                for d in &ds {
                    eprint!("{}", render_diagnostic(d, &sm));
                }
            }
            return 1;
        }
    };
    let checked = match check_resolved_with_lock(&resolved, &sm, schema_lock.as_ref()) {
        Ok(c) => c,
        Err(ds) => {
            if json_out {
                println!("{}", render_diagnostics_json(&ds, &sm));
            } else {
                for d in &ds {
                    eprint!("{}", render_diagnostic(d, &sm));
                }
            }
            return 1;
        }
    };
    let lowered = match lower_program(checked) {
        Ok(l) => l,
        Err(d) => {
            if json_out {
                println!("{}", render_diagnostics_json(&[d], &sm));
            } else {
                eprint!("{}", render_diagnostic(&d, &sm));
            }
            return 1;
        }
    };

    let report = format!(
        "verification tier: {}\n{}",
        lowered.tier_summary(),
        render_explain_report(&lowered.exec, explicit_dialect, schema_lock.as_ref(), &path)
    );
    if json_out {
        println!(
            "{}",
            to_json_compact(&JsonValue::Object(vec![
                ("ok".to_string(), JsonValue::Bool(true)),
                (
                    "file".to_string(),
                    JsonValue::Str(path.display().to_string())
                ),
                ("explain".to_string(), JsonValue::Str(report)),
            ]))
        );
    } else {
        print!("{report}");
    }
    0
}

fn cmd_vendor(args: &[String]) -> i32 {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!(
            "dana vendor: expected subcommand `pin`, `verify`, `add`, `update`, `list`, `audit`, or `status`"
        );
        return 2;
    };
    if matches!(sub, "--help" | "-h" | "help") {
        println!(
            "usage: dana vendor pin|verify|add|update|list|audit|status [--dir PATH] [--json] [SRC_FILE]"
        );
        return 0;
    }
    if !matches!(
        sub,
        "pin" | "verify" | "add" | "update" | "list" | "audit" | "status"
    ) {
        eprintln!(
            "dana vendor: unknown subcommand `{sub}` (expected `pin`, `verify`, `add`, `update`, `list`, `audit`, or `status`)"
        );
        return 2;
    }

    let mut vendor_dir = PathBuf::from("vendor");
    let mut json_out = false;
    let mut src_file: Option<PathBuf> = None;
    let mut i = 1usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--dir=") {
            vendor_dir = PathBuf::from(val);
        } else if arg == "--dir" {
            i += 1;
            let Some(p) = args.get(i) else {
                eprintln!("dana vendor {sub}: `--dir` requires a directory path");
                return 2;
            };
            vendor_dir = PathBuf::from(p);
        } else if arg == "--json" {
            json_out = true;
        } else if arg.starts_with('-') {
            eprintln!("dana vendor {sub}: unknown flag `{arg}`");
            return 2;
        } else if sub == "add" && src_file.is_none() {
            src_file = Some(PathBuf::from(arg));
        } else {
            eprintln!("dana vendor {sub}: unexpected argument `{arg}`");
            return 2;
        }
        i += 1;
    }

    match sub {
        "add" => {
            let Some(src) = src_file else {
                eprintln!("dana vendor add: missing `.dana` source file path");
                return 2;
            };
            let Some(fname) = src.file_name() else {
                eprintln!("dana vendor add: invalid source path `{}`", src.display());
                return 2;
            };
            if let Err(e) = fs::create_dir_all(&vendor_dir) {
                eprintln!(
                    "dana vendor add: cannot create `{}`: {e}",
                    vendor_dir.display()
                );
                return 1;
            }
            let dest = vendor_dir.join(fname);
            if let Err(e) = fs::copy(&src, &dest) {
                eprintln!("dana vendor add: cannot copy `{}`: {e}", src.display());
                return 1;
            }
            match pin_vendor_dir(&vendor_dir) {
                Ok((lock, paths)) => {
                    if json_out {
                        println!(
                            "{}",
                            to_json_compact(&JsonValue::Object(vec![
                                ("ok".to_string(), JsonValue::Bool(true)),
                                (
                                    "added".to_string(),
                                    JsonValue::Str(dest.display().to_string())
                                ),
                                (
                                    "pinned_count".to_string(),
                                    JsonValue::Number(lock.entries.len().to_string())
                                ),
                            ]))
                        );
                    } else {
                        println!(
                            "added {} and pinned {} module(s)",
                            dest.display(),
                            paths.len()
                        );
                    }
                    0
                }
                Err(msg) => {
                    eprintln!("dana vendor add: {msg}");
                    1
                }
            }
        }
        "pin" | "update" => match pin_vendor_dir(&vendor_dir) {
            Ok((lock, paths)) => {
                if json_out {
                    println!(
                        "{}",
                        to_json_compact(&JsonValue::Object(vec![
                            ("ok".to_string(), JsonValue::Bool(true)),
                            ("action".to_string(), JsonValue::Str(sub.to_string())),
                            (
                                "lock_file".to_string(),
                                JsonValue::Str(
                                    vendor_dir.join("vendor.lock").display().to_string()
                                )
                            ),
                            (
                                "modules".to_string(),
                                JsonValue::Array(paths.into_iter().map(JsonValue::Str).collect())
                            ),
                        ]))
                    );
                } else {
                    for entry in &lock.entries {
                        let expected = expected_vendor_module_rel_path(&entry.module);
                        if entry.path != expected {
                            eprintln!(
                                "warning: vendored module `{}` is at `{}`, but `use {}` expects `{expected}`",
                                entry.module, entry.path, entry.module
                            );
                        }
                    }
                    for p in &paths {
                        println!("pinned {p}");
                    }
                    println!(
                        "wrote {} ({} module(s))",
                        vendor_dir.join("vendor.lock").display(),
                        lock.entries.len()
                    );
                }
                0
            }
            Err(msg) => {
                if json_out {
                    println!(
                        "{}",
                        to_json_compact(&JsonValue::Object(vec![
                            ("ok".to_string(), JsonValue::Bool(false)),
                            ("error".to_string(), JsonValue::Str(msg)),
                        ]))
                    );
                } else {
                    eprintln!("dana vendor {sub}: {msg}");
                }
                1
            }
        },
        "verify" | "audit" | "status" => match verify_vendor_dir(&vendor_dir) {
            Ok(paths) => {
                if json_out {
                    println!(
                        "{}",
                        to_json_compact(&JsonValue::Object(vec![
                            ("ok".to_string(), JsonValue::Bool(true)),
                            ("action".to_string(), JsonValue::Str(sub.to_string())),
                            (
                                "verified_count".to_string(),
                                JsonValue::Number(paths.len().to_string())
                            ),
                            (
                                "modules".to_string(),
                                JsonValue::Array(paths.into_iter().map(JsonValue::Str).collect())
                            ),
                        ]))
                    );
                } else {
                    println!(
                        "ok: verified {} vendored module(s) in {}",
                        paths.len(),
                        vendor_dir.join("vendor.lock").display()
                    );
                }
                0
            }
            Err(errs) => {
                if json_out {
                    println!(
                        "{}",
                        to_json_compact(&JsonValue::Object(vec![
                            ("ok".to_string(), JsonValue::Bool(false)),
                            (
                                "errors".to_string(),
                                JsonValue::Array(errs.into_iter().map(JsonValue::Str).collect())
                            ),
                        ]))
                    );
                } else {
                    for err in errs {
                        eprintln!("dana vendor {sub}: {err}");
                    }
                }
                1
            }
        },
        "list" => {
            let mut mods = Vec::new();
            if vendor_dir.is_dir() {
                let _ = collect_dana_files_rec(&vendor_dir, &mut mods);
                mods.sort();
            }
            let rels: Vec<String> = mods
                .iter()
                .map(|p| {
                    p.strip_prefix(&vendor_dir)
                        .unwrap_or(p)
                        .display()
                        .to_string()
                })
                .collect();
            if json_out {
                println!(
                    "{}",
                    to_json_compact(&JsonValue::Object(vec![
                        ("ok".to_string(), JsonValue::Bool(true)),
                        (
                            "dir".to_string(),
                            JsonValue::Str(vendor_dir.display().to_string())
                        ),
                        (
                            "modules".to_string(),
                            JsonValue::Array(rels.into_iter().map(JsonValue::Str).collect())
                        ),
                    ]))
                );
            } else if rels.is_empty() {
                println!("(no vendored modules in {})", vendor_dir.display());
            } else {
                for r in rels {
                    println!("{r}");
                }
            }
            0
        }
        _ => 2,
    }
}

fn cmd_repl(args: &[String]) -> i32 {
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut db_bindings: Vec<(String, String)> = Vec::new();
    let mut sqlite_attachments: Vec<(Option<String>, String, String)> = Vec::new();
    let mut allowed_show_tags = TagSet::empty();
    let mut eval_expr: Option<String> = None;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(val));
        } else if let Some(val) = arg.strip_prefix("--db=") {
            match parse_db_binding(val) {
                Ok(pair) => db_bindings.push(pair),
                Err(e) => {
                    eprintln!("dana repl: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--attach=") {
            match parse_attach_spec(val) {
                Ok(spec) => sqlite_attachments.push(spec),
                Err(e) => {
                    eprintln!("dana repl: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--show-sensitive=") {
            match parse_comma_tags(val) {
                Ok(tags) => allowed_show_tags = allowed_show_tags.union(&tags),
                Err(e) => {
                    eprintln!("dana repl: invalid `--show-sensitive`: {e}");
                    return 2;
                }
            }
        } else if let Some(val) = arg.strip_prefix("--eval=") {
            eval_expr = Some(val.to_string());
        } else {
            match arg {
                "--policy" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana repl: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(p));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(p) = args.get(i) else {
                        eprintln!("dana repl: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(p));
                }
                "--db" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana repl: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(raw) {
                        Ok(pair) => db_bindings.push(pair),
                        Err(e) => {
                            eprintln!("dana repl: {e}");
                            return 2;
                        }
                    }
                }
                "--attach" => {
                    i += 1;
                    let Some(raw) = args.get(i) else {
                        eprintln!("dana repl: `--attach` requires `[DB:]schema=PATH`");
                        return 2;
                    };
                    match parse_attach_spec(raw) {
                        Ok(spec) => sqlite_attachments.push(spec),
                        Err(e) => {
                            eprintln!("dana repl: {e}");
                            return 2;
                        }
                    }
                }
                "--show-sensitive" => {
                    i += 1;
                    let Some(ts) = args.get(i) else {
                        eprintln!("dana repl: `--show-sensitive` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(ts) {
                        Ok(tags) => allowed_show_tags = allowed_show_tags.union(&tags),
                        Err(e) => {
                            eprintln!("dana repl: invalid `--show-sensitive`: {e}");
                            return 2;
                        }
                    }
                }
                "--eval" => {
                    i += 1;
                    let Some(expr) = args.get(i) else {
                        eprintln!("dana repl: `--eval` requires an expression");
                        return 2;
                    };
                    eval_expr = Some(expr.clone());
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana repl [--policy FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--schema-lock FILE] [--show-sensitive TAGS] [--eval EXPR]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana repl: unknown flag `{flag}`");
                    return 2;
                }
                other => {
                    eprintln!("dana repl: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut sm = SourceMap::new();
    let policy = match load_policy_from_dir_or_ancestors(&cwd, policy_path.as_deref(), &mut sm) {
        Ok(p) => p,
        Err(d) => {
            eprint!("{}", render_diagnostic(&d, &sm));
            return 1;
        }
    };
    let schema_lock = match load_schema_lock_for(&cwd.join("repl.dana"), lock_path.as_deref()) {
        Ok(l) => l,
        Err(d) => {
            eprint!("{}", render_diagnostic(&d, &sm));
            return 1;
        }
    };

    let cfg = ReplConfig {
        policy,
        db_bindings,
        sqlite_attachments,
        schema_lock,
        allowed_show_tags,
        work_dir: cwd,
        vm_cfg: VmConfig::default(),
    };
    let mut session = match ReplSession::new(cfg) {
        Ok(s) => s,
        Err(d) => {
            eprint!("{}", render_diagnostic(&d, &sm));
            return 1;
        }
    };

    if let Some(expr) = eval_expr {
        let stdout = io::stdout();
        let stderr = io::stderr();
        let mut out = stdout.lock();
        let mut err = stderr.lock();
        run_repl_reader(
            &mut session,
            Cursor::new(format!("{expr}\n").into_bytes()),
            &mut out,
            &mut err,
            false,
            true,
        )
    } else {
        let interactive = io::stdin().is_terminal();
        run_repl_stdio(&mut session, interactive)
    }
}

fn cmd_kernel(args: &[String]) -> i32 {
    let mut cfg = KernelConfig::default();
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--host=") {
            cfg.host = v.to_string();
        } else if let Some(v) = arg.strip_prefix("--port=") {
            let Ok(p) = v.parse::<u16>() else {
                eprintln!("dana kernel: invalid `--port={v}`");
                return 2;
            };
            cfg.port = p;
        } else if let Some(v) = arg.strip_prefix("--token=") {
            cfg.token = v.to_string();
        } else if let Some(v) = arg.strip_prefix("--ready-file=") {
            cfg.ready_file = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--work-dir=") {
            cfg.work_dir = PathBuf::from(v);
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--db=") {
            match parse_db_binding(v) {
                Ok(pair) => cfg.db_bindings.push(pair),
                Err(e) => {
                    eprintln!("dana kernel: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--attach=") {
            match parse_attach_spec(v) {
                Ok(spec) => cfg.sqlite_attachments.push(spec),
                Err(e) => {
                    eprintln!("dana kernel: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--show-sensitive=") {
            match parse_comma_tags(v) {
                Ok(tags) => cfg.show_sensitive = cfg.show_sensitive.union(&tags),
                Err(e) => {
                    eprintln!("dana kernel: invalid `--show-sensitive`: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--host" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--host` requires a value");
                        return 2;
                    };
                    cfg.host = v.clone();
                }
                "--port" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--port` requires a port number");
                        return 2;
                    };
                    let Ok(p) = v.parse::<u16>() else {
                        eprintln!("dana kernel: invalid `--port {v}`");
                        return 2;
                    };
                    cfg.port = p;
                }
                "--token" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--token` requires a value");
                        return 2;
                    };
                    cfg.token = v.clone();
                }
                "--ready-file" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--ready-file` requires a path");
                        return 2;
                    };
                    cfg.ready_file = Some(PathBuf::from(v));
                }
                "--work-dir" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--work-dir` requires a directory path");
                        return 2;
                    };
                    cfg.work_dir = PathBuf::from(v);
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(v));
                }
                "--db" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(v) {
                        Ok(pair) => cfg.db_bindings.push(pair),
                        Err(e) => {
                            eprintln!("dana kernel: {e}");
                            return 2;
                        }
                    }
                }
                "--attach" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--attach` requires `[DB:]schema=PATH`");
                        return 2;
                    };
                    match parse_attach_spec(v) {
                        Ok(spec) => cfg.sqlite_attachments.push(spec),
                        Err(e) => {
                            eprintln!("dana kernel: {e}");
                            return 2;
                        }
                    }
                }
                "--show-sensitive" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana kernel: `--show-sensitive` requires comma-separated tags");
                        return 2;
                    };
                    match parse_comma_tags(v) {
                        Ok(tags) => cfg.show_sensitive = cfg.show_sensitive.union(&tags),
                        Err(e) => {
                            eprintln!("dana kernel: invalid `--show-sensitive`: {e}");
                            return 2;
                        }
                    }
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana kernel [--host 127.0.0.1] [--port N] [--token TOK] [--ready-file PATH] [--work-dir DIR] [--policy FILE] [--schema-lock FILE] [--db Name=URI]... [--attach [DB:]schema=PATH]... [--show-sensitive TAGS]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana kernel: unknown flag `{flag}`");
                    return 2;
                }
                other => {
                    eprintln!("dana kernel: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let mut sm = SourceMap::new();
    cfg.policy =
        match load_policy_from_dir_or_ancestors(&cfg.work_dir, policy_path.as_deref(), &mut sm) {
            Ok(p) => p,
            Err(d) => {
                eprint!("{}", render_diagnostic(&d, &sm));
                return 1;
            }
        };
    cfg.schema_lock =
        match load_schema_lock_for(&cfg.work_dir.join("notebook.dana"), lock_path.as_deref()) {
            Ok(l) => l,
            Err(d) => {
                eprint!("{}", render_diagnostic(&d, &sm));
                return 1;
            }
        };

    run_kernel_blocking(cfg)
}

fn cmd_infer_schema(args: &[String]) -> i32 {
    enum CliInferFormat {
        Text(InferFormat),
        Parquet,
        Xlsx,
    }

    let mut data_path: Option<PathBuf> = None;
    let mut schema_name: Option<String> = None;
    let mut sample_rows: usize = 10_000;
    let mut format_override: Option<CliInferFormat> = None;
    let mut sheet: Option<String> = None;
    let mut include_hints = false;
    let mut json_out = false;
    let mut i = 0;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--name=") {
            schema_name = Some(v.to_string());
            i += 1;
            continue;
        }
        if let Some(v) = arg.strip_prefix("--sample-rows=") {
            match v.parse::<usize>() {
                Ok(n) if n > 0 => sample_rows = n,
                _ => {
                    eprintln!("dana infer-schema: invalid `--sample-rows` `{v}`");
                    return 2;
                }
            }
            i += 1;
            continue;
        }
        if let Some(v) = arg.strip_prefix("--format=") {
            format_override = match v.to_ascii_lowercase().as_str() {
                "csv" => Some(CliInferFormat::Text(InferFormat::Csv)),
                "tsv" => Some(CliInferFormat::Text(InferFormat::Tsv)),
                "jsonl" | "ndjson" => Some(CliInferFormat::Text(InferFormat::Jsonl)),
                "parquet" => Some(CliInferFormat::Parquet),
                "xlsx" => Some(CliInferFormat::Xlsx),
                other => {
                    eprintln!("dana infer-schema: unsupported format `{other}`");
                    return 2;
                }
            };
            i += 1;
            continue;
        }
        if let Some(v) = arg.strip_prefix("--sheet=") {
            sheet = Some(v.to_string());
            i += 1;
            continue;
        }
        match arg {
            "--name" => {
                i += 1;
                let Some(n) = args.get(i) else {
                    eprintln!("dana infer-schema: `--name` requires a schema identifier");
                    return 2;
                };
                schema_name = Some(n.clone());
            }
            "--sample-rows" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    eprintln!("dana infer-schema: `--sample-rows` requires a positive integer");
                    return 2;
                };
                match raw.parse::<usize>() {
                    Ok(n) if n > 0 => sample_rows = n,
                    _ => {
                        eprintln!("dana infer-schema: invalid `--sample-rows` `{raw}`");
                        return 2;
                    }
                }
            }
            "--sheet" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("dana infer-schema: `--sheet` requires a worksheet name");
                    return 2;
                };
                sheet = Some(v.clone());
            }
            "--hints" => include_hints = true,
            "--json" => json_out = true,
            "--format" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    eprintln!(
                        "dana infer-schema: `--format` requires csv, tsv, jsonl, parquet, or xlsx"
                    );
                    return 2;
                };
                format_override = match raw.to_ascii_lowercase().as_str() {
                    "csv" => Some(CliInferFormat::Text(InferFormat::Csv)),
                    "tsv" => Some(CliInferFormat::Text(InferFormat::Tsv)),
                    "jsonl" | "ndjson" => Some(CliInferFormat::Text(InferFormat::Jsonl)),
                    "parquet" => Some(CliInferFormat::Parquet),
                    "xlsx" => Some(CliInferFormat::Xlsx),
                    other => {
                        eprintln!("dana infer-schema: unsupported format `{other}`");
                        return 2;
                    }
                };
            }
            "--help" | "-h" => {
                println!(
                    "usage: dana infer-schema <DATA_FILE> [--name Schema] [--sample-rows N] [--format csv|tsv|jsonl|parquet|xlsx] [--sheet NAME] [--hints]"
                );
                return 0;
            }
            flag if flag.starts_with('-') => {
                eprintln!("dana infer-schema: unknown flag `{flag}`");
                return 2;
            }
            p if data_path.is_none() => data_path = Some(PathBuf::from(p)),
            other => {
                eprintln!("dana infer-schema: unexpected argument `{other}`");
                return 2;
            }
        }
        i += 1;
    }

    let Some(path) = data_path else {
        eprintln!("dana infer-schema: missing data file path");
        return 2;
    };
    let name = match schema_name {
        Some(n) => {
            if !is_valid_schema_cap_name(&n) {
                eprintln!(
                    "dana infer-schema: invalid schema name `{n}` (must match `[A-Z][A-Za-z0-9_]*`)"
                );
                return 2;
            }
            n
        }
        None => default_schema_name_from_path(&path),
    };
    let lower_inner = strip_compression_ext(&path.to_string_lossy()).to_ascii_lowercase();
    let res = match format_override {
        Some(CliInferFormat::Parquet) => infer_parquet_schema_from_file(&path, &name),
        Some(CliInferFormat::Xlsx) => infer_xlsx_schema_from_file(&path, sheet.as_deref(), &name),
        Some(CliInferFormat::Text(fmt)) => {
            infer_schema_from_file(&path, &name, Some(fmt), sample_rows)
        }
        None if lower_inner.ends_with(".parquet") => infer_parquet_schema_from_file(&path, &name),
        None if lower_inner.ends_with(".xlsx") => {
            infer_xlsx_schema_from_file(&path, sheet.as_deref(), &name)
        }
        None => infer_schema_from_file(&path, &name, None, sample_rows),
    };
    match res {
        Ok(schema) => {
            if json_out {
                let cols: Vec<JsonValue> = schema
                    .cols
                    .iter()
                    .map(|c| {
                        JsonValue::Object(vec![
                            ("name".to_string(), JsonValue::Str(c.name.clone())),
                            (
                                "type".to_string(),
                                JsonValue::Str(c.ty.dana_name().to_string()),
                            ),
                            ("nullable".to_string(), JsonValue::Bool(c.nullable)),
                            (
                                "non_null_count".to_string(),
                                JsonValue::Number(c.non_null_count.to_string()),
                            ),
                            (
                                "tags".to_string(),
                                JsonValue::Array(
                                    c.tags.iter().cloned().map(JsonValue::Str).collect(),
                                ),
                            ),
                        ])
                    })
                    .collect();
                println!(
                    "{}",
                    to_json_compact(&JsonValue::Object(vec![
                        ("ok".to_string(), JsonValue::Bool(true)),
                        ("name".to_string(), JsonValue::Str(schema.name.clone())),
                        (
                            "rows_sampled".to_string(),
                            JsonValue::Number(schema.rows_sampled.to_string()),
                        ),
                        ("columns".to_string(), JsonValue::Array(cols)),
                        (
                            "dana_schema".to_string(),
                            JsonValue::Str(schema.render_dana_with_hints(include_hints)),
                        ),
                    ]))
                );
            } else {
                print!("{}", schema.render_dana_with_hints(include_hints));
            }
            0
        }
        Err(msg) => {
            if json_out {
                println!(
                    "{}",
                    to_json_compact(&JsonValue::Object(vec![
                        ("ok".to_string(), JsonValue::Bool(false)),
                        ("error".to_string(), JsonValue::Str(msg)),
                    ]))
                );
            } else {
                eprintln!("dana infer-schema: {msg}");
            }
            1
        }
    }
}

fn is_valid_schema_cap_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_uppercase() && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn cmd_fake(args: &[String]) -> i32 {
    let mut script_path: Option<PathBuf> = None;
    let mut schema_name: Option<String> = None;
    let mut rows: usize = 100;
    let mut seed: u64 = 1;
    let mut format: Option<FakeFormat> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--schema" => {
                i += 1;
                let Some(s) = args.get(i) else {
                    eprintln!("dana fake: `--schema` requires a schema name");
                    return 2;
                };
                schema_name = Some(s.clone());
            }
            "--rows" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    eprintln!("dana fake: `--rows` requires a non-negative integer");
                    return 2;
                };
                match raw.parse::<usize>() {
                    Ok(n) => rows = n,
                    Err(_) => {
                        eprintln!("dana fake: invalid `--rows` `{raw}`");
                        return 2;
                    }
                }
            }
            "--seed" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    eprintln!("dana fake: `--seed` requires a u64 integer");
                    return 2;
                };
                match raw.parse::<u64>() {
                    Ok(s) => seed = s,
                    Err(_) => {
                        eprintln!("dana fake: invalid `--seed` `{raw}`");
                        return 2;
                    }
                }
            }
            "--format" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    eprintln!("dana fake: `--format` requires csv, tsv, or jsonl");
                    return 2;
                };
                format = match raw.to_ascii_lowercase().as_str() {
                    "csv" => Some(FakeFormat::Csv),
                    "tsv" => Some(FakeFormat::Tsv),
                    "jsonl" | "ndjson" => Some(FakeFormat::Jsonl),
                    other => {
                        eprintln!("dana fake: unsupported format `{other}`");
                        return 2;
                    }
                };
            }
            "--out" => {
                i += 1;
                let Some(p) = args.get(i) else {
                    eprintln!("dana fake: `--out` requires an output path");
                    return 2;
                };
                out_path = Some(PathBuf::from(p));
            }
            "--help" | "-h" => {
                println!(
                    "usage: dana fake <FILE.dana> [--schema Name] [--rows N] [--seed S] [--format csv|tsv|jsonl] [--out PATH]"
                );
                return 0;
            }
            flag if flag.starts_with('-') => {
                eprintln!("dana fake: unknown flag `{flag}`");
                return 2;
            }
            p if script_path.is_none() => script_path = Some(PathBuf::from(p)),
            other => {
                eprintln!("dana fake: unexpected argument `{other}`");
                return 2;
            }
        }
        i += 1;
    }

    let Some(path) = script_path else {
        eprintln!("dana fake: missing `.dana` file path");
        return 2;
    };

    let mut sm = SourceMap::new();
    let policy = match load_policy_for(&path, None, &mut sm) {
        Ok(p) => p,
        Err(d) => {
            eprint!("{}", render_diagnostic(&d, &sm));
            return 1;
        }
    };
    let resolved = match resolve_path(&path, policy, &mut sm) {
        Ok(r) => r,
        Err(ds) => {
            for d in &ds {
                eprint!("{}", render_diagnostic(d, &sm));
            }
            return 1;
        }
    };
    let checked = match check_resolved(&resolved, &sm) {
        Ok(c) => c,
        Err(ds) => {
            for d in &ds {
                eprint!("{}", render_diagnostic(d, &sm));
            }
            return 1;
        }
    };
    let lowered = match lower_program(checked) {
        Ok(l) => l,
        Err(d) => {
            eprint!("{}", render_diagnostic(&d, &sm));
            return 1;
        }
    };

    let target_schema = match &schema_name {
        Some(name) => match lowered.exec.find_schema(name) {
            Some(s) => s,
            None => {
                eprintln!("dana fake: unknown schema `{name}` in `{}`", path.display());
                return 1;
            }
        },
        None => match lowered.exec.schemas.first() {
            Some(s) => s,
            None => {
                eprintln!(
                    "dana fake: no `schema` declarations found in `{}`",
                    path.display()
                );
                return 1;
            }
        },
    };

    let chosen_fmt = format.unwrap_or_else(|| {
        if let Some(op) = &out_path {
            let inner = crate::formats::compress::strip_compression_ext(&op.to_string_lossy())
                .to_ascii_lowercase();
            if inner.ends_with(".tsv") {
                FakeFormat::Tsv
            } else if inner.ends_with(".jsonl") || inner.ends_with(".ndjson") {
                FakeFormat::Jsonl
            } else {
                FakeFormat::Csv
            }
        } else {
            FakeFormat::Csv
        }
    });

    if let Some(op) = out_path {
        let comp = detect_compression_path(&op.to_string_lossy());
        let res = File::create(&op).and_then(|f| {
            let mut enc = AutoEncodeWriter::new(BufWriter::new(f), comp)?;
            write_fake_rows(&mut enc, target_schema, rows, seed, chosen_fmt)?;
            enc.finish()?;
            Ok(())
        });
        if let Err(e) = res {
            eprintln!("dana fake: failed writing `{}`: {e}", op.display());
            return 1;
        }
        0
    } else {
        let stdout = io::stdout();
        let mut handle = BufWriter::new(stdout.lock());
        if let Err(e) = write_fake_rows(&mut handle, target_schema, rows, seed, chosen_fmt) {
            eprintln!("dana fake: write error: {e}");
            return 1;
        }
        if let Err(e) = std::io::Write::flush(&mut handle) {
            eprintln!("dana fake: flush error: {e}");
            return 1;
        }
        0
    }
}

fn read_secret_file_binding(raw: &str) -> Result<(String, String), String> {
    let (name, path) = parse_named_kv_binding(
        raw,
        "--secret-file",
        "Name=PATH",
        "both secret name and file path must be non-empty",
    )?;
    let mut secret = fs::read_to_string(&path)
        .map_err(|e| format!("cannot read `--secret-file` for `{name}`: {e}"))?;
    while secret.ends_with('\n') || secret.ends_with('\r') {
        secret.pop();
    }
    Ok((name, secret))
}

fn validate_required_entry_secrets(
    prog: &crate::runtime::ExecProgram,
    cfg: &RunConfig,
) -> Result<(), String> {
    let Some(entry_name) = &prog.entry else {
        return Ok(());
    };
    let Some(entry_fn) = prog.find_fun(entry_name) else {
        return Ok(());
    };
    for (_, plty) in &entry_fn.params {
        let Ty::Secret(name) = &plty.ty else {
            continue;
        };
        let value = cfg
            .secret_bindings
            .get(name)
            .cloned()
            .or_else(|| std::env::var(name.to_ascii_uppercase()).ok());
        match value {
            None => {
                return Err(format!(
                    "missing required Secret(\"{name}\"): set environment variable `{}` or pass `--secret-file {name}=PATH`",
                    name.to_ascii_uppercase()
                ));
            }
            Some(v) if v.is_empty() => {
                return Err(format!("Secret(\"{name}\") must not be empty"));
            }
            Some(_) => {}
        }
    }
    Ok(())
}

fn parse_db_binding(raw: &str) -> Result<(String, String), String> {
    parse_named_kv_binding(
        raw,
        "--db",
        "Name=URI",
        "both database name and URI must be non-empty",
    )
}

fn parse_cap_kv_binding(raw: &str, flag: &str, expected: &str) -> Result<(String, String), String> {
    let (name, val) =
        parse_named_kv_binding(raw, flag, expected, "both name and value must be non-empty")?;
    if !name.starts_with(|c: char| c.is_ascii_uppercase())
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(format!(
            "invalid `{flag}` capability name `{name}` (expected CapName like `MoShop`)"
        ));
    }
    Ok((name, val))
}

fn parse_named_kv_binding(
    raw: &str,
    flag: &str,
    expected: &str,
    empty_err: &str,
) -> Result<(String, String), String> {
    let Some((name, val)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `{flag}` argument `{raw}` (expected `{expected}`)"
        ));
    };
    let name = name.trim();
    let val = val.trim();
    if name.is_empty() || val.is_empty() {
        return Err(format!("invalid `{flag}` argument `{raw}` ({empty_err})"));
    }
    Ok((name.to_string(), val.to_string()))
}

fn parse_dialect(raw: &str) -> Result<SqlDialect, String> {
    match raw.to_ascii_lowercase().as_str() {
        "sqlite" => Ok(SqlDialect::Sqlite),
        "postgres" | "postgresql" | "pg" => Ok(SqlDialect::Postgres),
        other => Err(format!(
            "unsupported dialect `{other}` (expected `sqlite` or `postgres`)"
        )),
    }
}

/// Load explicit `--schema-lock` file, or auto-discover `schema.lock` beside `script_path`
/// or in an ancestor directory (stopping at a `.git` root).
fn load_schema_lock_for(
    script_path: &Path,
    explicit: Option<&Path>,
) -> Result<Option<SchemaLockFile>, Diagnostic> {
    let chosen = match explicit {
        Some(p) => Some(p.to_path_buf()),
        None => {
            let start_dir = script_path.parent().and_then(|d| {
                if d.as_os_str().is_empty() {
                    std::env::current_dir().ok()
                } else {
                    Some(d.to_path_buf())
                }
            });
            match start_dir {
                Some(dir) => crate::db::schema_lock::discover_schema_lock(&dir).map_err(|e| {
                    Diagnostic::error(
                        DiagCode::IoError,
                        format!("cannot discover schema.lock from `{}`: {e}", dir.display()),
                    )
                })?,
                None => None,
            }
        }
    };
    let Some(p) = chosen else {
        return Ok(None);
    };
    let src = fs::read_to_string(&p).map_err(|e| {
        Diagnostic::error(
            DiagCode::IoError,
            format!("cannot read schema.lock `{}`: {e}", p.display()),
        )
    })?;
    parse_schema_lock(&src).map(Some).map_err(|e| {
        Diagnostic::error(
            DiagCode::SchemaError,
            format!("invalid schema.lock `{}`: {e}", p.display()),
        )
    })
}

/// Load explicit `--policy` file, or auto-discover `dana.policy` beside `script_path` or in an ancestor.
fn load_policy_for(
    script_path: &Path,
    explicit: Option<&Path>,
    sm: &mut SourceMap,
) -> Result<Option<Policy>, Diagnostic> {
    let start_dir = match script_path.parent() {
        Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
        _ => std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
    };
    load_policy_from_dir_or_ancestors(&start_dir, explicit, sm)
}

fn cmd_verify(args: &[String]) -> i32 {
    let mut artifact: Option<PathBuf> = None;
    let mut pubkey_spec: Option<String> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut json_out = false;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--pubkey=") {
            pubkey_spec = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else {
            match arg {
                "--pubkey" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana verify: `--pubkey` requires a hex public key or file path");
                        return 2;
                    };
                    pubkey_spec = Some(v.clone());
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana verify: `--policy` requires a `dana.policy` file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--json" => json_out = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana verify <ARTIFACT> [--pubkey HEX_OR_FILE] [--policy FILE] [--json]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana verify: unknown flag `{flag}`");
                    return 2;
                }
                p if artifact.is_none() => artifact = Some(PathBuf::from(p)),
                other => {
                    eprintln!("dana verify: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let Some(path) = artifact else {
        eprintln!("dana verify: missing artifact path");
        return 2;
    };

    let emit_verify_err = |msg: String, status: i32| -> i32 {
        if json_out {
            println!(
                "{}",
                to_json_compact(&JsonValue::Object(vec![
                    ("ok".to_string(), JsonValue::Bool(false)),
                    ("error".to_string(), JsonValue::Str(msg)),
                ]))
            );
        } else {
            eprintln!("dana verify: FAILED: {msg}");
        }
        status
    };

    let trusted_keys: Vec<String> = match pubkey_spec {
        Some(raw) => {
            let p = Path::new(&raw);
            if p.is_file() {
                match fs::read_to_string(p) {
                    Ok(s) => vec![s.trim().to_string()],
                    Err(e) => {
                        return emit_verify_err(
                            format!("cannot read pubkey `{}`: {e}", p.display()),
                            2,
                        );
                    }
                }
            } else {
                vec![raw]
            }
        }
        None => match load_policy_for_dir(Path::new("."), policy_path.as_deref()) {
            Ok(Some(pol)) => pol.trusted_pubkeys,
            Ok(None) => Vec::new(),
            Err(d) => return emit_verify_err(d.message().to_string(), 1),
        },
    };

    match verify_artifact_trusted(&path, &trusted_keys) {
        Ok(rep) => {
            if json_out {
                println!(
                    "{}",
                    to_json_compact(&JsonValue::Object(vec![
                        ("ok".to_string(), JsonValue::Bool(true)),
                        ("artifact".to_string(), JsonValue::Str(rep.artifact_path)),
                        (
                            "source".to_string(),
                            JsonValue::Str(rep.source_kind.to_string())
                        ),
                        ("public_key".to_string(), JsonValue::Str(rep.public_key_hex)),
                        (
                            "artifact_sha256".to_string(),
                            JsonValue::Str(rep.artifact_sha256)
                        ),
                        ("formal_tier".to_string(), JsonValue::Str(rep.formal_tier)),
                    ]))
                );
            } else {
                println!(
                    "VERIFIED {} (source={}, tier={}, pubkey={}, sha256={})",
                    rep.artifact_path,
                    rep.source_kind,
                    rep.formal_tier,
                    rep.public_key_hex,
                    rep.artifact_sha256
                );
            }
            0
        }
        Err(msg) => emit_verify_err(msg, 1),
    }
}

fn cmd_lsp(args: &[String]) -> i32 {
    let mut work_dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--work-dir=") {
            work_dir = PathBuf::from(v);
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(v));
        } else {
            match arg {
                "--work-dir" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana lsp: `--work-dir` requires a directory");
                        return 2;
                    };
                    work_dir = PathBuf::from(v);
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana lsp: `--policy` requires a file");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana lsp: `--schema-lock` requires a file");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(v));
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana lsp [--work-dir DIR] [--policy FILE] [--schema-lock FILE]"
                    );
                    return 0;
                }
                other => {
                    eprintln!("dana lsp: unknown argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }
    let policy = load_policy_for_dir(&work_dir, policy_path.as_deref())
        .ok()
        .flatten();
    let schema_lock = load_schema_lock_for(&work_dir.join("main.dana"), lock_path.as_deref())
        .ok()
        .flatten();
    let cfg = crate::lsp::LspConfig {
        work_dir,
        policy,
        schema_lock,
    };
    if let Err(e) = crate::lsp::run_lsp_stdio(cfg) {
        eprintln!("dana lsp: {e}");
        return 1;
    }
    0
}

fn cmd_lineage(args: &[String]) -> i32 {
    let mut fmt = crate::lineage::LineageFormat::Mermaid;
    let mut out_path: Option<PathBuf> = None;
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--format=") {
            match crate::lineage::LineageFormat::parse(v) {
                Ok(f) => fmt = f,
                Err(e) => {
                    eprintln!("dana lineage: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--out=") {
            out_path = Some(PathBuf::from(v));
        } else {
            match arg {
                "--format" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!(
                            "dana lineage: `--format` requires mermaid|html|json|openlineage"
                        );
                        return 2;
                    };
                    match crate::lineage::LineageFormat::parse(v) {
                        Ok(f) => fmt = f,
                        Err(e) => {
                            eprintln!("dana lineage: {e}");
                            return 2;
                        }
                    }
                }
                "--out" | "-o" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana lineage: `--out` requires a file path");
                        return 2;
                    };
                    out_path = Some(PathBuf::from(v));
                }
                "--help" | "-h" => {
                    println!(
                        "usage: dana lineage [--format mermaid|html|json|openlineage] [--out FILE] [PATH...]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana lineage: unknown flag `{flag}`");
                    return 2;
                }
                p => paths.push(PathBuf::from(p)),
            }
        }
        i += 1;
    }
    if paths.is_empty() {
        paths.push(PathBuf::from("."));
    }
    let files = match expand_dana_paths(&paths) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("dana lineage: {e}");
            return 2;
        }
    };
    let index = match crate::lineage::build_codebase_index(&files) {
        Ok(idx) => idx,
        Err(e) => {
            eprintln!("dana lineage: {e}");
            return 1;
        }
    };
    let rendered = crate::lineage::render_lineage(&index, fmt);
    if let Some(p) = out_path {
        if let Err(e) = fs::write(&p, rendered) {
            eprintln!("dana lineage: cannot write `{}`: {e}", p.display());
            return 1;
        }
    } else {
        print!("{rendered}");
    }
    0
}

fn cmd_index(args: &[String]) -> i32 {
    let mut paths: Vec<PathBuf> = Vec::new();
    for a in args {
        if matches!(a.as_str(), "--help" | "-h") {
            println!("usage: dana index [--json] [PATH...]");
            return 0;
        } else if a == "--json" {
            continue;
        } else if a.starts_with('-') {
            eprintln!("dana index: unknown flag `{a}`");
            return 2;
        } else {
            paths.push(PathBuf::from(a));
        }
    }
    if paths.is_empty() {
        paths.push(PathBuf::from("."));
    }
    let files = match expand_dana_paths(&paths) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("dana index: {e}");
            return 2;
        }
    };
    let index = match crate::lineage::build_codebase_index(&files) {
        Ok(idx) => idx,
        Err(e) => {
            eprintln!("dana index: {e}");
            return 1;
        }
    };
    print!("{}", crate::lineage::render_index_json(&index));
    0
}

fn cmd_replay(args: &[String]) -> i32 {
    let mut quarantine_path: Option<PathBuf> = None;
    let mut schema_file: Option<PathBuf> = None;
    let mut schema_name: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut fixes: Vec<crate::formats::quarantine::ReplayFix> = Vec::new();
    let mut json_out = false;
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--schema-file=") {
            schema_file = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--schema=") {
            schema_name = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--out=") {
            out_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--fix=") {
            match parse_replay_fix(v, false) {
                Ok(f) => fixes.push(f),
                Err(e) => {
                    eprintln!("dana replay: {e}");
                    return 2;
                }
            }
        } else if let Some(v) = arg.strip_prefix("--fix-row=") {
            match parse_replay_fix(v, true) {
                Ok(f) => fixes.push(f),
                Err(e) => {
                    eprintln!("dana replay: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--schema-file" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana replay: `--schema-file` requires a `.dana` file");
                        return 2;
                    };
                    schema_file = Some(PathBuf::from(v));
                }
                "--schema" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana replay: `--schema` requires a schema name");
                        return 2;
                    };
                    schema_name = Some(v.clone());
                }
                "--out" | "-o" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana replay: `--out` requires a file path");
                        return 2;
                    };
                    out_path = Some(PathBuf::from(v));
                }
                "--fix" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana replay: `--fix` requires `col=val`");
                        return 2;
                    };
                    match parse_replay_fix(v, false) {
                        Ok(f) => fixes.push(f),
                        Err(e) => {
                            eprintln!("dana replay: {e}");
                            return 2;
                        }
                    }
                }
                "--fix-row" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana replay: `--fix-row` requires `N:col=val`");
                        return 2;
                    };
                    match parse_replay_fix(v, true) {
                        Ok(f) => fixes.push(f),
                        Err(e) => {
                            eprintln!("dana replay: {e}");
                            return 2;
                        }
                    }
                }
                "--json" => json_out = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana replay <QUARANTINE.jsonl> --schema-file <FILE.dana> --schema <Name> [--fix col=val]... [--fix-row N:col=val]... [--out PATH] [--json]"
                    );
                    return 0;
                }
                flag if flag.starts_with('-') => {
                    eprintln!("dana replay: unknown flag `{flag}`");
                    return 2;
                }
                p if quarantine_path.is_none() => quarantine_path = Some(PathBuf::from(p)),
                other => {
                    eprintln!("dana replay: unexpected argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let (Some(q_path), Some(s_file), Some(s_name)) = (quarantine_path, schema_file, schema_name)
    else {
        eprintln!("dana replay: requires <QUARANTINE.jsonl>, `--schema-file`, and `--schema`");
        return 2;
    };

    let mut sm = SourceMap::new();
    let resolved = match resolve_path(&s_file, None, &mut sm) {
        Ok(r) => r,
        Err(ds) => {
            for d in &ds {
                eprint!("{}", render_diagnostic(d, &sm));
            }
            return 1;
        }
    };
    let checked = match check_resolved_with_lock(&resolved, &sm, None) {
        Ok(c) => c,
        Err(ds) => {
            for d in &ds {
                eprint!("{}", render_diagnostic(d, &sm));
            }
            return 1;
        }
    };
    let Some(cs) = checked.exec.schemas.iter().find(|s| s.decl.name == s_name) else {
        eprintln!(
            "dana replay: schema `{s_name}` not found in `{}`",
            s_file.display()
        );
        return 1;
    };
    let records = match crate::formats::quarantine::read_quarantine_jsonl(&q_path) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("dana replay: {e}");
            return 1;
        }
    };
    let outcome = crate::formats::quarantine::replay_quarantine_records(
        &records,
        &cs.decl.schema.cols,
        &fixes,
    );
    if let Some(ref out_p) = out_path {
        let csv = crate::formats::quarantine::render_healed_csv(&outcome.healed);
        if let Err(e) = fs::write(out_p, csv) {
            eprintln!("dana replay: cannot write `{}`: {e}", out_p.display());
            return 1;
        }
    }
    if json_out {
        println!(
            "{}",
            to_json_compact(&JsonValue::Object(vec![
                (
                    "ok".to_string(),
                    JsonValue::Bool(outcome.remaining.is_empty())
                ),
                (
                    "healed_rows".to_string(),
                    JsonValue::Number(outcome.healed.rows.len().to_string())
                ),
                (
                    "remaining_bad_rows".to_string(),
                    JsonValue::Number(outcome.remaining.len().to_string())
                ),
            ]))
        );
    } else {
        println!(
            "replayed {} quarantined row(s): {} healed, {} still invalid",
            records.len(),
            outcome.healed.rows.len(),
            outcome.remaining.len()
        );
    }
    if outcome.remaining.is_empty() { 0 } else { 1 }
}

fn parse_replay_fix(
    raw: &str,
    with_row: bool,
) -> Result<crate::formats::quarantine::ReplayFix, String> {
    if with_row {
        let Some((row_s, kv)) = raw.split_once(':') else {
            return Err(format!(
                "invalid `--fix-row` `{raw}` (expected `N:col=val`)"
            ));
        };
        let row_n = row_s
            .trim()
            .parse::<usize>()
            .map_err(|_| format!("invalid row number `{row_s}`"))?;
        let Some((c, v)) = kv.split_once('=') else {
            return Err(format!(
                "invalid `--fix-row` `{raw}` (expected `N:col=val`)"
            ));
        };
        Ok(crate::formats::quarantine::ReplayFix {
            row_number: Some(row_n),
            column: c.trim().trim_start_matches('.').to_string(),
            value: v.to_string(),
        })
    } else {
        let Some((c, v)) = raw.split_once('=') else {
            return Err(format!("invalid `--fix` `{raw}` (expected `col=val`)"));
        };
        Ok(crate::formats::quarantine::ReplayFix {
            row_number: None,
            column: c.trim().trim_start_matches('.').to_string(),
            value: v.to_string(),
        })
    }
}

fn metric_signer(
    key_path: Option<&Path>,
    ephemeral: bool,
) -> Result<Option<crate::ffi::crypto::Ed25519Keypair>, String> {
    if key_path.is_some() && ephemeral {
        return Err("choose either --attest-key or --ephemeral-dev-key".to_owned());
    }
    if key_path.is_some() || ephemeral {
        load_or_generate_keypair(key_path).map(Some)
    } else {
        Ok(None)
    }
}

fn cmd_metric(args: &[String]) -> i32 {
    let usage = "usage: dana metric eval <FILE> <METRIC> [--inputs JSON] [--db Name=URI] [--attest-key FILE | --ephemeral-dev-key] [--out-receipt PATH]";
    if args
        .iter()
        .any(|arg| matches!(arg.as_str(), "--help" | "-h"))
    {
        println!("{usage}");
        return 0;
    }
    let [command, file, selector, options @ ..] = args else {
        eprintln!("{usage}");
        return 2;
    };
    if command != "eval" || file.starts_with('-') || selector.starts_with('-') {
        eprintln!("{usage}");
        return 2;
    }
    let run = || -> Result<JsonValue, String> {
        let mut key_path = None;
        let mut ephemeral = false;
        let mut out_path = None;
        let mut db_bindings = std::collections::HashMap::new();
        let mut inputs = JsonValue::Object(Vec::new());
        let mut options = options.iter();
        while let Some(flag) = options.next() {
            let (flag, inline) = flag
                .split_once('=')
                .map_or((flag.as_str(), None), |(key, value)| (key, Some(value)));
            let mut value = || {
                inline
                    .or_else(|| options.next().map(String::as_str))
                    .ok_or_else(|| format!("{flag} requires a value"))
            };
            match flag {
                "--attest-key" => key_path = Some(PathBuf::from(value()?)),
                "--ephemeral-dev-key" if inline.is_none() => ephemeral = true,
                "--out-receipt" => out_path = Some(PathBuf::from(value()?)),
                "--db" => {
                    let (name, uri) = parse_db_binding(value()?)?;
                    if db_bindings.insert(name.clone(), uri).is_some() {
                        return Err(format!("duplicate database binding {name}"));
                    }
                }
                "--inputs" => {
                    inputs =
                        crate::formats::json::parse_json(value()?).map_err(|err| err.to_string())?
                }
                _ => return Err(format!("unknown metric option {flag}")),
            }
        }
        let signer = metric_signer(key_path.as_deref(), ephemeral)?;
        if let Some(path) = &out_path {
            if signer.is_none() {
                return Err("--out-receipt requires an attestation key".to_owned());
            }
            if !path.to_string_lossy().ends_with(".dana-receipt.json") {
                return Err("--out-receipt requires a .dana-receipt.json filename".to_owned());
            }
        }

        let path = Path::new(file);
        let work_dir = path
            .parent()
            .filter(|dir| !dir.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let lock_path = crate::db::schema_lock::discover_schema_lock(work_dir)
            .map_err(|err| err.to_string())?;
        let policy_path = discover_policy_path(work_dir);
        let schema_lock =
            load_schema_lock_for(path, lock_path.as_deref()).map_err(|d| d.message().to_owned())?;
        let policy = load_policy_for(path, policy_path.as_deref(), &mut SourceMap::new())
            .map_err(|d| d.message().to_owned())?;
        let (lowered, hash) = crate::metric::load_metric_program(
            path,
            policy,
            schema_lock.as_ref(),
            policy_path.as_deref(),
            lock_path.as_deref(),
        )?;
        let config = RunConfig {
            work_dir: Some(work_dir.to_path_buf()),
            confine_read_files: true,
            db_bindings,
            schema_lock,
            ..RunConfig::default()
        };
        let inputs = inputs.as_object().ok_or("--inputs must be a JSON object")?;
        let (result, receipt) = crate::metric::evaluate_metric(
            &lowered,
            selector,
            inputs,
            config,
            hash,
            signer.as_ref(),
        )?;
        if let (Some(path), Some(receipt)) = (out_path, receipt) {
            let staged = crate::attest::StagedWrite::new(&path, true, |file| {
                use std::io::Write as _;
                writeln!(file, "{}", crate::attest::receipt_to_json(&receipt))
            })
            .map_err(|err| err.to_string())?;
            staged.publish().map_err(|err| err.to_string())?;
        }
        Ok(result)
    };
    match run() {
        Ok(result) => {
            println!("{}", to_json_compact(&result));
            0
        }
        Err(err) => {
            eprintln!("dana metric eval: {err}");
            1
        }
    }
}

fn cmd_mcp(args: &[String]) -> i32 {
    let mut work_dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut policy_path: Option<PathBuf> = None;
    let mut lock_path: Option<PathBuf> = None;
    let mut attest_key = None;
    let mut ephemeral_dev_key = false;
    let mut db_bindings: Vec<(String, String)> = Vec::new();
    let mut i = 0usize;

    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(v) = arg.strip_prefix("--work-dir=") {
            work_dir = PathBuf::from(v);
        } else if let Some(v) = arg.strip_prefix("--policy=") {
            policy_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--schema-lock=") {
            lock_path = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--attest-key=") {
            attest_key = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--db=") {
            match parse_db_binding(v) {
                Ok(pair) => db_bindings.push(pair),
                Err(e) => {
                    eprintln!("dana mcp: {e}");
                    return 2;
                }
            }
        } else {
            match arg {
                "--work-dir" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana mcp: `--work-dir` requires a directory");
                        return 2;
                    };
                    work_dir = PathBuf::from(v);
                }
                "--policy" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana mcp: `--policy` requires a file path");
                        return 2;
                    };
                    policy_path = Some(PathBuf::from(v));
                }
                "--schema-lock" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana mcp: `--schema-lock` requires a file path");
                        return 2;
                    };
                    lock_path = Some(PathBuf::from(v));
                }
                "--db" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        eprintln!("dana mcp: `--db` requires `Name=URI`");
                        return 2;
                    };
                    match parse_db_binding(v) {
                        Ok(pair) => db_bindings.push(pair),
                        Err(e) => {
                            eprintln!("dana mcp: {e}");
                            return 2;
                        }
                    }
                }
                "--attest-key" => {
                    i += 1;
                    let Some(path) = args.get(i) else {
                        eprintln!("dana mcp: --attest-key requires a key file");
                        return 2;
                    };
                    attest_key = Some(PathBuf::from(path));
                }
                "--ephemeral-dev-key" => ephemeral_dev_key = true,
                "--help" | "-h" => {
                    println!(
                        "usage: dana mcp [--work-dir DIR] [--policy FILE] [--schema-lock FILE] [--db Name=URI]... [--attest-key FILE | --ephemeral-dev-key]"
                    );
                    return 0;
                }
                other => {
                    eprintln!("dana mcp: unknown argument `{other}`");
                    return 2;
                }
            }
        }
        i += 1;
    }

    let policy_path = policy_path.or_else(|| discover_policy_path(&work_dir));
    let lock_path = lock_path.or_else(|| {
        crate::db::schema_lock::discover_schema_lock(&work_dir)
            .ok()
            .flatten()
    });
    let policy = match load_policy_for_dir(&work_dir, policy_path.as_deref()) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("dana mcp: {}", d.message());
            return 1;
        }
    };
    let schema_lock = match load_schema_lock_for(&work_dir.join("."), lock_path.as_deref()) {
        Ok(l) => l,
        Err(d) => {
            eprintln!("dana mcp: {}", d.message());
            return 1;
        }
    };

    let attest_key = match attest_key
        .map(|path| {
            let root = work_dir
                .canonicalize()
                .map_err(|err| format!("cannot open work directory: {err}"))?;
            let key = path
                .canonicalize()
                .map_err(|err| format!("cannot open signing key: {err}"))?;
            if key.starts_with(root) {
                return Err("the signing key must be outside the MCP work directory".to_owned());
            }
            Ok(key)
        })
        .transpose()
    {
        Ok(key) => key,
        Err(err) => {
            eprintln!("dana mcp: {err}");
            return 2;
        }
    };
    let signer = match metric_signer(attest_key.as_deref(), ephemeral_dev_key) {
        Ok(signer) => signer,
        Err(err) => {
            eprintln!("dana mcp: {err}");
            return 2;
        }
    };
    if let Err(e) = run_mcp_stdio_signed(
        McpConfig {
            work_dir,
            policy,
            schema_lock,
            db_bindings,
        },
        signer,
        policy_path,
        lock_path,
    ) {
        eprintln!("dana mcp: {e}");
        return 1;
    }
    0
}

pub(crate) fn load_policy_for_dir(
    start_dir: &Path,
    explicit: Option<&Path>,
) -> Result<Option<Policy>, Diagnostic> {
    let mut sm = SourceMap::new();
    load_policy_from_dir_or_ancestors(start_dir, explicit, &mut sm)
}

/// Load explicit `--policy` file, or auto-discover `dana.policy` in `start_dir` or an ancestor
/// directory (stopping at a `.git` root).
fn load_policy_from_dir_or_ancestors(
    start_dir: &Path,
    explicit: Option<&Path>,
    sm: &mut SourceMap,
) -> Result<Option<Policy>, Diagnostic> {
    let chosen = explicit
        .map(Path::to_path_buf)
        .or_else(|| discover_policy_path(start_dir));
    let Some(p) = chosen else {
        return Ok(None);
    };
    let src = fs::read_to_string(&p).map_err(|e| {
        Diagnostic::error(
            DiagCode::IoError,
            format!("cannot read policy `{}`: {e}", p.display()),
        )
    })?;
    let fid = sm.add_file(p.display().to_string(), src.clone());
    parse_policy(fid, &src).map(Some)
}

fn discover_policy_path(start_dir: &Path) -> Option<PathBuf> {
    let start_dir = fs::canonicalize(start_dir).unwrap_or_else(|_| start_dir.to_path_buf());
    for ancestor in start_dir.ancestors() {
        let path = ancestor.join("dana.policy");
        if path.is_file() {
            return Some(path);
        }
        if ancestor.join(".git").exists() {
            break;
        }
    }
    None
}

fn expand_dana_paths(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    for p in inputs {
        if p.is_dir() {
            let mut sub = Vec::new();
            collect_dana_files_rec(p, &mut sub)?;
            sub.sort();
            out.extend(sub);
        } else {
            out.push(p.clone());
        }
    }
    Ok(out)
}

fn collect_dana_files_rec(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|e| format!("cannot read dir `{}`: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let ep = entry.path();
        let name = entry.file_name();
        let name_s = name.to_string_lossy();
        if ep.is_dir() {
            if matches!(
                name_s.as_ref(),
                ".git" | "target" | "vendor" | "node_modules"
            ) || name_s.starts_with('.')
                || ep.join("dana.policy").is_file()
            {
                continue;
            }
            collect_dana_files_rec(&ep, out)?;
        } else if ep.is_file() && ep.extension().and_then(|s| s.to_str()) == Some("dana") {
            out.push(ep);
        }
    }
    Ok(())
}
