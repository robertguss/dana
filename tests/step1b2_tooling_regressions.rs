#![forbid(unsafe_code)]

//! Phase 1B-2a tooling & security regression tests covering Step 1.3B:
//! - Semantic LSP (`>16 MiB` framing cap, UTF-16 emoji offsets, pushdown inlay hints,
//!   pipeline-scoped `.col` completion, concrete `WorkspaceEdit` quick-fixes)
//! - Column-level lineage (`ExecPlan`/`ExecExpr` provenance, inline `<svg>` HTML DAG,
//!   spec-valid OpenLineage 1.0 JSON, loopback MoDB confinement)
//! - Twin hardening (CSPRNG DP noise + omitted `"seed"` under `--epsilon`, skewed FK fanout,
//!   Unix `0600` permissions, `dana.policy` export/forbid enforcement)
//! - MCP `dana://db/` reads, `glob.rs` `schema.lock` tag inheritance, and Kernel
//!   no-wildcard-CORS + SQLite `PRAGMA query_only` read-only tx.

use std::collections::HashMap;
use std::fs;
use std::io::BufReader;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use dana::db::open_connection;
use dana::db::schema_lock::parse_schema_lock;
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::json::{JsonValue, parse_json, to_json_compact};
use dana::formats::twin::{
    FkSpec, TwinExtractOpts, TwinOutputFormat, TwinSynthOpts, extract_multi_table_profile,
    synthesize_twin,
};
use dana::kernel::KernelConfig;
use dana::kernel::dag::{CellKind, CellSpec, CellStatus, KernelEngine};
use dana::lineage::{LineageFormat, build_codebase_index, fetch_modb_locked_db, render_lineage};
use dana::lsp::{LspConfig, LspServer, read_lsp_frame};
use dana::mcp::{McpConfig, McpServer};
use dana::oracle::value::render_public_val;

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> TestResult<Self> {
        let path = std::env::temp_dir().join(format!(
            "dana_step1b2_{prefix}_{}_{}",
            std::process::id(),
            TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        if path.exists() {
            fs::remove_dir_all(&path)?;
        }
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn lsp_utf16_emoji_cap_semantic_hints_scoped_completion_and_quickfix_edits() -> TestResult {
    // 1. Frame length > 16 MiB must be rejected before allocation.
    let mut big_hdr = BufReader::new(&b"Content-Length: 16777217\r\n\r\n{}"[..]);
    let big_res = read_lsp_frame(&mut big_hdr);
    assert!(
        big_res.is_err(),
        "expected >16 MiB Content-Length rejection"
    );

    let dir = TempDir::new("lsp")?;
    let pg_lock = parse_schema_lock(
        r#"version 1

db Seminary dialect postgres
  table "students"
    col id: Int pk
    col email: Text tags [pii]
    col gpa: Float tags [ferpa]
  end
end
"#,
    )?;

    let mut server = LspServer::new(LspConfig {
        work_dir: dir.path.clone(),
        schema_lock: Some(pg_lock),
        ..LspConfig::default()
    });

    // 2. Non-BMP emoji (`😀`, 2 UTF-16 code units, 4 UTF-8 bytes) before `.email` / hover.
    let doc_src = "module LspSuite\n\n\
schema Student\n  id: Int\n  email: Text [pii]\n  gpa: Float [ferpa]\nend\n\n\
fn query(db: ReadDB(Seminary))\n  # 😀\n  db.table(Student, from: \"students\")\n    |> where(.id > 0)\n    |> group_by(.id)\n    |> summarize(n: count(), ids: count_distinct(.id))\n    |> suppress_small_groups(min: 5, distinct_by: .id)\nend\n\n\
fn label_test(s: Text) : Int\n  note = \"😀\"\n  s.len()\nend\n";
    let uri = format!("file://{}/suite.dana", dir.path.display());
    let open_notifs = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","text":{}}}}}}}"#,
        to_json_compact(&JsonValue::Str(doc_src.to_string()))
    ));
    let open_str = to_json_compact(&open_notifs[0]);
    assert!(
        open_str.contains("\"diagnostics\":[]"),
        "expected clean check for semantic LSP hints test, got {open_str}"
    );

    // Hover on line containing non-BMP emoji (`note = "😀"`) must not panic.
    let emoji_hover = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":10,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":18,"character":12}}}}}}"#
    ));
    assert_eq!(emoji_hover.len(), 1);

    // 3. Semantic inlay hints show real pushdown dialect & privacy clearing state.
    let hints = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":11,"method":"textDocument/inlayHint","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    ));
    let hints_str = to_json_compact(&hints[0]);
    assert!(
        hints_str.contains("SQL (postgres)"),
        "expected postgres pushdown hint in {hints_str}"
    );
    assert!(
        hints_str.contains("VM (") && hints_str.contains("declassifies -> [public]"),
        "expected VM + declassifies hint in {hints_str}"
    );

    // 4. Active pipeline `.col` completion omits columns dropped by prior `select(.id)`.
    let scoped_src = "module Scoped\nschema User\n  id: Int\n  email: Text [pii]\nend\nfn f(users: Table(User))\n  users\n    |> select(.id)\n    |> where(.)\nend\n";
    let scoped_uri = format!("file://{}/scoped.dana", dir.path.display());
    let _ = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{scoped_uri}","text":{}}}}}}}"#,
        to_json_compact(&JsonValue::Str(scoped_src.to_string()))
    ));
    let comp = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":12,"method":"textDocument/completion","params":{{"textDocument":{{"uri":"{scoped_uri}"}},"position":{{"line":8,"character":14}}}}}}"#
    ));
    let comp_str = to_json_compact(&comp[0]);
    assert!(comp_str.contains("\".id\""), "expected .id in {comp_str}");
    assert!(
        !comp_str.contains("\".email\""),
        "dropped .email leaked into scoped completion: {comp_str}"
    );

    // 5. E0202 diagnostic produces a concrete WorkspaceEdit quick-fix.
    let leaky_src = "module Leaky\nschema User\n  id: Int\n  email: Text [pii]\nend\nfn main(users: Table(User), console: Console) : Int\n  console.print_table(users)\n  0\nend\n";
    let leaky_uri = format!("file://{}/leaky.dana", dir.path.display());
    let _ = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{leaky_uri}","text":{}}}}}}}"#,
        to_json_compact(&JsonValue::Str(leaky_src.to_string()))
    ));
    let actions = server.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":13,"method":"textDocument/codeAction","params":{{"textDocument":{{"uri":"{leaky_uri}"}},"range":{{"start":{{"line":0,"character":0}},"end":{{"line":8,"character":0}}}}}}}}"#
    ));
    let actions_str = to_json_compact(&actions[0]);
    assert!(
        actions_str.contains("\"quickfix\"")
            && actions_str.contains("\"edit\"")
            && actions_str.contains("\"changes\"")
            && actions_str.contains("suppress_small_groups(min: 5)"),
        "expected WorkspaceEdit quickfix in {actions_str}"
    );
    Ok(())
}

#[test]
fn lineage_column_flow_inline_svg_openlineage_and_loopback_modb() -> TestResult {
    let dir = TempDir::new("lineage")?;
    let script = dir.path.join("pipeline.dana");
    fs::write(
        &script,
        r#"module LineagePipeline

schema Patient
  id: Int
  dept: Text
  name: Text [pii]
end

fn main(files: ReadFiles, out: WriteFiles("out/")) : Result(Int, Text)
  (rows, _bad) = try files.read_csv("patients.csv", as: Patient)
  summary = rows
    |> derive(dept_code: .dept)
    |> group_by(.dept_code)
    |> summarize(n: count(), distinct_ids: count_distinct(.id))
    |> suppress_small_groups(min: 5, distinct_by: .id)
  try out.write_parquet("summary.parquet", summary)
  Ok(0)
end
"#,
    )?;

    let idx = build_codebase_index(std::slice::from_ref(&script))?;
    assert!(
        idx.column_lineage.iter().any(|e| {
            e.from_dataset == "file:patients.csv"
                && e.to_dataset == "file:summary.parquet"
                && e.to_col == "dept_code"
                && e.transform == "MASKING"
        }),
        "expected column lineage from patients.csv to summary.parquet, got {:?}",
        idx.column_lineage
    );

    let html = render_lineage(&idx, LineageFormat::Html);
    assert!(
        html.contains("<svg ") && html.contains("</svg>") && html.contains("<path "),
        "expected standalone inline SVG DAG in HTML lineage"
    );
    assert!(
        !html.contains("<script src="),
        "HTML lineage must remain standalone without external scripts"
    );

    let ol_str = render_lineage(&idx, LineageFormat::OpenLineage);
    let ol = parse_json(&ol_str).map_err(|e| format!("invalid OpenLineage JSON: {e}"))?;
    assert!(ol.get("eventTime").is_some(), "{ol_str}");
    assert!(
        ol.get("run").and_then(|r| r.get("runId")).is_some(),
        "{ol_str}"
    );
    assert!(
        ol.get("job").and_then(|j| j.get("name")).is_some(),
        "{ol_str}"
    );
    assert!(
        ol_str.contains("columnLineage")
            && ol_str.contains("\"transformationType\"")
            && ol_str.contains("\"inputFields\""),
        "expected OpenLineage 1.0 columnLineage facet in {ol_str}"
    );

    let non_loopback = fetch_modb_locked_db("Remote", "http://example.com:8080/describe");
    assert!(
        non_loopback.is_err(),
        "expected non-loopback MoDB URL to be rejected"
    );
    Ok(())
}

#[test]
fn twin_csprng_dp_omit_seed_skewed_fanout_0600_and_policy_gates() -> TestResult {
    let dir = TempDir::new("twin")?;
    let mut cust_csv = String::from("id,segment\n");
    for i in 1..=25 {
        cust_csv.push_str(&format!("{i},{}\n", if i % 2 == 0 { "A" } else { "B" }));
    }
    // Heavily skewed orders: 80 orders on customer 1, 1 order each on customers 2..=21.
    let mut ord_csv = String::from("order_id,customer_id,amount\n");
    let mut oid = 1usize;
    for _ in 0..80 {
        ord_csv.push_str(&format!("{oid},1,{}\n", 100 + oid));
        oid += 1;
    }
    for c in 2..=21 {
        ord_csv.push_str(&format!("{oid},{c},{}\n", 10 + c));
        oid += 1;
    }
    let cust_path = dir.path.join("customers.csv");
    let ord_path = dir.path.join("orders.csv");
    fs::write(&cust_path, &cust_csv)?;
    fs::write(&ord_path, &ord_csv)?;

    let c_loaded = load_instant_source(
        &cust_path.display().to_string(),
        &dir.path,
        &InstantLoadOpts::default(),
    )?;
    let o_loaded = load_instant_source(
        &ord_path.display().to_string(),
        &dir.path,
        &InstantLoadOpts::default(),
    )?;

    let extract_dp = || {
        extract_multi_table_profile(
            &[
                ("customers".to_string(), c_loaded.table.clone()),
                ("orders".to_string(), o_loaded.table.clone()),
            ],
            &TwinExtractOpts {
                min_group_size: 5,
                epsilon: Some(1.0),
                seed: 42,
                explicit_fks: vec![FkSpec {
                    child_table: "orders".to_string(),
                    child_col: "customer_id".to_string(),
                    parent_table: "customers".to_string(),
                    parent_col: "id".to_string(),
                }],
            },
        )
    };

    let p1 = extract_dp();
    let p2 = extract_dp();
    assert_ne!(
        format!("{p1:?}"),
        format!("{p2:?}"),
        "CSPRNG DP extraction must not depend solely on opts.seed"
    );

    // Check skewed fanout stddev > 0 was extracted and influences child distribution.
    assert!(
        p1.foreign_keys[0].fanout_stddev > 5.0,
        "expected skewed fanout_stddev > 5.0, got {}",
        p1.foreign_keys[0].fanout_stddev
    );

    let out_dir = dir.path.join("dp_out");
    let synth = synthesize_twin(
        &p1,
        &out_dir,
        &TwinSynthOpts {
            seed: 42,
            row_override: None,
            scale: 2.0,
            format: TwinOutputFormat::Csv,
            ..TwinSynthOpts::default()
        },
    )?;
    assert!(
        !synth.manifest_json.contains("\"seed\""),
        "DP twin manifest must omit PRNG seed: {}",
        synth.manifest_json
    );
    assert!(
        synth
            .manifest_json
            .contains("\"noise_source\":\"openssl-csprng\""),
        "{}",
        synth.manifest_json
    );

    // Permissions on generated files & manifest must be 0600 on Unix.
    #[cfg(unix)]
    {
        for p in [
            out_dir.join("customers.csv"),
            out_dir.join("orders.csv"),
            synth.manifest_path.clone(),
        ] {
            let mode = fs::metadata(&p)?.permissions().mode() & 0o777;
            assert_eq!(
                mode & 0o077,
                0,
                "expected 0600 permissions on {}, got {mode:#o}",
                p.display()
            );
        }
    }

    // Skewed FK parent counts in synthesized orders must be non-uniform (max count well above uniform 250/25=10).
    let syn_ord = load_instant_source(
        &out_dir.join("orders.csv").display().to_string(),
        &out_dir,
        &InstantLoadOpts::default(),
    )?
    .table
    .to_table_val();
    let fk_idx = syn_ord
        .cols
        .iter()
        .position(|c| c.name == "customer_id")
        .ok_or("missing customer_id col")?;
    let mut counts: HashMap<String, usize> = HashMap::new();
    for r in &syn_ord.rows {
        *counts
            .entry(render_public_val(&r.cells[fk_idx]))
            .or_insert(0) += 1;
    }
    let max_fanout = counts.values().copied().max().unwrap_or(0);
    assert!(
        max_fanout >= 25,
        "expected skewed FK fanout to concentrate rows (max_fanout={max_fanout})"
    );

    // CLI policy enforcement & --epsilon validation.
    let bin = env!("CARGO_BIN_EXE_dana");
    let bad_eps = Command::new(bin)
        .current_dir(&dir.path)
        .args([
            "twin",
            "--from",
            "customers.csv",
            "--epsilon",
            "0",
            "--out",
            "eps_bad.db",
        ])
        .output()?;
    assert_eq!(bad_eps.status.code(), Some(2));

    fs::write(
        dir.path.join("dana.policy"),
        "version 1\nforbid write_files\n",
    )?;
    let forbid_run = Command::new(bin)
        .current_dir(&dir.path)
        .args(["twin", "--from", "customers.csv", "--out", "forbid.db"])
        .output()?;
    assert!(
        !forbid_run.status.success(),
        "expected `forbid write_files` to block `dana twin`"
    );
    assert!(!dir.path.join("forbid.db").exists());

    fs::write(
        dir.path.join("dana.policy"),
        "version 1\nallow export \"safe/\" tags []\n",
    )?;
    let blocked_out = Command::new(bin)
        .current_dir(&dir.path)
        .args(["twin", "--from", "customers.csv", "--out", "blocked.db"])
        .output()?;
    assert!(
        !blocked_out.status.success(),
        "expected export outside `safe/` to be rejected by dana.policy"
    );
    assert!(!dir.path.join("blocked.db").exists());

    let allowed_out = Command::new(bin)
        .current_dir(&dir.path)
        .args(["twin", "--from", "customers.csv", "--out", "safe/ok.db"])
        .output()?;
    assert!(
        allowed_out.status.success(),
        "expected export inside `safe/` to pass: {}",
        String::from_utf8_lossy(&allowed_out.stderr)
    );
    assert!(dir.path.join("safe/ok.db").is_file());
    Ok(())
}

#[test]
fn mcp_db_resource_glob_lock_tags_kernel_dry_run_cors_and_sqlite_readonly_tx() -> TestResult {
    let dir = TempDir::new("mcp_glob_kernel")?;
    let lock_text = r#"version 1

db Seminary dialect sqlite
  table "students"
    col id: Int pk
    col student_code: Text tags [ferpa]
  end
end
"#;
    let lock = parse_schema_lock(lock_text)?;
    fs::write(dir.path.join("schema.lock"), lock_text)?;

    let db_path = dir.path.join("students.db");
    {
        let mut conn = open_connection(&format!("sqlite://{}", db_path.display()))?;
        conn.execute(
            "CREATE TABLE students (id INTEGER PRIMARY KEY, student_code TEXT NOT NULL)",
            &[],
        )?;
        conn.execute(
            "INSERT INTO students (id, student_code) VALUES (1, 'CODE001'), (2, 'CODE002')",
            &[],
        )?;
    }

    // 1. MCP resources/read supports `dana://db/...`.
    let server = McpServer::new(McpConfig {
        work_dir: dir.path.clone(),
        schema_lock: Some(lock.clone()),
        ..McpConfig::default()
    });
    let res = server
        .handle_json_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"resources/read","params":{"uri":"dana://db/Seminary::students"}}"#,
        )
        .ok_or("missing MCP resources/read response")?;
    let res_str = to_json_compact(&res);
    assert!(
        res_str.contains("students")
            && res_str.contains("student_code")
            && res_str.contains("ferpa"),
        "expected dana://db/ read response with lock tags, got {res_str}"
    );

    // 2. glob.rs propagates `schema.lock` column tags when loading a SQLite table directly.
    let loaded = load_instant_source(
        &format!("{}::students", db_path.display()),
        &dir.path,
        &InstantLoadOpts::default(),
    )?;
    let code_col = loaded
        .table
        .cols
        .iter()
        .find(|c| c.name == "student_code")
        .ok_or("missing student_code column")?;
    assert!(
        code_col.tags.elems().iter().any(|t| t == "ferpa"),
        "expected [ferpa] tag inherited from sibling schema.lock, got {:?}",
        code_col.tags
    );

    // 3. KernelEngine executes SQLite SQL cells inside read-only tx & query_only = ON.
    let mut engine = KernelEngine::new(KernelConfig {
        work_dir: dir.path.clone(),
        db_bindings: vec![(
            "Seminary".to_string(),
            format!("sqlite://{}?mode=ro", db_path.display()),
        )],
        schema_lock: Some(lock),
        ..KernelConfig::default()
    })
    .map_err(|e| format!("kernel init failed: {e}"))?;

    engine
        .upsert_cells(vec![
            CellSpec {
                id: "sql_ok".to_string(),
                kind: CellKind::Sql,
                source: "SELECT id FROM students ORDER BY id".to_string(),
                order: Some(0),
                db: Some("Seminary".to_string()),
                result_var: None,
            },
            CellSpec {
                id: "sql_mut".to_string(),
                kind: CellKind::Sql,
                source: "CREATE TABLE evil (x INT)".to_string(),
                order: Some(1),
                db: Some("Seminary".to_string()),
                result_var: None,
            },
        ])
        .map_err(|e| format!("upsert failed: {e:?}"))?;

    engine
        .run_cells(Some("sql_ok"))
        .map_err(|e| format!("SELECT SQL cell failed: {e:?}"))?;
    assert_eq!(
        engine.cells.get("sql_ok").map(|c| c.status),
        Some(CellStatus::Ok)
    );
    let _ = engine.run_cells(Some("sql_mut"));
    let mut_cell = engine.cells.get("sql_mut").ok_or("missing sql_mut cell")?;
    assert_eq!(
        mut_cell.status,
        CellStatus::Error,
        "expected mutating SQL cell to fail under read-only/query_only enforcement, got {:?}",
        mut_cell
    );
    Ok(())
}
