#![forbid(unsafe_code)]

use crate::formats::parquet::ParquetCompression;
use crate::plan::analyze_program;
use crate::runtime::fault::record_event;
use crate::runtime::{DurabilityConfig, RunConfig, run_with_config_opts};
use crate::vm::fixtures::{
    FixtureBindings, collect_fixture_outputs, fixture_intent, observation_sink,
};
use crate::vopr::rng::TempSandbox;
use crate::vopr::scenario::{
    DimRow, FactRow, PipelineFamily, RenderedProgram, Scenario, format_cents, render_db_variant,
    render_dims_csv, render_facts_csv, render_file_scenario,
};
use dana_core::frontend::{check_source_with_export, format_source};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{
    Bag, Environment, Input, MacEntry, Payload, Record, Request, Result as IrResult, ScalarTy,
    Value, Wire, sha256::sha256,
};
use dana_core::oracle;
use dana_core::oracle::scalar::SCALE;
use postgres::{Client as PgClient, NoTls};
use rusqlite::Connection;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

pub const VOPR_HMAC_SECRET: &[u8] = b"vopr-deterministic-hmac-key-0123456789abcdef";

pub fn run_diff_scenario(
    sc: &Scenario,
    lean_bin: Option<&Path>,
    pg_uri: Option<&str>,
) -> Result<(), String> {
    let rendered = render_file_scenario(sc);
    let policy = parse_policy(rendered.policy_src.as_bytes())
        .map_err(|e| format!("policy parse error: {e}"))?;
    let lock =
        parse_lock(rendered.lock_src.as_bytes()).map_err(|e| format!("lock parse error: {e}"))?;
    let fmt1 = verify_formatter_idempotent(&rendered.dana_src)?;

    if sc.family == PipelineFamily::RejectionBoundary {
        match check_source_with_export(rendered.dana_src.as_bytes(), &policy, Some(&lock), true) {
            Ok(_) => {
                return Err(format!(
                    "expected rejection for {:?}, but check_source accepted",
                    sc.rejection_kind
                ));
            }
            Err(_) => {
                record_event("vopr_rejection_verified");
                return Ok(());
            }
        }
    }

    let unit = check_source_with_export(rendered.dana_src.as_bytes(), &policy, Some(&lock), true)
        .map_err(|d| {
        format!(
            "check_source failed: {}",
            d.render(Some(&rendered.dana_src))
        )
    })?;
    let unit_fmt = check_source_with_export(fmt1.as_bytes(), &policy, Some(&lock), true)
        .map_err(|d| format!("check_source(formatted) failed: {}", d.render(Some(&fmt1))))?;
    if unit.digest != unit_fmt.digest {
        return Err("formatted program produced different IR digest".into());
    }

    let env = build_fixture_env(&unit.program, sc)?;
    let req = unit.to_request(env, true);
    let oracle_res = oracle::eval(req.clone());
    let oracle_wire = Wire::render(&oracle_res);
    let oracle_ok = matches!(oracle_res, IrResult::Ok(..));

    if let Some(lean) = lean_bin {
        verify_lean_parity(lean, &req, &oracle_wire, sc.seed)?;
        record_event("lean_differential_checked");
    }
    verify_vm_oracle_parity(&req, &oracle_wire)?;

    let Some(file_out) = run_file_runtime_diff(sc, &rendered, &policy, lock, oracle_ok)? else {
        return Ok(());
    };
    if sc.family == PipelineFamily::SetOpsAndDecimal {
        record_event("set_ops_decimal_verified");
    }
    if matches!(
        sc.family,
        PipelineFamily::JoinAggSuppressWindow
            | PipelineFamily::PartitionWindow
            | PipelineFamily::SetOpsAndDecimal
    ) {
        verify_db_parity(sc, &rendered, &policy, &file_out, pg_uri)?;
    }

    Ok(())
}

fn verify_formatter_idempotent(dana_src: &str) -> Result<String, String> {
    let fmt1 = format_source(dana_src.as_bytes())
        .map_err(|d| format!("format_source pass 1 failed: {}", d.message))?;
    let fmt2 = format_source(fmt1.as_bytes())
        .map_err(|d| format!("format_source pass 2 failed: {}", d.message))?;
    if fmt1 != fmt2 {
        return Err(format!(
            "formatter not idempotent:\n--- pass 1 ---\n{fmt1}\n--- pass 2 ---\n{fmt2}"
        ));
    }
    Ok(fmt1)
}

fn verify_vm_oracle_parity(req: &Request, oracle_wire: &str) -> Result<(), String> {
    for batch_size in [1usize, 7usize] {
        let vm_wire = eval_vm_fixture_wire(req, batch_size)?;
        if vm_wire != oracle_wire {
            return Err(format!(
                "Oracle vs VM(batch={batch_size}) mismatch:\n--- oracle ---\n{oracle_wire}\n--- vm ---\n{vm_wire}"
            ));
        }
    }
    record_event("vm_oracle_parity_checked");
    Ok(())
}

fn run_file_runtime_diff(
    sc: &Scenario,
    rendered: &RenderedProgram,
    policy: &dana_core::host::policy::Policy,
    lock: dana_core::host::lock::SchemaLock,
    oracle_ok: bool,
) -> Result<Option<Vec<u8>>, String> {
    let sandbox = TempSandbox::new("diff", sc.seed)?;
    let root = sandbox.mkdir_private("root")?;
    let ledger = sandbox.join("dana.ledger");
    let secret_path = sandbox.write_private_file("hmac.key", VOPR_HMAC_SECRET)?;

    fs::write(root.join("dims.csv"), render_dims_csv(&sc.dims))
        .map_err(|e| format!("write dims.csv failed: {e}"))?;
    fs::write(root.join("facts.csv"), render_facts_csv(&sc.facts))
        .map_err(|e| format!("write facts.csv failed: {e}"))?;

    let dana_path = sandbox.join("job.dana");
    fs::write(&dana_path, &rendered.dana_src).map_err(|e| format!("write job.dana failed: {e}"))?;

    let mut secret_files = BTreeMap::new();
    secret_files.insert("hmac_key".to_owned(), secret_path);

    let file_cfg = RunConfig {
        file: dana_path,
        policy: policy.clone(),
        lock: Some(lock),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files,
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger),
            ..DurabilityConfig::default()
        },
    };
    let file_res = run_with_config_opts(&file_cfg, false);
    if oracle_ok {
        file_res.map_err(|e| format!("file runtime failed when oracle succeeded: {e}"))?;
    } else if file_res.is_ok() {
        return Err("file runtime succeeded when oracle returned error".into());
    } else {
        return Ok(None);
    }

    let file_out = fs::read(root.join("out/report.csv"))
        .map_err(|e| format!("read file report.csv failed: {e}"))?;
    Ok(Some(file_out))
}

fn verify_db_parity(
    sc: &Scenario,
    rendered: &RenderedProgram,
    policy: &dana_core::host::policy::Policy,
    expected_csv: &[u8],
    pg_uri: Option<&str>,
) -> Result<(), String> {
    let sandbox = TempSandbox::new("db", sc.seed)?;
    let db_path = sandbox.join("app.db");
    populate_sqlite(&db_path, &sc.dims, &sc.facts)?;

    let db_dana = render_db_variant(&rendered.dana_src);
    let dana_path = sandbox.join("job_db.dana");
    fs::write(&dana_path, &db_dana).map_err(|e| format!("write job_db.dana failed: {e}"))?;

    let sqlite_lock = parse_lock(rendered.sqlite_lock_src.as_bytes())
        .map_err(|e| format!("sqlite lock parse error: {e}"))?;
    let pg_lock_src =
        rendered
            .sqlite_lock_src
            .replacen("database App sqlite", "database App postgres", 1);
    let pg_lock = parse_lock(pg_lock_src.as_bytes())
        .map_err(|e| format!("postgres lock parse error: {e}"))?;
    let pg_unit = check_source_with_export(db_dana.as_bytes(), policy, Some(&pg_lock), true)
        .map_err(|d| format!("postgres plan check failed: {}", d.render(Some(&db_dana))))?;
    let pg_plan = analyze_program(&pg_unit.program, Some(&pg_lock));
    if !pg_plan.groups.is_empty() {
        record_event("postgres_sql_plan_generated");
    }

    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("App".to_owned(), db_path.display().to_string());
    let sqlite_ctx = DbParityRunCtx {
        sandbox: &sandbox,
        dana_path: &dana_path,
        policy,
        lock: &sqlite_lock,
        db_bindings: &db_bindings,
        expected_csv,
        backend: "sqlite",
    };
    verify_db_backend_runs(&sqlite_ctx, [("sqlite_on", true), ("sqlite_off", false)])?;
    record_event("sqlite_runtime_parity_checked");

    if let Some(uri) = pg_uri {
        populate_postgres(uri, &sc.dims, &sc.facts)?;
        let mut pg_bindings = BTreeMap::new();
        pg_bindings.insert("App".to_owned(), uri.to_owned());
        let pg_ctx = DbParityRunCtx {
            sandbox: &sandbox,
            dana_path: &dana_path,
            policy,
            lock: &pg_lock,
            db_bindings: &pg_bindings,
            expected_csv,
            backend: "postgres",
        };
        verify_db_backend_runs(
            &pg_ctx,
            [("pg_pushdown_on", true), ("pg_pushdown_off", false)],
        )?;
        record_event("postgres_live_pushdown_verified");
    }

    Ok(())
}

struct DbParityRunCtx<'a> {
    sandbox: &'a TempSandbox,
    dana_path: &'a Path,
    policy: &'a dana_core::host::policy::Policy,
    lock: &'a dana_core::host::lock::SchemaLock,
    db_bindings: &'a BTreeMap<String, String>,
    expected_csv: &'a [u8],
    backend: &'a str,
}

fn verify_db_backend_runs(ctx: &DbParityRunCtx<'_>, runs: [(&str, bool); 2]) -> Result<(), String> {
    for (label, pushdown) in runs {
        let root = ctx.sandbox.mkdir_private(label)?;
        let ledger = ctx.sandbox.join(&format!("{label}.ledger"));
        let cfg = RunConfig {
            file: ctx.dana_path.to_path_buf(),
            policy: ctx.policy.clone(),
            lock: Some(ctx.lock.clone()),
            root: Some(root.clone()),
            db_bindings: ctx.db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
            max_memory_bytes: None,
            durability: DurabilityConfig {
                ledger: Some(ledger),
                ..DurabilityConfig::default()
            },
        };
        run_with_config_opts(&cfg, pushdown)
            .map_err(|e| format!("{} runtime ({label}) failed: {e}", ctx.backend))?;
        let got = fs::read(root.join("out/report.csv"))
            .map_err(|e| format!("read {} {label} report.csv failed: {e}", ctx.backend))?;
        if got != ctx.expected_csv {
            return Err(format!(
                "file vs {}({label}) output mismatch:\n--- file ---\n{}\n--- {}({label}) ---\n{}",
                ctx.backend,
                String::from_utf8_lossy(ctx.expected_csv),
                ctx.backend,
                String::from_utf8_lossy(&got)
            ));
        }
    }
    Ok(())
}

pub fn populate_sqlite(db_path: &Path, dims: &[DimRow], facts: &[FactRow]) -> Result<(), String> {
    let conn = Connection::open(db_path).map_err(|e| format!("open sqlite failed: {e}"))?;
    conn.execute_batch(
        "CREATE TABLE dims (dept_id INTEGER PRIMARY KEY NOT NULL, dept TEXT NOT NULL, tier INTEGER NOT NULL);
         CREATE TABLE facts (row_id INTEGER PRIMARY KEY NOT NULL, person_id INTEGER NOT NULL, dept_id INTEGER NOT NULL, amount INTEGER NOT NULL, bonus INTEGER, price TEXT NOT NULL, note TEXT NOT NULL, secret_tok TEXT NOT NULL);",
    )
    .map_err(|e| format!("create sqlite tables failed: {e}"))?;
    for d in dims {
        conn.execute(
            "INSERT INTO dims (dept_id, dept, tier) VALUES (?1, ?2, ?3)",
            rusqlite::params![d.dept_id, d.dept, d.tier],
        )
        .map_err(|e| format!("insert dim failed: {e}"))?;
    }
    for f in facts {
        conn.execute(
            "INSERT INTO facts (row_id, person_id, dept_id, amount, bonus, price, note, secret_tok) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
            rusqlite::params![
                f.row_id,
                f.person_id,
                f.dept_id,
                f.amount,
                f.bonus,
                format_cents(f.price_cents),
                f.note,
                f.secret_tok
            ],
        )
        .map_err(|e| format!("insert fact failed: {e}"))?;
    }
    Ok(())
}

fn populate_postgres(uri: &str, dims: &[DimRow], facts: &[FactRow]) -> Result<(), String> {
    let mut client = PgClient::connect(uri, NoTls)
        .map_err(|e| format!("connect postgres for vopr failed: {e}"))?;
    client
        .batch_execute(
            "DROP TABLE IF EXISTS facts;
             DROP TABLE IF EXISTS dims;
             CREATE TABLE dims (dept_id BIGINT PRIMARY KEY NOT NULL, dept TEXT NOT NULL, tier BIGINT NOT NULL);
             CREATE TABLE facts (row_id BIGINT PRIMARY KEY NOT NULL, person_id BIGINT NOT NULL, dept_id BIGINT NOT NULL, amount BIGINT NOT NULL, bonus BIGINT, price NUMERIC NOT NULL, note TEXT NOT NULL, secret_tok TEXT NOT NULL);",
        )
        .map_err(|e| format!("create postgres tables failed: {e}"))?;
    for d in dims {
        client
            .execute(
                "INSERT INTO dims (dept_id, dept, tier) VALUES ($1, $2, $3)",
                &[&d.dept_id, &d.dept, &d.tier],
            )
            .map_err(|e| format!("insert pg dim failed: {e}"))?;
    }
    for f in facts {
        let price_str = format_cents(f.price_cents);
        client
            .execute(
                "INSERT INTO facts (row_id, person_id, dept_id, amount, bonus, price, note, secret_tok) VALUES ($1, $2, $3, $4, $5, $6::text::numeric, $7, $8)",
                &[
                    &f.row_id,
                    &f.person_id,
                    &f.dept_id,
                    &f.amount,
                    &f.bonus,
                    &price_str,
                    &f.note,
                    &f.secret_tok,
                ],
            )
            .map_err(|e| format!("insert pg fact failed: {e}"))?;
    }
    Ok(())
}

fn verify_lean_parity(
    lean_bin: &Path,
    req: &Request,
    oracle_wire: &str,
    seed: u64,
) -> Result<(), String> {
    let sandbox = TempSandbox::new("lean", seed)?;
    let req_path = sandbox.join("req.sexpr");
    let wire_text = format!("{}\n", Wire::render(req));
    fs::write(&req_path, &wire_text).map_err(|e| format!("write req.sexpr failed: {e}"))?;

    let out = Command::new(lean_bin)
        .arg("eval")
        .arg(&req_path)
        .output()
        .map_err(|e| format!("failed to run lean danacore '{}': {e}", lean_bin.display()))?;
    let lean_stdout = String::from_utf8_lossy(&out.stdout);
    let lean_trimmed = lean_stdout.trim();
    if lean_trimmed != oracle_wire {
        return Err(format!(
            "Rust oracle vs Lean danacore mismatch:\n--- rust ---\n{oracle_wire}\n--- lean ---\n{lean_trimmed}\n--- stderr ---\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn eval_vm_fixture_wire(req: &Request, batch_size: usize) -> Result<String, String> {
    let mut inputs = Vec::with_capacity(req.program.sources.len());
    for (i, (source, Input::RowsInput(index, rows))) in
        req.program.sources.iter().zip(&req.live.inputs).enumerate()
    {
        if i != *index {
            return Err("fixture source index mismatch".into());
        }
        match oracle::admission::admit(source, rows.iter().cloned()) {
            Ok(admitted) => inputs.push(Some(admitted)),
            Err(code) => return Ok(Wire::render(&code)),
        }
    }
    let mut observed = req.program.clone();
    observed
        .sinks
        .extend((0..req.program.plans.len()).map(|step| observation_sink(&req.program, step)));
    let mut outputs = match collect_fixture_outputs(
        &observed,
        &inputs,
        FixtureBindings::Replay(&req.live),
        batch_size,
        false,
    ) {
        Ok(o) => o,
        Err(code) => return Ok(Wire::render(&code)),
    };
    let bags: Vec<Bag> = outputs
        .split_off(req.program.sinks.len())
        .into_iter()
        .enumerate()
        .collect();
    let intents = match req
        .program
        .sinks
        .iter()
        .zip(&outputs)
        .enumerate()
        .map(|(i, (s, rows))| fixture_intent(i, s, rows))
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(it) => it,
        Err(code) => return Ok(Wire::render(&code)),
    };
    let result = IrResult::Ok(bags, intents, vec![true; req.program.tests.len()]);
    Ok(Wire::render(&result))
}

fn build_fixture_env(
    program: &dana_core::ir::Program,
    sc: &Scenario,
) -> Result<Environment, String> {
    let mut inputs = Vec::with_capacity(program.sources.len());
    for (idx, source) in program.sources.iter().enumerate() {
        let fields = &source.ty.1.fields;
        let rows = if source.name == "dims" {
            sc.dims
                .iter()
                .map(|d| {
                    Record::Row(vec![
                        Value(ty_at(fields, 0), Payload::Int(d.dept_id)),
                        Value(ty_at(fields, 1), Payload::Text(d.dept.clone())),
                        Value(ty_at(fields, 2), Payload::Int(d.tier)),
                    ])
                })
                .collect()
        } else {
            sc.facts
                .iter()
                .map(|f| {
                    let bonus_payload = f.bonus.map_or(Payload::None, Payload::Int);
                    let price_scaled = i128::from(f.price_cents) * (SCALE / 100);
                    Record::Row(vec![
                        Value(ty_at(fields, 0), Payload::Int(f.row_id)),
                        Value(ty_at(fields, 1), Payload::Int(f.person_id)),
                        Value(ty_at(fields, 2), Payload::Int(f.dept_id)),
                        Value(ty_at(fields, 3), Payload::Int(f.amount)),
                        Value(ty_at(fields, 4), bonus_payload),
                        Value(ty_at(fields, 5), Payload::Decimal(price_scaled)),
                        Value(ty_at(fields, 6), Payload::Text(f.note.clone())),
                        Value(ty_at(fields, 7), Payload::Text(f.secret_tok.clone())),
                    ])
                })
                .collect()
        };
        inputs.push(Input::RowsInput(idx, rows));
    }
    let mut macs: Vec<MacEntry> = Vec::new();
    if sc.family == PipelineFamily::RegulatedQuarantine {
        let mut seen = std::collections::BTreeSet::new();
        for f in &sc.facts {
            if seen.insert(f.person_id) {
                let val = Value(
                    ScalarTy::required(dana_core::ir::Base::Int),
                    Payload::Int(f.person_id),
                );
                let digest = sha256(format!("vopr:{}:{}", f.person_id, sc.seed).as_bytes());
                macs.push(MacEntry(
                    "hmac_key".to_owned(),
                    1usize,
                    "person_id".to_owned(),
                    val,
                    digest,
                ));
            }
        }
    }
    Ok(Environment {
        inputs,
        permutations: Vec::new(),
        macs,
    })
}

fn ty_at(fields: &[dana_core::ir::Field], i: usize) -> ScalarTy {
    fields
        .get(i)
        .map_or_else(|| ScalarTy::required(dana_core::ir::Base::Int), |f| f.ty)
}
