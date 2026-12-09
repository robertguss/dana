#![forbid(unsafe_code)]

use dana_core::host::lock::SchemaLock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, Environment, Input, Payload, Result as EvalResult, ScalarTy, Value};
use dana_core::oracle::eval;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

static CASE_SEQ: AtomicUsize = AtomicUsize::new(1);

pub fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn std::error::Error>> {
    let seq = CASE_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dana-diff-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(fs::canonicalize(&dir)?)
}

pub fn oracle_stdout_csv(
    dana_src: &str,
    policy_src: &str,
    lock: &SchemaLock,
    inputs: Vec<Input>,
) -> Result<String, Box<dyn std::error::Error>> {
    let policy = parse_policy(policy_src.as_bytes())?;
    let unit = dana_core::frontend::check_source(dana_src.as_bytes(), &policy, Some(lock))
        .map_err(|d| d.render(Some(dana_src)))?;
    let env = Environment {
        inputs,
        permutations: vec![],
        macs: vec![],
    };
    let res = eval(unit.to_request(env, false));
    let EvalResult::Ok(_, intents, _) = res else {
        return Err(format!("oracle failed: {res:?}").into());
    };
    let mut out = String::new();
    for intent in intents {
        let sink = &unit.program.sinks[intent.0];
        out.push_str(&format!("== {} ==\n", sink.name));
        let headers: Vec<&str> = sink.ty.1.fields.iter().map(|f| f.name.as_str()).collect();
        out.push_str(&headers.join(","));
        out.push('\n');
        for row in &intent.1 {
            let mut cells = Vec::with_capacity(row.len());
            for val in row {
                let s = match &val.1 {
                    Payload::None => String::new(),
                    Payload::Int(i) => i.to_string(),
                    Payload::Decimal(d) => dana_exec::formats::format_decimal_canonical(*d),
                    Payload::Float(b) => dana_exec::formats::format_float_canonical(*b),
                    Payload::Bool(b) => b.to_string(),
                    Payload::Text(t) => format_csv_str(t),
                    Payload::Bytes(b) => format_csv_str(&dana_core::ir::hex(b)),
                    Payload::Date(d) => dana_exec::formats::format_date_iso(*d),
                    Payload::Timestamp(t) => dana_exec::formats::format_timestamp_iso(*t),
                    Payload::Duration(d) => dana_exec::formats::format_duration_iso(*d),
                };
                cells.push(s);
            }
            out.push_str(&cells.join(","));
            out.push('\n');
        }
    }
    Ok(out)
}

fn format_csv_str(s: &str) -> String {
    let mut out = String::new();
    dana_exec::formats::csv_write::push_csv_field(&mut out, s, b',', true);
    out
}

pub fn run_live_both_modes(
    dir: &Path,
    name: &str,
    dana_src: &str,
    policy_src: &str,
    lock: SchemaLock,
    db_spec: String,
) -> Result<(String, String), Box<dyn std::error::Error>> {
    let src_path = dir.join(format!("{name}.dana"));
    fs::write(&src_path, dana_src)?;
    let policy = parse_policy(policy_src.as_bytes())?;
    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Store".to_owned(), db_spec);
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(lock),
        root: None,
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
    };
    let vm_out = run_with_config_opts(&cfg, false)?;
    let pushed_out = run_with_config_opts(&cfg, true)?;
    Ok((vm_out, pushed_out))
}

pub type DualModeResult = (Result<String, String>, Result<String, String>);

pub fn run_live_both_modes_err(
    dir: &Path,
    name: &str,
    dana_src: &str,
    policy_src: &str,
    lock: SchemaLock,
    db_spec: String,
) -> Result<DualModeResult, Box<dyn std::error::Error>> {
    let src_path = dir.join(format!("{name}.dana"));
    fs::write(&src_path, dana_src)?;
    let policy = parse_policy(policy_src.as_bytes())?;
    let mut db_bindings = BTreeMap::new();
    db_bindings.insert("Store".to_owned(), db_spec);
    let cfg = RunConfig {
        file: src_path,
        policy,
        lock: Some(lock),
        root: None,
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: dana_exec::formats::parquet::ParquetCompression::Zstd,
    };
    let vm_res = run_with_config_opts(&cfg, false);
    let pushed_res = run_with_config_opts(&cfg, true);
    Ok((vm_res, pushed_res))
}

pub fn val_int(v: i64) -> Value {
    Value(ScalarTy::required(Base::Int), Payload::Int(v))
}

pub fn val_opt_int(v: Option<i64>) -> Value {
    Value(
        ScalarTy::optional(Base::Int),
        v.map_or(Payload::None, Payload::Int),
    )
}

pub fn val_txt(s: &str) -> Value {
    Value(ScalarTy::required(Base::Text), Payload::Text(s.to_owned()))
}

pub fn val_opt_txt(s: Option<&str>) -> Value {
    Value(
        ScalarTy::optional(Base::Text),
        s.map_or(Payload::None, |x| Payload::Text(x.to_owned())),
    )
}

pub fn val_bool(b: bool) -> Value {
    Value(ScalarTy::required(Base::Bool), Payload::Bool(b))
}

pub fn val_dec(c: i128) -> Value {
    Value(ScalarTy::required(Base::Decimal), Payload::Decimal(c))
}

pub fn val_float(f: f64) -> Value {
    Value(
        ScalarTy::required(Base::Float),
        Payload::Float(if f == 0.0 { 0 } else { f.to_bits() }),
    )
}

pub fn val_date(days: i32) -> Value {
    Value(ScalarTy::required(Base::Date), Payload::Date(days))
}

pub fn val_bytes(b: &[u8]) -> Value {
    Value(ScalarTy::required(Base::Bytes), Payload::Bytes(b.to_vec()))
}

pub fn val_ts(us: i64) -> Value {
    Value(ScalarTy::required(Base::Timestamp), Payload::Timestamp(us))
}

pub fn val_dur(us: i64) -> Value {
    Value(ScalarTy::required(Base::Duration), Payload::Duration(us))
}
