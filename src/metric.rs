#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use crate::attest::{
    AttestationPayload, PARQUET_ATTEST_KEY, SignedReceipt, sign_receipt, unix_timestamp_now,
};
use crate::check::vendor::sha256_hex;
use crate::core::syntax::{LTy, TableTy, Ty};
use crate::ffi::crypto::Ed25519Keypair;
use crate::formats::csv::read_csv_stream_with_schema;
use crate::formats::json::{
    JsonValue, json_value_to_dana, parse_json, push_dana_val_as_json, to_json_compact,
};
use crate::lower::LoweredProgram;
use crate::oracle::value::{TableRow, TableVal, Val};
use crate::runtime::ir::CompiledMetric;
use crate::runtime::{AttestCollector, EvalProgramResult, RunConfig};
use crate::vm::{VmConfig, eval_exec_entry_vm};

pub(crate) fn metric_info(metric: &CompiledMetric) -> JsonValue {
    JsonValue::Object(vec![
        ("name".into(), JsonValue::Str(metric.name.clone())),
        ("module".into(), JsonValue::Str(metric.module.clone())),
        ("doc".into(), JsonValue::Str(metric.doc.clone())),
        (
            "metric_sha256".into(),
            JsonValue::Str(metric.metric_sha256.clone()),
        ),
        (
            "type".into(),
            JsonValue::Str(crate::repl::format_lty_human(&metric.return_ty)),
        ),
        (
            "params".into(),
            JsonValue::Object(
                metric
                    .params
                    .iter()
                    .map(|(name, lty)| {
                        (
                            name.clone(),
                            JsonValue::Str(crate::repl::format_lty_human(lty)),
                        )
                    })
                    .collect(),
            ),
        ),
    ])
}

pub(crate) fn evaluate_metric(
    lowered: &LoweredProgram,
    selector: &str,
    arguments: &[(String, JsonValue)],
    mut config: RunConfig,
    source_sha256: String,
    signer: Option<&Ed25519Keypair>,
) -> Result<(JsonValue, Option<SignedReceipt>), String> {
    let mut candidates = lowered.exec.metrics.iter().filter(|metric| {
        selector == metric.name || selector == format!("{}.{}", metric.module, metric.name)
    });
    let metric = candidates
        .next()
        .ok_or_else(|| format!("unknown metric {selector}"))?;
    if candidates.next().is_some() {
        return Err("metric name is ambiguous; qualify it with the module name".into());
    }
    if let Some(policy) = &lowered.exec.policy {
        if policy.require_attestation && signer.is_none() {
            return Err("dana.policy requires a metric signing key".into());
        }
        if let Some(key) = signer
            && !policy.trusted_pubkeys.is_empty()
        {
            let pk = crate::formats::crypto::to_hex_lower(&key.public_key_bytes());
            if !policy
                .trusted_pubkeys
                .iter()
                .any(|trusted| trusted.eq_ignore_ascii_case(&pk))
            {
                return Err("metric signer is not trusted by dana.policy".into());
            }
        }
    }

    let mut collector = AttestCollector::default();
    let mut prebound = Vec::new();
    for (name, argument) in arguments {
        let (_, expected) = metric
            .params
            .iter()
            .find(|(param, _)| param == name)
            .ok_or_else(|| format!("unknown metric argument {name}"))?;
        if crate::core::check::is_capability_ty(&expected.ty) {
            return Err(format!(
                "metric capability parameter {name} cannot be supplied as data"
            ));
        }
        if prebound.iter().any(|(param, _)| param == name) {
            return Err(format!("duplicate metric argument {name}"));
        }
        collector.has_confidential_inputs |= !expected
            .full_tags(&lowered.exec.datas)
            .remove("untrusted")
            .is_empty();
        let value = bind_argument(
            name,
            expected,
            argument,
            config.work_dir.as_deref(),
            &mut collector,
        )?;
        prebound.push((name.clone(), value));
    }
    for (name, expected) in &metric.params {
        if !crate::core::check::is_capability_ty(&expected.ty)
            && !prebound.iter().any(|(param, _)| param == name)
        {
            return Err(format!("missing metric argument {name}"));
        }
    }
    let collector = Arc::new(Mutex::new(collector));
    config.attest_sink = Some(Arc::clone(&collector));
    let value = match eval_exec_entry_vm(
        &lowered.exec,
        &metric.function,
        &prebound,
        &config,
        &VmConfig::default(),
    ) {
        EvalProgramResult::Ok { val, .. } => val,
        EvalProgramResult::Stopped { bug, .. } => return Err(bug.message),
        EvalProgramResult::Failed { message, .. } => return Err(message),
    };
    let mut encoded = String::new();
    push_dana_val_as_json(&mut encoded, &value);
    let value = parse_json(&encoded).map_err(|err| err.to_string())?;
    let value_text = value.as_str().map_or(encoded.as_str(), |s| s).to_owned();
    let collector = collector
        .lock()
        .map_err(|_| "metric input telemetry is unavailable")?;
    let provenance_complete = !collector.has_untracked_inputs && !collector.has_confidential_inputs;
    let input_rows = provenance_complete.then_some(collector.input_rows);
    let (inputs, suppressed_rows) = if collector.has_confidential_inputs {
        (&[][..], 0)
    } else {
        (collector.inputs.as_slice(), collector.suppressed_rows)
    };
    let receipt = if let Some(signer) = signer {
        let payload = AttestationPayload {
            schema_version: PARQUET_ATTEST_KEY.to_owned(),
            artifact_path: format!("{}.{}", metric.module, metric.name),
            artifact_sha256: sha256_hex(value_text.as_bytes()),
            source_sha256: Some(source_sha256),
            vendor_lock_sha256: None,
            schema_lock_sha256: None,
            policy_sha256: None,
            formal_tier: lowered.formal_tier().to_owned(),
            min_group_size: lowered
                .exec
                .policy
                .as_ref()
                .and_then(|policy| policy.min_group_size.to_usize()),
            suppressed_rows,
            inputs: inputs.to_vec(),
            provenance_complete: Some(provenance_complete),
            created_at_unix: unix_timestamp_now(),
            metric_name: Some(metric.name.clone()),
            metric_sha256: Some(metric.metric_sha256.clone()),
            metric_value: Some(value_text),
            input_rows,
        };
        Some(sign_receipt(payload, signer)?)
    } else {
        None
    };
    let inputs = inputs
        .iter()
        .map(|(path, hash)| {
            JsonValue::Object(vec![
                ("path".to_owned(), JsonValue::Str(path.clone())),
                ("sha256".to_owned(), JsonValue::Str(hash.clone())),
            ])
        })
        .collect();
    let receipt_json = receipt
        .as_ref()
        .map(|receipt| {
            parse_json(&crate::attest::receipt_to_json(receipt)).map_err(|err| err.to_string())
        })
        .transpose()?
        .unwrap_or(JsonValue::Null);
    let response = JsonValue::Object(vec![
        ("metric_name".into(), JsonValue::Str(metric.name.clone())),
        ("value".into(), value),
        (
            "type".into(),
            JsonValue::Str(crate::repl::format_lty_human(&metric.return_ty)),
        ),
        (
            "metric_sha256".into(),
            JsonValue::Str(metric.metric_sha256.clone()),
        ),
        (
            "formal_tier".into(),
            JsonValue::Str(lowered.formal_tier().into()),
        ),
        (
            "input_rows".into(),
            input_rows.map_or(JsonValue::Null, |rows| JsonValue::Number(rows.to_string())),
        ),
        (
            "suppressed_rows".into(),
            JsonValue::Number(suppressed_rows.to_string()),
        ),
        ("inputs".into(), JsonValue::Array(inputs)),
        ("receipt".into(), receipt_json),
    ]);
    Ok((response, receipt))
}

fn bind_argument(
    name: &str,
    expected: &LTy,
    argument: &JsonValue,
    work_dir: Option<&Path>,
    collector: &mut AttestCollector,
) -> Result<Val, String> {
    if let Ty::Table(schema) = &expected.ty {
        let (table, digest) = match argument {
            JsonValue::Array(rows) => {
                let table = bind_inline_table(schema, rows)?;
                (table, sha256_hex(to_json_compact(argument).as_bytes()))
            }
            JsonValue::Str(path) => {
                let path = confined_metric_file(work_dir.unwrap_or_else(|| Path::new(".")), path)?;
                let bytes =
                    fs::read(&path).map_err(|err| format!("cannot read table input: {err}"))?;
                let delimiter = if path.extension().is_some_and(|ext| ext == "tsv") {
                    b'\t'
                } else {
                    b','
                };
                let (table, rejected) =
                    read_csv_stream_with_schema(bytes.as_slice(), schema, delimiter, |_, _| true)?;
                if !rejected.rows.is_empty() {
                    return Err(format!(
                        "table parameter {name} has rows that do not match the declared schema"
                    ));
                }
                (table, sha256_hex(&bytes))
            }
            _ => {
                return Err(format!(
                    "table parameter {name} needs JSON rows or a relative CSV/TSV path"
                ));
            }
        };
        collector.input_rows = collector.input_rows.saturating_add(table.rows.len());
        collector.inputs.push((name.to_owned(), digest));
        return Ok(Val::Table(table));
    }

    let ty = expected
        .ty
        .to_scalar_ty()
        .ok_or_else(|| format!("invalid type for metric argument {name}"))?;
    let val = json_value_to_dana(Some(argument), &ty)
        .map_err(|_| format!("metric argument {name} does not match its declared type"))?;
    collector.inputs.push((
        name.to_owned(),
        sha256_hex(to_json_compact(argument).as_bytes()),
    ));
    Ok(val)
}

fn bind_inline_table(schema: &TableTy, rows: &[JsonValue]) -> Result<TableVal, String> {
    let rows = rows
        .iter()
        .map(|row| {
            let fields = row
                .as_object()
                .ok_or("table input rows must be JSON objects")?;
            if fields
                .iter()
                .any(|(name, _)| schema.find_col(name).is_none())
            {
                return Err("table input has a column outside the metric schema".to_owned());
            }
            let cells = schema
                .cols
                .iter()
                .map(|col| {
                    json_value_to_dana(row.get(&col.name), &col.ty).map_err(|_| {
                        format!(
                            "table input value for .{} does not match its schema",
                            col.name
                        )
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(TableRow {
                cells,
                group_meta: None,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(TableVal {
        cols: schema.cols.clone(),
        rows,
    })
}

pub(crate) fn confined_metric_file(work_dir: &Path, name: &str) -> Result<PathBuf, String> {
    let root = work_dir
        .canonicalize()
        .map_err(|err| format!("cannot open metric workspace: {err}"))?;
    let path = root
        .join(name)
        .canonicalize()
        .map_err(|err| format!("cannot open metric input: {err}"))?;
    if !path.starts_with(&root) {
        return Err("metric input must remain inside the workspace".to_owned());
    }
    Ok(path)
}

pub(crate) fn load_metric_program(
    path: &Path,
    policy: Option<crate::core::syntax::Policy>,
    schema_lock: Option<&crate::db::schema_lock::SchemaLockFile>,
) -> Result<(LoweredProgram, String), String> {
    use crate::base::{SourceMap, render_diagnostic};
    use crate::check::{check_resolved_with_lock, resolve_path};
    use crate::lower::lower_program;

    let mut sources = SourceMap::new();
    let resolved = match resolve_path(path, policy, &mut sources) {
        Ok(program) => program,
        Err(diagnostics) => {
            return Err(diagnostics
                .iter()
                .map(|diagnostic| render_diagnostic(diagnostic, &sources))
                .collect());
        }
    };
    let checked =
        check_resolved_with_lock(&resolved, &sources, schema_lock).map_err(|diagnostics| {
            diagnostics
                .iter()
                .map(|diagnostic| render_diagnostic(diagnostic, &sources))
                .collect::<String>()
        })?;
    let source = sources
        .file(resolved.root().file_id)
        .ok_or("metric source missing")?;
    let fingerprint = sha256_hex(source.source.as_bytes());
    let lowered =
        lower_program(checked).map_err(|diagnostic| render_diagnostic(&diagnostic, &sources))?;
    Ok((lowered, fingerprint))
}
