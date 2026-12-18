#![forbid(unsafe_code)]

use crate::pilots_wts::helpers::{TempDir, assert_mode, set_dir_0700};
use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust, Value};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::writer::ParquetWriter;
use dana_exec::runtime::explain::explain_source;
use dana_exec::runtime::{RunConfig, run_with_config};
use dana_exec::vm::batch::ColumnBatch;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::BufWriter;

fn write_sample_parquet(path: &std::path::Path) -> Result<(), String> {
    let fields = vec![
        Field {
            name: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
        Field {
            name: "secret_num".into(),
            ty: ScalarTy {
                base: Base::Int,
                nullable: true,
            },
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
        Field {
            name: "amount".into(),
            ty: ScalarTy {
                base: Base::Decimal,
                nullable: false,
            },
            label: Label {
                tags: vec![],
                trust: Trust::Trusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
        Field {
            name: "note".into(),
            ty: ScalarTy {
                base: Base::Text,
                nullable: false,
            },
            label: Label {
                tags: vec![],
                trust: Trust::Untrusted,
            },
            grain: ColGrain {
                risk: Risk::Current,
                origins: vec![],
            },
            generation: Gen::Raw,
        },
    ];
    let rows = vec![
        vec![
            Value(ScalarTy::required(Base::Int), Payload::Int(10)),
            Value(ScalarTy::optional(Base::Int), Payload::Int(777)),
            Value(
                ScalarTy::required(Base::Decimal),
                Payload::Decimal(12_500_000_000_000_000_000),
            ),
            Value(
                ScalarTy::required(Base::Text),
                Payload::Text("=HYPERLINK(\"http://evil\")".into()),
            ),
        ],
        vec![
            Value(ScalarTy::required(Base::Int), Payload::Int(20)),
            Value(ScalarTy::optional(Base::Int), Payload::None),
            Value(
                ScalarTy::required(Base::Decimal),
                Payload::Decimal(25_000_000_000_000_000_000),
            ),
            Value(
                ScalarTy::required(Base::Text),
                Payload::Text("safe-note".into()),
            ),
        ],
    ];
    let batches = ColumnBatch::from_rows(&fields, &rows, 16);
    let f = File::create(path).map_err(|e| e.to_string())?;
    let mut pw = ParquetWriter::new(BufWriter::new(f), fields, ParquetCompression::Zstd)
        .map_err(|e| e.to_string())?;
    for b in &batches {
        pw.write_batch(b).map_err(|e| e.to_string())?;
    }
    pw.finish().map_err(|e| e.to_string())?;
    Ok(())
}

fn extract_plan_digest_from_err(rendered: &str) -> Result<String, String> {
    let marker = "current plan digest ";
    let idx = rendered
        .find(marker)
        .ok_or_else(|| format!("missing digest marker in diagnostic: {rendered}"))?;
    let hex_slice = &rendered[idx + marker.len()..];
    let digest: String = hex_slice
        .chars()
        .take_while(|c| c.is_ascii_hexdigit())
        .collect();
    if digest.len() != 64 {
        return Err(format!("expected 64-hex digest, got '{digest}'"));
    }
    Ok(digest)
}

#[test]
fn live_vm_redact_non_text_nullable_declassify_and_parquet_derive_overwrite() -> Result<(), String>
{
    let dir = TempDir::new("vm-live-regressions")?;
    let ws = dir.path().join("ws");
    let root = dir.path().join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    set_dir_0700(&root)?;

    write_sample_parquet(&root.join("input.parquet"))?;

    let lock_txt = r#"
file "input.parquet" {
  row [pii]
  order [pii]
  id: bigint [pii]
  secret_num: bigint? [pii]
  amount: numeric [financial]
  note: text [ferpa, untrusted]
}
"#;
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;

    let redact_declassify_src = r#"
schema Record {
  id: Int [pii]
  secret_num: Int? [pii]
  amount: Decimal [financial]
  note: Text [ferpa, untrusted]
}
source raw = file("input.parquet") as Record

pipeline redacted_p = raw.ok |> redact(.id, .secret_num, .amount)
pipeline declassified_p = raw.ok |> declassify(.amount, reason: "board_audit") |> select(.amount)

sink s_redacted = file("out/redacted.csv", private: true, sanitize_formulas: true, allows: [pii, ferpa, financial]) from redacted_p
sink s_declass = file("out/declassified.csv", private: true, allows: [pii, ferpa, financial]) from declassified_p
"#;
    let base_policy_txt = "\
allow read file \"input.parquet\" [pii, ferpa, financial]\n\
allow write file \"out/redacted.csv\" [pii, ferpa, financial]\n\
allow export file \"out/redacted.csv\" [pii, ferpa, financial]\n\
allow write file \"out/declassified.csv\" [pii, ferpa, financial]\n\
allow export file \"out/declassified.csv\" [pii, ferpa, financial]\n";
    let base_policy = parse_policy(base_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let pre_err = check_source(redact_declassify_src.as_bytes(), &base_policy, Some(&lock))
        .err()
        .ok_or_else(|| "declassify without allow release must fail".to_owned())?
        .render(Some(redact_declassify_src));
    let digest = extract_plan_digest_from_err(&pre_err)?;
    let full_policy_txt = format!(
        "{base_policy_txt}allow release \"{digest}\" sink s_declass plan 2 \"board_audit\" [financial]\n"
    );
    let full_policy = parse_policy(full_policy_txt.as_bytes()).map_err(|e| e.to_string())?;

    let rd_path = ws.join("redact_declass.dana");
    fs::write(&rd_path, redact_declassify_src).map_err(|e| e.to_string())?;
    let ledger_dir = dir.path().join("vm_live_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let ledger_path = ledger_dir.join("dana.ledger");
    let cfg_rd = RunConfig {
        file: rd_path,
        policy: full_policy,
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: dana_exec::runtime::DurabilityConfig {
            ledger: Some(ledger_path.clone()),
            ..Default::default()
        },
    };
    let out_rd = run_with_config(&cfg_rd)?;
    assert_eq!(out_rd, "ok\n");
    assert_mode(&root.join("out"), 0o700)?;
    assert_mode(&root.join("out/redacted.csv"), 0o600)?;
    assert_mode(&root.join("out/declassified.csv"), 0o600)?;

    let redacted_csv =
        fs::read_to_string(root.join("out/redacted.csv")).map_err(|e| e.to_string())?;
    let redacted_lines: Vec<&str> = redacted_csv.lines().collect();
    assert_eq!(
        redacted_lines,
        vec![
            "id,secret_num,amount,note",
            "[REDACTED],[REDACTED],[REDACTED],\"'=HYPERLINK(\"\"http://evil\"\")\"",
            "[REDACTED],[REDACTED],[REDACTED],\"'safe-note\"",
        ]
    );
    assert!(!redacted_csv.contains("777"));

    let declass_csv =
        fs::read_to_string(root.join("out/declassified.csv")).map_err(|e| e.to_string())?;
    assert_eq!(declass_csv, "amount\n12.5\n25.0\n");

    let overwrite_src = r#"
schema Record {
  id: Int [pii]
  secret_num: Int? [pii]
  amount: Decimal [financial]
  note: Text [ferpa, untrusted]
}
source raw = file("input.parquet") as Record

pipeline overwritten_p = raw.ok |> derive(secret_num: .id + 100)

sink s_overwritten = file("out/overwritten.csv", private: true, sanitize_formulas: true, allows: [pii, ferpa, financial]) from overwritten_p
"#;
    let ow_policy_txt = "\
allow read file \"input.parquet\" [pii, ferpa, financial]\n\
allow write file \"out/overwritten.csv\" [pii, ferpa, financial]\n\
allow export file \"out/overwritten.csv\" [pii, ferpa, financial]\n";
    let ow_policy = parse_policy(ow_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let ow_path = ws.join("overwrite.dana");
    fs::write(&ow_path, overwrite_src).map_err(|e| e.to_string())?;
    let cfg_ow = RunConfig {
        file: ow_path,
        policy: ow_policy,
        lock: Some(lock.clone()),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: dana_exec::runtime::DurabilityConfig {
            ledger: Some(ledger_path.clone()),
            ..Default::default()
        },
    };
    let out_ow = run_with_config(&cfg_ow)?;
    assert_eq!(out_ow, "ok\n");
    let ow_csv = fs::read_to_string(root.join("out/overwritten.csv")).map_err(|e| e.to_string())?;
    let ow_lines: Vec<&str> = ow_csv.lines().collect();
    assert_eq!(
        ow_lines,
        vec![
            "id,secret_num,amount,note",
            "10,110,12.5,\"'=HYPERLINK(\"\"http://evil\"\")\"",
            "20,120,25.0,\"'safe-note\"",
        ]
    );

    let overwrite_sorted_src = r#"
schema Record {
  id: Int [pii]
  secret_num: Int? [pii]
  amount: Decimal [financial]
  note: Text [ferpa, untrusted]
}
source raw = file("input.parquet") as Record

pipeline overwritten_sorted = raw.ok
  |> derive(secret_num: .id + 100)
  |> sort(desc(.id))

sink s_overwritten_sorted = file("out/overwritten_sorted.csv", private: true, sanitize_formulas: true, allows: [pii, ferpa, financial]) from overwritten_sorted
"#;
    let ows_policy_txt = "\
allow read file \"input.parquet\" [pii, ferpa, financial]\n\
allow write file \"out/overwritten_sorted.csv\" [pii, ferpa, financial]\n\
allow export file \"out/overwritten_sorted.csv\" [pii, ferpa, financial]\n";
    let ows_policy = parse_policy(ows_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let ows_path = ws.join("overwrite_sorted.dana");
    fs::write(&ows_path, overwrite_sorted_src).map_err(|e| e.to_string())?;
    let cfg_ows = RunConfig {
        file: ows_path,
        policy: ows_policy,
        lock: Some(lock),
        root: Some(root.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: dana_exec::runtime::DurabilityConfig {
            ledger: Some(ledger_path),
            ..Default::default()
        },
    };
    let out_ows = run_with_config(&cfg_ows)?;
    assert_eq!(out_ows, "ok\n");
    let ows_csv =
        fs::read_to_string(root.join("out/overwritten_sorted.csv")).map_err(|e| e.to_string())?;
    let ows_lines: Vec<&str> = ows_csv.lines().collect();
    assert_eq!(
        ows_lines,
        vec![
            "id,secret_num,amount,note",
            "20,120,25.0,\"'safe-note\"",
            "10,110,12.5,\"'=HYPERLINK(\"\"http://evil\"\")\"",
        ]
    );

    Ok(())
}

#[test]
fn live_run_withholds_error_and_requires_export_gate_on_release_with_empty_outcome()
-> Result<(), String> {
    let dir = TempDir::new("release-empty-outcome")?;
    let ws = dir.path().join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;

    let dana_src = r#"
schema Item {
  id: Int [pii]
  label_name: Text
  key(.id)
}
source items = db(Local, "items") as Item
pipeline clean = items |> declassify(.id, reason: "audit")
sink out = stdout from clean
"#;
    let lock_txt = r#"
database Local sqlite
table "items" {
  row []
  order []
  id: integer [pii]
  label_name: text [trusted]
  key(.id)
}
"#;
    let base_policy_txt = "allow read db Local \"items\" [pii]\n";
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let base_policy = parse_policy(base_policy_txt.as_bytes()).map_err(|e| e.to_string())?;
    let pre_err = check_source(dana_src.as_bytes(), &base_policy, Some(&lock))
        .err()
        .ok_or_else(|| "declassify without allow release must fail".to_owned())?
        .render(Some(dana_src));
    let digest = extract_plan_digest_from_err(&pre_err)?;
    let full_policy_txt =
        format!("{base_policy_txt}allow release \"{digest}\" sink out plan 1 \"audit\" [pii]\n");
    let full_policy = parse_policy(full_policy_txt.as_bytes()).map_err(|e| e.to_string())?;

    let explained = explain_source(dana_src.as_bytes(), &full_policy, Some(&lock))?;
    assert!(explained.contains("(protected)"));
    assert!(explained.contains("export_gate=required"));

    let dana_path = ws.join("empty_outcome_release.dana");
    fs::write(&dana_path, dana_src).map_err(|e| e.to_string())?;
    let missing_db = dir.path().join("does_not_exist.sqlite");
    let mut db_bindings = BTreeMap::new();
    db_bindings.insert(
        "Local".to_owned(),
        missing_db.to_string_lossy().into_owned(),
    );

    let cfg_no_export = RunConfig {
        file: dana_path,
        policy: full_policy,
        lock: Some(lock),
        root: None,
        db_bindings,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let denied = run_with_config(&cfg_no_export)
        .err()
        .ok_or_else(|| "release job without --allow-export must be denied".to_owned())?;
    assert!(denied.contains("export denied"));
    assert!(!denied.contains("does_not_exist.sqlite"));

    let ledger_dir = dir.path().join("empty_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let mut cfg_export = cfg_no_export;
    cfg_export.allow_export = true;
    cfg_export.durability.ledger = Some(ledger_dir.join("dana.ledger"));
    let err = run_with_config(&cfg_export)
        .err()
        .ok_or_else(|| "missing sqlite db must fail".to_owned())?;
    assert!(
        err.starts_with("execution failed [stage=preflight]:"),
        "expected structured operator preflight error, got: {err}"
    );
    assert!(err.contains("SQLite"), "{err}");

    Ok(())
}
