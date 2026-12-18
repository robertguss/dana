#![forbid(unsafe_code)]

#[path = "common/temp.rs"]
mod temp;

use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, Payload, ScalarTy, Trust, Value};
use dana_core::oracle;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::time::Instant;
use temp::TempDir;

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn phase3b_casts_pattern_nullable_join_and_group_upsert_e2e() -> TestResult {
    let dir = TempDir::new("phase3b-e2e")?;
    let db_path = dir.join("app.sqlite");
    let conn =
        SqliteConn::open_nofollow(&db_path.to_string_lossy(), SqliteOpenMode::ReadWriteCreate)?;
    conn.execute_batch(
        "\
CREATE TABLE people (
    person_id INTEGER PRIMARY KEY NOT NULL,
    code TEXT NOT NULL,
    score REAL NOT NULL,
    amount TEXT NOT NULL
);
CREATE TABLE scores (
    person_id INTEGER,
    pts INTEGER NOT NULL
);
CREATE TABLE summary (
    person_id INTEGER PRIMARY KEY NOT NULL,
    total INTEGER NOT NULL,
    ratio_int INTEGER NOT NULL,
    amount_int INTEGER NOT NULL,
    amount_flt REAL NOT NULL
);
INSERT INTO people VALUES (1, 'AB-1234', 9.75, '12.50'), (2, 'CD-5678', -3.9, '-4.25');
INSERT INTO scores VALUES (1, 10), (1, 15), (NULL, 999);
",
    )?;
    drop(conn);

    let policy = parse_policy(
        b"\
allow read db App \"people\" []
allow read db App \"scores\" []
allow write db App \"summary\" []
",
    )?;
    let lock = parse_lock(
        br#"database App sqlite
table "people" {
  row []
  order []
  person_id: bigint [person_id]
  code: text []
  score: double []
  amount: numeric []
  key(.person_id)
}
table "scores" {
  row []
  order []
  person_id: bigint ? []
  pts: bigint []
}
table "summary" {
  row []
  order []
  person_id: bigint []
  total: bigint []
  ratio_int: bigint [non_additive]
  amount_int: bigint [non_additive]
  amount_flt: double [non_additive]
  key(.person_id)
}
"#,
    )?;
    let job = dir.join("pipeline.dana");
    fs::write(
        &job,
        r#"schema Person {
  person_id: Int
  code: Text
  score: Float
  amount: Decimal
  key(.person_id)
}
schema Score {
  person_id: Int?
  pts: Int
}
source people = db(App, "people") as Person
source scores = db(App, "scores") as Score
pipeline pre = people
  |> derive(
    code: validate_pattern(.code, "^[A-Z]{2}-[0-9]{4}$"),
    ratio_int: to_int(.score),
    amount_int: to_int(.amount),
    amount_flt: to_float(.amount)
  )
  |> join_many(scores, on: .person_id)
  |> group_by(.person_id)
  |> summarize(
    total: sum(.pts),
    ratio_int: max(.ratio_int),
    amount_int: max(.amount_int),
    amount_flt: max(.amount_flt)
  )
  |> derive(
    ratio_int: .ratio_int ?? 0,
    amount_int: .amount_int ?? 0,
    amount_flt: .amount_flt ?? to_float(0)
  )
  |> select(.person_id, .total, .ratio_int, .amount_int, .amount_flt)
sink out = db_upsert(App, "summary", key: .person_id, allows: []) from pre
sink show = stdout from pre
"#,
    )?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let pushed = run_with_config_opts(&cfg, true)?;
    let vm_out = run_with_config_opts(&cfg, false)?;
    assert_eq!(pushed, vm_out);

    let conn = SqliteConn::open_nofollow(&db_path.to_string_lossy(), SqliteOpenMode::ReadOnly)?;
    let mut stmt = conn.prepare(
        "SELECT person_id, total, ratio_int, amount_int, amount_flt FROM summary ORDER BY person_id",
    )?;
    let mut rows_iter = stmt.query();
    let mut rows = Vec::new();
    while let Some(row) = rows_iter.next_row()? {
        rows.push((
            row.column_int64(0),
            row.column_int64(1),
            row.column_int64(2),
            row.column_int64(3),
            row.column_double(4),
        ));
    }
    assert_eq!(rows, vec![(1, 25, 9, 12, 12.5)]);
    Ok(())
}

#[test]
fn phase3b_validate_pattern_rejects_nullable_trust_discharge_and_linear_redos() -> TestResult {
    let dir = TempDir::new("phase3b-redos")?;
    let policy = parse_policy(
        b"\
allow read file \"in.csv\" []
allow write file \"out.parquet\" []
",
    )?;
    let lock = parse_lock(
        br#"file "in.csv" {
  row []
  order []
  id: bigint []
  code: text ? []
  req: text []
}
"#,
    )?;
    let nullable_program = r#"schema Row {
  id: Int
  code: Text?
  req: Text
}
source src = file("in.csv") as Row
pipeline cleaned = src.ok |> derive(code: validate_pattern(.code, "[a-z]+"))
sink out = file("out.parquet", allows: []) from cleaned
"#;
    let compiled = check_bundle(
        &SourceBundle::unnamed(nullable_program.as_bytes().to_vec()),
        &BTreeMap::new(),
        &policy,
        Some(&lock),
    )
    .map_err(|e| format!("{e:?}"))?;
    let derive_plan = compiled
        .program
        .plans
        .iter()
        .find(|p| matches!(p.1, dana_core::ir::Op::Derive(..)))
        .ok_or("derive plan")?;
    let code_field = derive_plan
        .0
        .fields
        .iter()
        .find(|f| f.name == "code")
        .ok_or("code field")?;
    assert_eq!(
        code_field.label.trust,
        Trust::Untrusted,
        "nullable Text? must not discharge untrusted taint"
    );

    let redos_program = r#"schema Row {
  id: Int
  code: Text?
  req: Text
}
source src = file("in.csv") as Row
pipeline cleaned = src.ok |> derive(req: validate_pattern(.req, "(a+)+b"))
sink out = file("out.parquet", allows: []) from cleaned
"#;
    let compiled_redos = check_bundle(
        &SourceBundle::unnamed(redos_program.as_bytes().to_vec()),
        &BTreeMap::new(),
        &policy,
        Some(&lock),
    )
    .map_err(|e| format!("{e:?}"))?;
    let long_input = "a".repeat(5_000);
    let env = dana_core::ir::Environment {
        inputs: vec![dana_core::ir::Input::RowsInput(
            0,
            vec![dana_core::ir::Record::Row(vec![
                Value(ScalarTy::required(Base::Int), Payload::Int(1)),
                Value(ScalarTy::optional(Base::Text), Payload::None),
                Value(
                    ScalarTy::required(Base::Text),
                    Payload::Text(long_input.clone()),
                ),
            ])],
        )],
        permutations: vec![],
        macs: vec![],
    };
    let req = dana_core::ir::Request {
        program: compiled_redos.program.clone(),
        context: compiled_redos.context.clone(),
        live: env,
        tests: vec![],
    };
    let start = Instant::now();
    let oracle_res = oracle::eval(req);
    let elapsed_oracle = start.elapsed();
    assert!(matches!(
        oracle_res,
        dana_core::ir::Result::Error(dana_core::ir::Code::Validation, _)
    ));
    assert!(
        elapsed_oracle.as_millis() < 200,
        "Oracle ReDoS pattern must run in linear time, took {elapsed_oracle:?}"
    );

    fs::write(
        dir.join("in.csv"),
        format!("id,code,req\n1,,{long_input}\n"),
    )?;
    let job = dir.join("redos.dana");
    fs::write(&job, redos_program)?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
        max_memory_bytes: None,
        durability: Default::default(),
    };
    let start_vm = Instant::now();
    let vm_err = match run_with_config_opts(&cfg, false) {
        Ok(_) => return Err("ReDoS input must fail validation".into()),
        Err(e) => e,
    };
    let elapsed_vm = start_vm.elapsed();
    assert!(
        vm_err.to_string().contains("validation"),
        "expected validation error, got {vm_err}"
    );
    assert!(
        elapsed_vm.as_millis() < 200,
        "VM ReDoS pattern must run in linear time, took {elapsed_vm:?}"
    );
    Ok(())
}

#[test]
fn phase3b_fanned_out_non_key_column_still_rejected_on_db_upsert() -> TestResult {
    let policy = parse_policy(
        b"\
allow read db App \"people\" []
allow read db App \"scores\" []
allow write db App \"bad_out\" []
",
    )?;
    let lock = parse_lock(
        br#"database App sqlite
table "bad_out" {
  row []
  order []
  person_id: bigint []
  wage: bigint []
  total: bigint []
  key(.person_id)
}
table "people" {
  row []
  order []
  person_id: bigint []
  wage: bigint []
  key(.person_id)
}
table "scores" {
  row []
  order []
  person_id: bigint []
  pts: bigint []
}
"#,
    )?;
    let program = r#"schema Person {
  person_id: Int
  wage: Int
  key(.person_id)
}
schema Score {
  person_id: Int
  pts: Int
}
source people = db(App, "people") as Person
source scores = db(App, "scores") as Score
pipeline bad = people
  |> join_many(scores, on: .person_id)
  |> group_by(.person_id, .wage)
  |> summarize(total: sum(.pts))
sink out = db_upsert(App, "bad_out", key: .person_id, allows: []) from bad
"#;
    let err = match check_bundle(
        &SourceBundle::unnamed(program.as_bytes().to_vec()),
        &BTreeMap::new(),
        &policy,
        Some(&lock),
    ) {
        Ok(_) => {
            return Err(
                "non-key fanned-out column wage must still be rejected on db_upsert".into(),
            );
        }
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    assert!(
        msg.contains("fanned") || msg.contains("wage") || msg.contains("key"),
        "unexpected error: {msg}"
    );
    Ok(())
}
