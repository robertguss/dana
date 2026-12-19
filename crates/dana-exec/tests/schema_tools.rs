#![forbid(unsafe_code)]

mod common;
#[path = "schema_tools/explain_constants.rs"]
mod explain_constants;
#[path = "schema_tools/file_sync.rs"]
mod file_sync;
#[path = "schema_tools/sync_regressions.rs"]
mod sync_regressions;
#[path = "common/temp.rs"]
pub(crate) mod temp;

use common::EphemeralPostgres;
use dana_core::frontend::check_source;
use dana_core::host::lock::{ColLock, EntryLock, NativeType, parse_lock};
use dana_core::host::lock_fmt::{format_lock, merge_entry_preserving_floors};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, Trust, hex};
use dana_exec::db::parse_postgres_uri;
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::runtime::explain::explain_source;
use dana_exec::runtime::infer_schema::{InferSchemaConfig, InferTarget, run_infer_schema};
use dana_exec::runtime::schema_sync::{
    SchemaSyncConfig, parse_schema_sync_args, run_schema_sync, run_schema_sync_with_notices,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use temp::TempDir;

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn lock_fmt_merge_is_strictly_monotonic_across_trust_tags_and_type_changes()
-> Result<(), Box<dyn std::error::Error>> {
    let existing = EntryLock {
        row: vec!["pii".to_owned()],
        row_trust: Trust::Untrusted,
        order: vec!["ferpa".to_owned()],
        order_trust: Trust::Untrusted,
        columns: vec![
            ColLock {
                name: "explicit_untrusted".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: false,
                tags: vec!["pii".to_owned()],
                trust_override: Some(Trust::Untrusted),
                person_id: false,
                non_additive: true,
            },
            ColLock {
                name: "implicit_untrusted_retyped".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "trusted_retyped_to_text".to_owned(),
                native_type: NativeType::Bigint,
                base: Base::Int,
                nullable: false,
                tags: vec![],
                trust_override: Some(Trust::Trusted),
                person_id: true,
                non_additive: false,
            },
            ColLock {
                name: "trusted_same_base".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: true,
                tags: vec![],
                trust_override: Some(Trust::Trusted),
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "person_becomes_nullable".to_owned(),
                native_type: NativeType::Bigint,
                base: Base::Int,
                nullable: false,
                tags: vec!["pii".to_owned()],
                trust_override: None,
                person_id: true,
                non_additive: false,
            },
        ],
        keys: vec![vec!["person_becomes_nullable".to_owned()]],
    };

    let proposed = EntryLock {
        row: vec!["financial".to_owned()],
        row_trust: Trust::Trusted,
        order: vec![],
        order_trust: Trust::Trusted,
        columns: vec![
            ColLock {
                name: "explicit_untrusted".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: false,
                tags: vec!["financial".to_owned()],
                trust_override: Some(Trust::Trusted),
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "implicit_untrusted_retyped".to_owned(),
                native_type: NativeType::Bigint,
                base: Base::Int,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "trusted_retyped_to_text".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: false,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "trusted_same_base".to_owned(),
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
            ColLock {
                name: "person_becomes_nullable".to_owned(),
                native_type: NativeType::Bigint,
                base: Base::Int,
                nullable: true,
                tags: vec![],
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
        ],
        keys: vec![vec!["person_becomes_nullable".to_owned()]],
    };

    let merged = merge_entry_preserving_floors(Some(&existing), proposed);
    assert_eq!(merged.row, vec!["financial", "pii"]);
    assert_eq!(merged.row_trust, Trust::Untrusted);
    assert_eq!(merged.order, vec!["ferpa"]);
    assert_eq!(merged.order_trust, Trust::Untrusted);
    assert!(merged.keys.is_empty());

    let c1 = merged.col("explicit_untrusted").ok_or("missing c1")?;
    assert_eq!(c1.effective_trust(), Trust::Untrusted);
    assert_eq!(c1.trust_override, Some(Trust::Untrusted));
    assert!(c1.non_additive);
    assert_eq!(c1.tags, vec!["financial", "pii"]);

    let c2 = merged
        .col("implicit_untrusted_retyped")
        .ok_or("missing c2")?;
    assert_eq!(c2.effective_trust(), Trust::Untrusted);
    assert_eq!(c2.trust_override, Some(Trust::Untrusted));

    let c3 = merged.col("trusted_retyped_to_text").ok_or("missing c3")?;
    assert_eq!(c3.effective_trust(), Trust::Untrusted);
    assert!(c3.person_id);

    let c4 = merged.col("trusted_same_base").ok_or("missing c4")?;
    assert_eq!(c4.effective_trust(), Trust::Trusted);

    let c5 = merged.col("person_becomes_nullable").ok_or("missing c5")?;
    assert!(!c5.person_id);
    assert_eq!(c5.tags, vec!["pii"]);
    Ok(())
}

#[test]
fn schema_sync_sqlite_preserves_floors_enforces_dana_policy_and_redacts_secrets()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = TempDir::new("tools-sq")?;

    let sq_path = dir.join("sync.sqlite");
    let sq = SqliteConn::open_nofollow(
        sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    sq.execute_batch(
        "CREATE TABLE accounts (\
            acct_id BIGINT PRIMARY KEY NOT NULL,\
            email TEXT NOT NULL,\
            balance TEXT NOT NULL,\
            active BOOLEAN NOT NULL,\
            note TEXT\
        );\
        CREATE UNIQUE INDEX idx_email ON accounts (email);\
        CREATE TABLE secret_hr (id INTEGER PRIMARY KEY NOT NULL, salary NUMERIC NOT NULL);",
    )?;

    let existing_lock_txt = r#"database Local sqlite
table "accounts" {
  row [financial, pii]
  order [pii]
  acct_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  balance: numeric [financial]
  active: boolean []
  note: text? [trusted]
  key(.acct_id)
}

file "expenses.csv" {
  row []
  order []
  Category: text [trusted]
  Amount: numeric []
}
"#;
    let lock_file = dir.join("schema.lock");
    fs::write(&lock_file, existing_lock_txt)?;

    let pol_file = dir.join("sync.policy");
    fs::write(
        &pol_file,
        "allow read db Local \"accounts\" [financial, pii]\n",
    )?;

    let out = Command::new(dana_bin())
        .env("DANA_POLICY", &pol_file)
        .args([
            "schema-sync",
            "--db",
            &format!("Local={}", sq_path.display()),
            "--lock",
            lock_file.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(
        out.status.success(),
        "schema-sync sqlite with DANA_POLICY failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proposed = String::from_utf8(out.stdout)?;
    assert_eq!(fs::read_to_string(&lock_file)?, existing_lock_txt);
    assert!(!proposed.contains("secret_hr"));

    let reparsed = parse_lock(proposed.as_bytes())?;
    assert_eq!(format_lock(&reparsed), proposed);
    let entry = reparsed
        .lookup_db("Local", "accounts")
        .ok_or("missing accounts")?;
    assert_eq!(entry.row, vec!["financial", "pii"]);
    assert_eq!(entry.order, vec!["pii"]);
    assert!(entry.col("acct_id").is_some_and(|c| c.person_id));
    assert_eq!(
        entry.col("balance").map(|c| c.native_type),
        Some(NativeType::Numeric)
    );
    assert_eq!(
        entry.col("balance").map(|c| c.tags.clone()),
        Some(vec!["financial".to_owned()])
    );
    assert!(reparsed.lookup_file("expenses.csv").is_some());
    assert!(entry.keys.contains(&vec!["email".to_owned()]));

    let unfiltered = Command::new(dana_bin())
        .env_remove("DANA_POLICY")
        .env_remove("DANA_LOCK")
        .args([
            "schema-sync",
            "--db",
            &format!("Local={}", sq_path.display()),
        ])
        .output()?;
    assert!(
        unfiltered.status.success(),
        "mixed-column table must skip unsupported column with notice: {}",
        String::from_utf8_lossy(&unfiltered.stderr)
    );
    let unfiltered_stderr = String::from_utf8_lossy(&unfiltered.stderr);
    assert!(
        unfiltered_stderr.contains("skipped unsupported") && unfiltered_stderr.contains("salary"),
        "expected stderr skip notice for secret_hr.salary, got: {unfiltered_stderr}"
    );
    let unfiltered_lock = parse_lock(&unfiltered.stdout)?;
    let hr_entry = unfiltered_lock
        .lookup_db("Local", "secret_hr")
        .ok_or("missing secret_hr")?;
    assert_eq!(hr_entry.columns.len(), 1);
    assert_eq!(hr_entry.columns[0].name, "id");

    let gen_sq_path = dir.join("gen.sqlite");
    let gen_sq = SqliteConn::open_nofollow(
        gen_sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    gen_sq.execute_batch(
        "CREATE TABLE g (id BIGINT PRIMARY KEY NOT NULL, doubled BIGINT GENERATED ALWAYS AS (id * 2) STORED);\
         CREATE VIEW g_view AS SELECT id FROM g;",
    )?;
    let mut gen_dbs = BTreeMap::new();
    gen_dbs.insert("Gen".to_owned(), gen_sq_path.to_string_lossy().into_owned());
    let (gen_lock_txt, gen_notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        db_bindings: gen_dbs.clone(),
        existing_lock: None,
        policy: None,
        pg_schemas: vec![],
        ..Default::default()
    })?;
    assert!(
        gen_notices
            .iter()
            .any(|n| n.contains("generated") && n.contains("doubled")),
        "expected generated skip notice, got: {gen_notices:?}"
    );
    let gen_lock = parse_lock(gen_lock_txt.as_bytes())?;
    let g_entry = gen_lock.lookup_db("Gen", "g").ok_or("missing g")?;
    assert_eq!(g_entry.columns.len(), 1);
    assert_eq!(g_entry.columns[0].name, "id");
    let gv_entry = gen_lock
        .lookup_db("Gen", "g_view")
        .ok_or("missing g_view")?;
    assert_eq!(gv_entry.columns.len(), 1);
    assert_eq!(gv_entry.columns[0].name, "id");

    gen_sq.execute_batch("CREATE TABLE only_bad (x NUMERIC NOT NULL);")?;
    assert!(
        run_schema_sync(&SchemaSyncConfig {
            db_bindings: gen_dbs,
            existing_lock: None,
            policy: None,
            pg_schemas: vec![],
            ..Default::default()
        })
        .is_err()
    );

    let ctrl_sq_path = dir.join("ctrl.sqlite");
    let ctrl_sq = SqliteConn::open_nofollow(
        ctrl_sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    ctrl_sq.execute_batch("CREATE TABLE \"bad\ntable\" (id BIGINT PRIMARY KEY NOT NULL);")?;
    let mut ctrl_dbs = BTreeMap::new();
    ctrl_dbs.insert(
        "Ctrl".to_owned(),
        ctrl_sq_path.to_string_lossy().into_owned(),
    );
    let Err(ctrl_err) = run_schema_sync(&SchemaSyncConfig {
        db_bindings: ctrl_dbs,
        existing_lock: None,
        policy: None,
        pg_schemas: vec![],
        ..Default::default()
    }) else {
        return Err("control char in table name must fail".into());
    };
    assert!(!ctrl_err.contains("internal error"));

    let mut secret_dbs = BTreeMap::new();
    secret_dbs.insert(
        "Pg".to_owned(),
        "postgres://admin:TOP_SECRET_PW_999@db.example.org:5432/app".to_owned(),
    );
    let dbg = format!(
        "{:?}",
        SchemaSyncConfig {
            db_bindings: secret_dbs,
            existing_lock: None,
            policy: None,
            pg_schemas: vec![],
            ..Default::default()
        }
    );
    assert!(!dbg.contains("TOP_SECRET_PW_999"));
    assert!(dbg.contains("[REDACTED:secret]"));

    let Err(arg_err) = parse_schema_sync_args(&[
        "postgres://admin:TOP_SECRET_PW_888@db.example.org:5432/app".to_owned(),
    ]) else {
        return Err("bare URI without --db must fail".into());
    };
    assert!(!arg_err.contains("TOP_SECRET_PW_888"));

    let exp_flag = Command::new(dana_bin())
        .args([
            "schema-sync",
            "--allow-export",
            "--db",
            &format!("Local={}", sq_path.display()),
        ])
        .output()?;
    assert!(!exp_flag.status.success());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn schema_sync_postgres_preserves_floors_other_schemas_and_rejects_unsupported()
-> Result<(), Box<dyn std::error::Error>> {
    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };

    let pg_uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&pg_uri)?;
    pgc.execute(
        "CREATE TABLE students (\
            student_id BIGINT PRIMARY KEY NOT NULL,\
            email TEXT NOT NULL,\
            tuition NUMERIC NOT NULL,\
            born DATE NOT NULL,\
            updated TIMESTAMPTZ NOT NULL\
        )",
        &[],
    )?;
    let existing_pg_lock = parse_lock(
        br#"database Seminary postgres
table "analytics.events" {
  row [pii]
  order []
  ev_id: bigint [pii]
  key(.ev_id)
}
table "students" {
  row [ferpa, pii]
  order [ferpa, pii]
  student_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  tuition: numeric [financial]
  born: date [pii]
  updated: timestamptz []
  key(.student_id)
}
"#,
    )?;
    let mut pg_dbs = BTreeMap::new();
    pg_dbs.insert("Seminary".to_owned(), pg.uri_verify_full());
    let pg_synced = run_schema_sync(&SchemaSyncConfig {
        db_bindings: pg_dbs.clone(),
        existing_lock: Some(existing_pg_lock.clone()),
        policy: None,
        pg_schemas: vec!["public".to_owned()],
        ..Default::default()
    })?;
    let pg_reparsed = parse_lock(pg_synced.as_bytes())?;
    assert_eq!(pg_reparsed, existing_pg_lock);

    pgc.execute(
        "CREATE TABLE bad_pg (id BIGINT PRIMARY KEY NOT NULL, blob_json JSONB NOT NULL)",
        &[],
    )?;
    let (mixed_pg_txt, mixed_notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        db_bindings: pg_dbs.clone(),
        existing_lock: None,
        policy: None,
        pg_schemas: vec!["public".to_owned()],
        ..Default::default()
    })?;
    assert!(
        mixed_notices
            .iter()
            .any(|n| n.contains("blob_json") && n.contains("skipped")),
        "expected jsonb skip notice, got: {mixed_notices:?}"
    );
    let mixed_pg_lock = parse_lock(mixed_pg_txt.as_bytes())?;
    let bad_pg_entry = mixed_pg_lock
        .lookup_db("Seminary", "bad_pg")
        .ok_or("missing bad_pg")?;
    assert_eq!(bad_pg_entry.columns.len(), 1);
    assert_eq!(bad_pg_entry.columns[0].name, "id");

    pgc.execute("CREATE TABLE only_jsonb (blob_json JSONB NOT NULL)", &[])?;
    let only_bad_res = run_schema_sync(&SchemaSyncConfig {
        db_bindings: pg_dbs.clone(),
        existing_lock: None,
        policy: None,
        pg_schemas: vec!["public".to_owned()],
        ..Default::default()
    });
    assert!(only_bad_res.is_err());

    let pg_policy = parse_policy(br#"allow read db Seminary "students" [ferpa, financial, pii]"#)?;
    let filtered_pg = run_schema_sync(&SchemaSyncConfig {
        db_bindings: pg_dbs,
        existing_lock: Some(existing_pg_lock),
        policy: Some(pg_policy),
        pg_schemas: vec!["public".to_owned()],
        ..Default::default()
    })?;
    let filtered_lock = parse_lock(filtered_pg.as_bytes())?;
    assert!(filtered_lock.lookup_db("Seminary", "students").is_some());
    assert!(filtered_lock.lookup_db("Seminary", "bad_pg").is_none());
    assert!(filtered_lock.lookup_db("Seminary", "only_jsonb").is_none());
    assert!(
        filtered_lock
            .lookup_db("Seminary", "analytics.events")
            .is_none()
    );
    Ok(())
}

#[test]
fn infer_schema_enforces_auth_emits_custom_tags_and_checks_cleanly()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Seminary postgres
table "students" {
  row [audit_row, ferpa, pii]
  order [ferpa, pii]
  student_id: bigint [pii, person_id]
  email: text [pii, untrusted]
  "Gross Pay": numeric? [financial, payroll]
  "where": text [trusted]
  key(.student_id)
}

file "sub/never_exists.csv.gz" {
  row []
  order []
  "User ID": bigint []
  user_id: text [trusted]
  Category: text [trusted]
  key(."User ID")
}

"#,
    )?;
    let policy = parse_policy(
        br#"allow read db Seminary "students" [audit_row, ferpa, financial, payroll, pii]
allow read file "sub/never_exists.csv.gz" []
"#,
    )?;

    let schema_db = run_infer_schema(&InferSchemaConfig {
        lock: lock.clone(),
        policy: policy.clone(),
        target: InferTarget::Db {
            conn: "Seminary".to_owned(),
            table: "students".to_owned(),
        },
        schema_name: Some("Student".to_owned()),
    })?;
    assert!(schema_db.contains("tag audit_row"));
    assert!(schema_db.contains("tag payroll"));
    assert!(schema_db.contains("schema Student {"));
    assert!(schema_db.contains("student_id: Int [pii]"));
    assert!(schema_db.contains("email: Text [pii, untrusted]"));
    assert!(schema_db.contains("gross_pay: Decimal? from \"Gross Pay\" [financial, payroll]"));
    assert!(schema_db.contains("where_col: Text from \"where\""));
    assert!(schema_db.contains("key(.student_id)"));

    let full_prog = format!("{schema_db}\nsource s = db(Seminary, \"students\") as Student\n");
    check_source(full_prog.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(&full_prog)))?;

    let schema_file = run_infer_schema(&InferSchemaConfig {
        lock: lock.clone(),
        policy: policy.clone(),
        target: InferTarget::File("sub/never_exists.csv.gz".to_owned()),
        schema_name: None,
    })?;
    assert!(schema_file.contains("schema NeverExists {"));
    assert!(schema_file.contains("user_id: Int from \"User ID\""));
    assert!(schema_file.contains("user_id_2: Text from \"user_id\""));
    assert!(schema_file.contains("key(.user_id)"));
    assert!(!schema_file.contains("untrusted"));

    let narrow_policy = parse_policy(br#"allow read db Seminary "students" [pii]"#)?;
    let Err(denied_err) = run_infer_schema(&InferSchemaConfig {
        lock,
        policy: narrow_policy,
        target: InferTarget::Db {
            conn: "Seminary".to_owned(),
            table: "students".to_owned(),
        },
        schema_name: None,
    }) else {
        return Err("narrow policy must deny".into());
    };
    assert!(!denied_err.contains("ferpa"));
    assert!(!denied_err.contains("financial"));
    assert!(!denied_err.contains("audit_row"));

    let bad_kw = Command::new(dana_bin())
        .args(["infer-schema", "--name", "sum", "file", "a.csv"])
        .output()?;
    assert!(!bad_kw.status.success());

    let bad_untrusted = Command::new(dana_bin())
        .args(["infer-schema", "--name", "untrusted", "file", "a.csv"])
        .output()?;
    assert!(!bad_untrusted.status.success());

    let dup_name = Command::new(dana_bin())
        .args([
            "infer-schema",
            "--name",
            "A",
            "--name",
            "B",
            "file",
            "a.csv",
        ])
        .output()?;
    assert!(!dup_name.status.success());

    let exp_flag = Command::new(dana_bin())
        .args(["infer-schema", "--allow-export", "file", "a.csv"])
        .output()?;
    assert!(!exp_flag.status.success());

    Ok(())
}

#[test]
fn explain_reports_fields_grain_pushdown_releases_coarser_export_gate_and_zero_literals()
-> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(
        br#"database Store postgres
table "orders" {
  row [financial]
  order [financial]
  id: bigint [pii, person_id]
  region: text [trusted]
  day: date [pii]
  amt: bigint [financial]
  key(.id)
}
"#,
    )?;
    let base_policy = parse_policy(
        br#"allow read db Store "orders" [financial, pii]
allow write file "out.parquet" [financial, pii]
allow export file "out.parquet" [financial, pii]
"#,
    )?;

    let dana_src = r#"schema Order {
  id: Int [pii]
  region: Text
  day: Date [pii]
  amt: Int [financial]
  key(.id)
}
source orders = db(Store, "orders") as Order
pipeline windowed = orders
  |> where(.region == "SECRET_FILTER_LITERAL_XYZ")
  |> window(partition_by: [.region], order_by: [asc(.id)], rsum: running_sum(.amt), rm: rolling_mean(.amt, 3))
  |> redact(.id)
sink out = file("out.parquet", private: true, allows: [financial, pii]) from windowed
test "secret fixture hidden" {
  fake_db(orders, table {
    | id | region | day | amt |
    | --- | --- | --- | --- |
    | 1 | "FAKE_TABLE_SECRET_999" | Date("2026-01-01") | 10 |
  })
  assert table(windowed) == table {
    | id | region | day | amt | rsum | rm |
    | --- | --- | --- | --- | --- | --- |
    | "[REDACTED]" | "ASSERT_LITERAL_SECRET_777" | Date("2026-01-01") | 10 | 10 | 10.0 |
  }
}
"#;

    let explained = explain_source(dana_src.as_bytes(), &base_policy, Some(&lock))?;
    assert!(explained.contains("digest:"));
    assert!(explained.contains("outcome: [financial,pii]:trusted (protected)"));
    assert!(explained.contains("fields=[id:[pii]:trusted"));
    assert!(explained.contains("rsum:[financial,pii]:trusted(non-additive)"));
    assert!(explained.contains("sql-pushdown("));
    assert!(explained.contains("sql_pushdown_groups:"));
    assert!(explained.contains("ROWS BETWEEN 2 PRECEDING AND CURRENT ROW"));
    assert!(explained.contains("bound_params=1"));
    assert!(explained.contains("vm(redact executes in columnar VM)"));
    assert!(explained.contains("releases:"));
    assert!(explained.contains("redact"));
    assert!(explained.contains("effective=[financial,pii]:trusted export_gate=required"));
    assert!(!explained.contains("SECRET_FILTER_LITERAL_XYZ"));
    assert!(!explained.contains("FAKE_TABLE_SECRET_999"));
    assert!(!explained.contains("ASSERT_LITERAL_SECRET_777"));

    let supp_src = r#"schema Order {
  id: Int [pii]
  region: Text
  day: Date [pii]
  amt: Int [financial]
  key(.id)
}
source orders = db(Store, "orders") as Order
pipeline monthly = orders
  |> derive(month: coarsen(.day))
  |> group_by(.month)
  |> summarize(people: count_distinct(.id))
  |> suppress_small_groups(min: 5, distinct_by: .id)
sink preview = stdout from monthly
"#;
    let pre_unit = check_source(supp_src.as_bytes(), &base_policy, Some(&lock))
        .map_err(|d| d.render(Some(supp_src)))?;
    let dig = hex(&pre_unit.digest);
    let approved_policy_src = format!(
        "allow read db Store \"orders\" [financial, pii]\n\
         allow release \"{dig}\" sink preview plan 3 \"suppression\" coarser [month] [pii]\n"
    );
    let approved_policy = parse_policy(approved_policy_src.as_bytes())?;
    let supp_explained = explain_source(supp_src.as_bytes(), &approved_policy, Some(&lock))?;
    assert!(supp_explained.contains("approvals: suppression [pii] | coarser=[month]"));
    assert!(supp_explained.contains("stdout from p"));
    assert!(supp_explained.contains("export_gate=required"));

    let dir = TempDir::new("tools-exp")?;
    let src_path = dir.join("job.dana");
    fs::write(&src_path, dana_src)?;
    let bad_flag = Command::new(dana_bin())
        .args([
            "explain",
            "--allow-export",
            src_path.to_str().ok_or("non-utf8")?,
        ])
        .output()?;
    assert!(!bad_flag.status.success());

    Ok(())
}

#[test]
fn explain_distinguishes_formulas_without_literal_payloads()
-> Result<(), Box<dyn std::error::Error>> {
    let policy = parse_policy(include_bytes!("../../../examples/dana.policy"))?;
    let lock = parse_lock(include_bytes!("../../../examples/schema.lock"))?;
    let example = include_str!("../../../examples/enrollment_report.dana");
    let changed = example.replace("sum(.credits)", "sum(.credits + 987654321)");
    for (src, expected) in [
        (example, "credits = sum(.credits)"),
        (&changed[..], "credits = sum((.credits + <Int>))"),
    ] {
        let plain = explain_source(src.as_bytes(), &policy, Some(&lock))?;
        let json =
            dana_exec::runtime::explain::explain_source_json(src.as_bytes(), &policy, Some(&lock))?;
        for report in [plain, json] {
            assert!(report.contains(expected));
            assert!(report.contains("headcount = count_distinct(.student_id)"));
            assert!(report.contains("order by desc(.credits) | rank = rank()"));
            assert!(report.contains("asc(.rank), asc(.program)"));
            assert!(!report.contains("987654321"));
        }
    }
    Ok(())
}

#[test]
fn explain_expands_helpers_without_echoing_constraints_or_interpolation_text()
-> Result<(), Box<dyn std::error::Error>> {
    let policy = parse_policy(include_bytes!("../../../examples/dana.policy"))?;
    let lock = parse_lock(include_bytes!("../../../examples/schema.lock"))?;
    let src = br#"param cutoff: Decimal = 987654.33
schema Expense {
  category: Text from "Category" where .category != "HIDDEN_CATEGORY"
  amount: Decimal from "Amount"
}
fn include_row(x: Decimal) -> Bool { x >= cutoff }
source receipts = file("expenses.csv") as Expense
pipeline kept = receipts.ok |> where(include_row(.amount))
  |> derive(label: "HIDDEN_PREFIX${.category}HIDDEN_SUFFIX")
sink out = stdout from kept
"#;
    let plain = explain_source(src, &policy, Some(&lock))?;
    let json = dana_exec::runtime::explain::explain_source_json(src, &policy, Some(&lock))?;
    for report in [plain, json] {
        assert!(report.contains("category: (.category != <Text>)"));
        assert!(report.contains("(.amount >= <Decimal>)"));
        assert!(report.contains("label = interpolate(.category)"));
        assert!(!report.contains("987654"));
        assert!(!report.contains("HIDDEN_"));
    }
    Ok(())
}
