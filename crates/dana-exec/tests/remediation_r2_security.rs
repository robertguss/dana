#![forbid(unsafe_code)]

use dana_core::firewall::FirewallRules;
use dana_core::frontend::{SourceBundle, check_bundle};
use dana_core::host::lock::{DbEngine, parse_lock};
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Base, ColGrain, Field, Gen, Label, Risk, ScalarTy, Trust};
use dana_exec::db::sqlite::SqliteUpsertTx;
use dana_exec::ffi::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::fs_safe::HostFs;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::dry_run::dry_run_with_preview;
use dana_exec::runtime::loader::{MAX_WORKSPACE_FILE_BYTES, load_entry_workspace};
use dana_exec::runtime::schema_sync::{SchemaSyncConfig, run_schema_sync};
use dana_exec::runtime::{PreviewMode, RunConfig, run_with_config_opts};
use dana_exec::vm::fixtures::run_tests;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("dana_r2_sec_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn test_field(name: &str, base: Base) -> Field {
    Field {
        name: name.to_owned(),
        ty: ScalarTy::required(base),
        label: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        grain: ColGrain {
            risk: Risk::Current,
            origins: vec![],
        },
        generation: Gen::Raw,
    }
}

#[test]
fn c6_sqlite_errors_strip_raw_cell_values_and_trigger_errmsg() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("c6_sqlite")?;
    let db_path = dir.0.join("secret.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE bool_tbl (id BIGINT PRIMARY KEY NOT NULL, flag BOOLEAN NOT NULL);\
         INSERT INTO bool_tbl VALUES (1, 987654321);\
         CREATE TABLE flt_tbl (id BIGINT PRIMARY KEY NOT NULL, score INT_DOUBLE NOT NULL);\
         INSERT INTO flt_tbl VALUES (1, 9007199254740993);\
         CREATE TABLE src_tbl (id BIGINT PRIMARY KEY NOT NULL, val BIGINT NOT NULL);\
         INSERT INTO src_tbl VALUES (1, 42);\
         CREATE TABLE dst_tbl (id BIGINT PRIMARY KEY NOT NULL, val BIGINT NOT NULL);\
         CREATE TRIGGER deny_ins BEFORE INSERT ON dst_tbl BEGIN \
           SELECT RAISE(ABORT, 'SECRET_TRIGGER_TEXT'); \
         END;",
    )?;
    drop(conn);

    let lock = parse_lock(
        br#"database App sqlite
table "bool_tbl" {
  row []
  order []
  id: bigint []
  flag: boolean []
  key(.id)
}
table "dst_tbl" {
  row []
  order []
  id: bigint []
  val: bigint []
  key(.id)
}
table "flt_tbl" {
  row []
  order []
  id: bigint []
  score: double []
  key(.id)
}
table "src_tbl" {
  row []
  order []
  id: bigint []
  val: bigint []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db App "bool_tbl" []
allow read db App "flt_tbl" []
allow read db App "src_tbl" []
allow write db App "dst_tbl" []
"#,
    )?;

    let bool_job = dir.0.join("bool.dana");
    fs::write(
        &bool_job,
        r#"schema Row { id: Int flag: Bool key(.id) }
source s = db(App, "bool_tbl") as Row
sink out = stdout from s
"#,
    )?;
    let bool_err = run_with_config_opts(
        &RunConfig {
            file: bool_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("Bool decode of 987654321 must fail")?;
    assert!(
        !bool_err.contains("987654321"),
        "leaked cell value: {bool_err}"
    );
    assert!(bool_err.contains("expected 0/1 for Bool"), "{bool_err}");

    let flt_job = dir.0.join("flt.dana");
    fs::write(
        &flt_job,
        r#"schema Row { id: Int score: Float key(.id) }
source s = db(App, "flt_tbl") as Row
sink out = stdout from s
"#,
    )?;
    let flt_err = run_with_config_opts(
        &RunConfig {
            file: flt_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("Float decode of 9007199254740993 must fail")?;
    assert!(
        !flt_err.contains("9007199254740993"),
        "leaked integer cell value: {flt_err}"
    );
    assert!(flt_err.contains("not exact in binary64"), "{flt_err}");

    let trig_job = dir.0.join("trig.dana");
    fs::write(
        &trig_job,
        r#"schema Row { id: Int val: Int key(.id) }
source s = db(App, "src_tbl") as Row
sink out = db_upsert(App, "dst_tbl", key: .id, allows: []) from s
"#,
    )?;
    let trig_err = run_with_config_opts(
        &RunConfig {
            file: trig_job,
            policy,
            lock: Some(lock.clone()),
            root: None,
            db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: true,
            parquet_compression: ParquetCompression::Zstd,
        },
        false,
    )
    .err()
    .ok_or("SQLite trigger RAISE(ABORT, ...) must fail")?;
    assert!(
        !trig_err.contains("SECRET_TRIGGER_TEXT"),
        "leaked sqlite3_errmsg trigger text: {trig_err}"
    );
    assert!(trig_err.contains("code "), "{trig_err}");

    let entry_lock = lock
        .lookup_db("App", "dst_tbl")
        .ok_or("missing dst_tbl lock")?;
    let f_id = test_field("id", Base::Int);
    let f_val = test_field("val", Base::Int);
    let f_ghost = test_field("ghost", Base::Int);

    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[],
            &["id".into()]
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_val.clone()],
            &[],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_id.clone()],
            &["id".into()],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id.clone(), f_val.clone()],
            &["id".into(), "id".into()],
        )
        .is_err()
    );
    assert!(
        SqliteUpsertTx::begin(
            &db_path,
            DbEngine::Sqlite,
            "dst_tbl",
            entry_lock,
            &[f_id, f_ghost],
            &["id".into()],
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn h4_dry_run_allow_preview_protects_secret_membership_order_and_columns()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h4_preview")?;
    let db_path = dir.0.join("h4.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE tbl_a (id BIGINT PRIMARY KEY NOT NULL, sec BIGINT NOT NULL, tag_col TEXT NOT NULL);\
         CREATE TABLE tbl_b (id BIGINT PRIMARY KEY NOT NULL, sec BIGINT NOT NULL, tag_col TEXT NOT NULL);\
         BEGIN;",
    )?;
    for i in 1..=60i64 {
        conn.execute_batch(&format!(
            "INSERT INTO tbl_a VALUES ({i}, {i}, 'tok_{i}');\
             INSERT INTO tbl_b VALUES ({i}, {}, 'tok_{i}');",
            61 - i
        ))?;
    }
    conn.execute_batch("COMMIT;")?;
    drop(conn);
    fs::write(dir.0.join("f.csv"), "id,sec\n1,10\n2,20\n")?;

    let lock = parse_lock(
        br#"database App sqlite
table "tbl_a" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
  tag_col: text [secret, trusted]
  key(.id)
}
table "tbl_b" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
  tag_col: text [secret, trusted]
  key(.id)
}
file "f.csv" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db App "tbl_a" [secret]
allow read db App "tbl_b" [secret]
allow read file "f.csv" [secret]
"#,
    )?;
    let db_bindings = BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]);

    let filt_job = dir.0.join("filt.dana");
    fs::write(
        &filt_job,
        r#"schema Row {
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}
source s = db(App, "tbl_a") as Row
pipeline p = s |> where(.sec > 30) |> select(.id)
sink out = stdout from p
"#,
    )?;
    let filt_out = dry_run_with_preview(
        &RunConfig {
            file: filt_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(filt_out.contains("[WITHHELD]"), "{filt_out}");
    assert!(
        !filt_out.contains("rows:"),
        "must not leak secret-filtered count: {filt_out}"
    );

    let file_sec_job = dir.0.join("file_sec.dana");
    fs::write(
        &file_sec_job,
        r#"schema Row { id: Int sec: Int [secret] }
source s = file("f.csv") as Row
sink out = stdout from s.ok
"#,
    )?;
    let file_sec_out = dry_run_with_preview(
        &RunConfig {
            file: file_sec_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(file_sec_out.contains("[WITHHELD]"), "{file_sec_out}");
    assert!(!file_sec_out.contains("rows:"), "{file_sec_out}");

    let sort_job_a = dir.0.join("sort_a.dana");
    let sort_job_b = dir.0.join("sort_b.dana");
    let sort_src = |tname: &str| {
        format!(
            r#"schema Row {{
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}}
source s = db(App, "{tname}") as Row
pipeline p = s |> sort(asc(.sec)) |> select(.id, .tag_col)
sink out = stdout from p
"#
        )
    };
    fs::write(&sort_job_a, sort_src("tbl_a"))?;
    fs::write(&sort_job_b, sort_src("tbl_b"))?;
    let sort_out_a = dry_run_with_preview(
        &RunConfig {
            file: sort_job_a,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    let sort_out_b = dry_run_with_preview(
        &RunConfig {
            file: sort_job_b,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: db_bindings.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert_eq!(
        sort_out_a, sort_out_b,
        "secret-sorted allow-preview must be invariant to secret order"
    );
    assert!(sort_out_a.contains("rows: 60"), "{sort_out_a}");
    assert!(sort_out_a.contains("[REDACTED:secret]"), "{sort_out_a}");
    assert!(
        !sort_out_a.contains("tok_"),
        "secret column leaked: {sort_out_a}"
    );

    let col_job = dir.0.join("col_sec.dana");
    fs::write(
        &col_job,
        r#"schema Row {
  id: Int
  sec: Int [secret]
  tag_col: Text [secret]
  key(.id)
}
source s = db(App, "tbl_a") as Row
sink out = stdout from s
"#,
    )?;
    let col_out = dry_run_with_preview(
        &RunConfig {
            file: col_job,
            policy,
            lock: Some(lock),
            root: Some(dir.0.clone()),
            db_bindings,
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        PreviewMode::AllowPreview,
    )?;
    assert!(col_out.contains("rows: 60"), "{col_out}");
    assert!(
        col_out.contains("| 1 | [REDACTED:secret] | [REDACTED:secret] |"),
        "{col_out}"
    );
    assert!(!col_out.contains("tok_"), "{col_out}");
    Ok(())
}

#[test]
fn m3_diff_cell_escapes_backslashes_and_caps_huge_cells() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "in.csv" {
  row []
  order []
  s: text [trusted]
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "in.csv" []"#)?;
    let slash_src = r#"schema Row { s: Text }
source src = file("in.csv") as Row
pipeline p = src.ok
test "backslash vs newline" {
  fake_file(src, table {
    | s |
    | --- |
    | "\n" |
  })
  assert table(p) == table {
    | s |
    | --- |
    | "\\n" |
  }
}
"#;
    let diag = run_tests(slash_src.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("newline vs backslash-n must fail")?;
    let rendered = diag.render(Some(slash_src));
    assert!(
        rendered.contains("expected: | \"\\\\n\" |"),
        "expected literal backslash-n escaped distinctly: {rendered}"
    );
    assert!(
        rendered.contains("actual:   | \"\\n\" |"),
        "actual newline escaped distinctly: {rendered}"
    );

    let big_src = r#"schema Row { s: Text }
source src = file("in.csv") as Row
pipeline p = src.ok
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
  |> derive(s: .s.replace("x", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"))
test "huge cell capped" {
  fake_file(src, table {
    | s |
    | --- |
    | "x" |
  })
  assert table(p) == table {
    | s |
    | --- |
    | "small" |
  }
}
"#;
    let big_diag = run_tests(big_src.as_bytes(), &policy, Some(&lock))
        .err()
        .ok_or("huge replace mismatch must fail")?;
    let detail = big_diag.detail.as_deref().map_or("", String::as_str);
    assert!(
        detail.contains("...\""),
        "huge cell must truncate with ellipsis: {detail}"
    );
    assert!(
        detail.len() <= 32 * 1024,
        "diff output exceeded 32 KiB: {} bytes",
        detail.len()
    );
    Ok(())
}

#[test]
fn h5_substitute_params_budget_and_single_param_cap() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"file "in.csv" {
  row []
  order []
  id: bigint []
}
"#,
    )?;
    let policy = parse_policy(br#"allow read file "in.csv" []"#)?;

    let mut prog = String::from(
        "param big: Text\n\
         schema Row { id: Int }\n\
         source src = file(\"in.csv\") as Row\n\
         pipeline p = src.ok |> derive(\n",
    );
    for i in 0..1000 {
        if i > 0 {
            prog.push_str(",\n");
        }
        prog.push_str(&format!("  c{i}: big"));
    }
    prog.push_str("\n)\nsink out = stdout from p\n");

    let bundle = SourceBundle::unnamed(prog.into_bytes());
    let mut params = BTreeMap::new();
    params.insert("big".to_owned(), "A".repeat(100 * 1024));
    let err = check_bundle(&bundle, &params, &policy, Some(&lock))
        .err()
        .ok_or("100 KiB x 1000 param substitution must fail with E0102")?;
    assert_eq!(err.diagnostic.code, "E0102", "{}", err.render());
    assert!(
        err.diagnostic.message.contains("budget"),
        "{}",
        err.diagnostic.message
    );

    let single_src = b"param big: Text\nschema Row { id: Int }\nsource src = file(\"in.csv\") as Row\nsink out = stdout from src.ok\n";
    let single_bundle = SourceBundle::unnamed(single_src.to_vec());
    let mut huge_param = BTreeMap::new();
    huge_param.insert("big".to_owned(), "B".repeat(2 * 1024 * 1024));
    let single_err = check_bundle(&single_bundle, &huge_param, &policy, Some(&lock))
        .err()
        .ok_or("single 2 MiB CLI param must fail with E0102")?;
    assert_eq!(
        single_err.diagnostic.code,
        "E0102",
        "{}",
        single_err.render()
    );
    Ok(())
}

#[test]
fn h6_loader_bounds_repeated_imports_fifo_and_firewall_scrubbing() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h6_loader_fw")?;

    let huge_entry = dir.0.join("huge.dana");
    fs::write(&huge_entry, vec![b' '; MAX_WORKSPACE_FILE_BYTES + 16])?;
    let huge_err = load_entry_workspace(&huge_entry)
        .err()
        .ok_or("CLI entry > 4 MiB must be rejected")?;
    assert!(huge_err.contains("4 MiB"), "{huge_err}");

    fs::write(dir.0.join("a.dana"), "fn helper(x: Int) -> Int = x + 1\n")?;
    let mut main_src = String::new();
    for _ in 0..200 {
        main_src.push_str("import \"a.dana\"\n");
    }
    main_src.push_str("schema Row { id: Int }\n");
    let main_path = dir.0.join("main.dana");
    fs::write(&main_path, main_src)?;
    let bundle = load_entry_workspace(&main_path)?;
    assert_eq!(bundle.files.len(), 2, "repeated import must deduplicate");

    #[cfg(unix)]
    {
        let fifo_path = dir.0.join("hang.csv");
        let st = std::process::Command::new("mkfifo")
            .arg(&fifo_path)
            .status()?;
        assert!(st.success(), "mkfifo failed");
        let host = HostFs::new(&dir.0)?;
        let fifo_err = host
            .open_read("hang.csv")
            .err()
            .ok_or("HostFs::open_read on FIFO must fail immediately")?;
        assert!(fifo_err.contains("not a regular file"), "{fifo_err}");
    }

    let rules = FirewallRules::<Vec<u8>>::default();
    let raw_uri = "err: postgres://u:p;1@db:5432/app?password=sec;part1,part2&sslmode=require https://api.example.com/v1?token=tk;a,b&ok=1 Authorization: Basic dXNlcjpwYXNz== Authorization: Bearer tok_xyz";
    let scrubbed = rules.scrub_error(raw_uri);
    for leaked in [
        "p;1",
        "sec;part1,part2",
        "part1",
        "part2",
        "tk;a,b",
        "a,b",
        "dXNlcjpwYXNz==",
        "tok_xyz",
    ] {
        assert!(
            !scrubbed.contains(leaked),
            "leaked '{leaked}' in: {scrubbed}"
        );
    }
    assert!(scrubbed.contains("sslmode=require"), "{scrubbed}");
    assert!(scrubbed.contains("ok=1"), "{scrubbed}");
    assert!(
        scrubbed.contains("Authorization: Basic [REDACTED:secret]"),
        "{scrubbed}"
    );
    assert!(
        scrubbed.contains("Authorization: Bearer [REDACTED:secret]"),
        "{scrubbed}"
    );
    Ok(())
}

#[test]
fn h8_schema_sync_sqlite_person_id_survives_retype_and_rejects_nullable()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("h8_sync")?;
    let db_retype = dir.0.join("retype.sqlite");
    let conn1 = SqliteConn::open_nofollow(
        db_retype.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn1
        .execute_batch("CREATE TABLE users (pid TEXT PRIMARY KEY NOT NULL, name TEXT NOT NULL);")?;
    drop(conn1);

    let prev_lock = parse_lock(
        br#"database App sqlite
table "users" {
  row [pii]
  order []
  pid: bigint [pii, person_id]
  name: text [trusted]
  key(.pid)
}
"#,
    )?;
    let synced_txt = run_schema_sync(&SchemaSyncConfig {
        db_bindings: BTreeMap::from([("App".into(), db_retype.to_string_lossy().into_owned())]),
        existing_lock: Some(prev_lock.clone()),
        policy: None,
        pg_schemas: vec![],
    })?;
    let synced_lock = parse_lock(synced_txt.as_bytes())?;
    let pid_col = synced_lock
        .lookup_db("App", "users")
        .and_then(|e| e.col("pid"))
        .ok_or("missing pid col")?;
    assert!(
        pid_col.person_id,
        "person_id must survive bigint -> text: {synced_txt}"
    );

    let db_nullable = dir.0.join("nullable.sqlite");
    let conn2 = SqliteConn::open_nofollow(
        db_nullable.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn2.execute_batch("CREATE TABLE users (pid BIGINT, name TEXT NOT NULL);")?;
    drop(conn2);
    let err = run_schema_sync(&SchemaSyncConfig {
        db_bindings: BTreeMap::from([("App".into(), db_nullable.to_string_lossy().into_owned())]),
        existing_lock: Some(prev_lock),
        policy: None,
        pg_schemas: vec![],
    })
    .err()
    .ok_or("person_id turning nullable must fail schema-sync explicitly")?;
    assert!(err.contains("person_id"), "{err}");
    Ok(())
}
