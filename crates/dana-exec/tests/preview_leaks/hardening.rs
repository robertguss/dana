#![forbid(unsafe_code)]

use crate::common::EphemeralPostgres;
use crate::{clean_dana_env, dana_bin, run_dry_run_cli, temp_dir};
use dana_core::host::policy::Policy;
use dana_core::ir::{
    Base, ColGrain, Destination, Field, Gen, Grain, Label, Payload, Risk, ScalarTy, Sink, SinkTy,
    TableTy, Trust, Value,
};
use dana_exec::db::postgres::PostgresClient;
use dana_exec::db::{SqlParam, parse_postgres_uri};
use dana_exec::ffi::{SqliteConn, SqliteOpenMode, StepResult};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::RunConfig;
use dana_exec::runtime::dry_run::{
    DryRunUpsertDiff, PROTECTED_DRY_RUN_ACK, dry_run_with_config, render_sink_preview,
};
use std::collections::BTreeMap;
use std::fs;
use std::process::Command;

#[test]
fn write_only_and_confidential_order_target_upsert_diff_withheld()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = temp_dir("diff_authz")?;
    let sq_a = dir.join("a.sqlite");
    let sq_b = dir.join("b.sqlite");

    let init_sq = |path: &std::path::Path,
                   dst_rows: &[(i64, &str)]|
     -> Result<(), Box<dyn std::error::Error>> {
        let c = SqliteConn::open_nofollow(
            path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        c.execute_batch(
            "CREATE TABLE src (id INTEGER PRIMARY KEY NOT NULL, v TEXT NOT NULL);\
             CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, v TEXT NOT NULL);",
        )?;
        let mut s = c.prepare("INSERT INTO src VALUES (?, ?)")?;
        s.bind_int64(1, 1)?;
        s.bind_text(2, "probe")?;
        assert_eq!(s.step()?, StepResult::Done);
        for (id, v) in dst_rows {
            let mut d = c.prepare("INSERT INTO dst VALUES (?, ?)")?;
            d.bind_int64(1, *id)?;
            d.bind_text(2, v)?;
            assert_eq!(d.step()?, StepResult::Done);
        }
        Ok(())
    };

    init_sq(&sq_a, &[])?;
    init_sq(&sq_b, &[(1, "probe")])?;

    let dana_src = r#"schema Row {
  id: Int
  v: Text [untrusted]
  key(.id)
}
source s = db(Store, "src") as Row
sink up = db_upsert(Store, "dst", key: .id, allows: []) from s
"#;
    let src_path = dir.join("write_only.dana");
    fs::write(&src_path, dana_src)?;

    let make_public_lock = |engine: &str| {
        format!(
            "database Store {engine}\n\
             table \"dst\" {{\n  row []\n  order []\n  id: bigint []\n  v: text [untrusted]\n  key(.id)\n}}\n\
             table \"src\" {{\n  row []\n  order []\n  id: bigint []\n  v: text [untrusted]\n  key(.id)\n}}\n"
        )
    };
    let make_order_pii_lock = |engine: &str| {
        format!(
            "database Store {engine}\n\
             table \"dst\" {{\n  row []\n  order [pii]\n  id: bigint []\n  v: text [untrusted]\n  key(.id)\n}}\n\
             table \"src\" {{\n  row []\n  order []\n  id: bigint []\n  v: text [untrusted]\n  key(.id)\n}}\n"
        )
    };

    let write_only_policy = dir.join("write_only.policy");
    fs::write(
        &write_only_policy,
        "allow read db Store \"src\" []\nallow write db Store \"dst\" []\n",
    )?;
    let sq_pub_lock = dir.join("pub_sq.lock");
    fs::write(&sq_pub_lock, make_public_lock("sqlite"))?;

    let ra = run_dry_run_cli(
        &src_path,
        &write_only_policy,
        &sq_pub_lock,
        sq_a.to_str().ok_or("non-utf8")?,
        None,
    )?;
    let rb = run_dry_run_cli(
        &src_path,
        &write_only_policy,
        &sq_pub_lock,
        sq_b.to_str().ok_or("non-utf8")?,
        None,
    )?;
    assert_eq!(ra.0, 0, "stderr: {}", String::from_utf8_lossy(&ra.2));
    assert_eq!(ra, rb, "write-only target leaked via dry-run diff");
    let out_wo = String::from_utf8(ra.1)?;
    assert!(out_wo.contains("diff: [WITHHELD]\n"), "out={out_wo}");
    assert!(!out_wo.contains("inserts="), "out={out_wo}");

    let read_write_policy = dir.join("rw.policy");
    fs::write(
        &read_write_policy,
        "allow read db Store \"src\" []\n\
         allow read db Store \"dst\" [pii]\n\
         allow write db Store \"dst\" []\n",
    )?;
    let sq_ord_lock = dir.join("ord_sq.lock");
    fs::write(&sq_ord_lock, make_order_pii_lock("sqlite"))?;

    let oa = run_dry_run_cli(
        &src_path,
        &read_write_policy,
        &sq_ord_lock,
        sq_a.to_str().ok_or("non-utf8")?,
        None,
    )?;
    let ob = run_dry_run_cli(
        &src_path,
        &read_write_policy,
        &sq_ord_lock,
        sq_b.to_str().ok_or("non-utf8")?,
        None,
    )?;
    assert_eq!(oa.0, 0, "stderr: {}", String::from_utf8_lossy(&oa.2));
    assert_eq!(oa, ob, "order [pii] target leaked via dry-run diff");
    let out_ord = String::from_utf8(oa.1)?;
    assert!(out_ord.contains("diff: [WITHHELD]\n"), "out={out_ord}");
    assert!(!out_ord.contains("inserts="), "out={out_ord}");

    if let (Some(pg_a), Some(pg_b)) = (
        EphemeralPostgres::start_or_skip()?,
        EphemeralPostgres::start_or_skip()?,
    ) {
        let init_pg = |pg: &EphemeralPostgres,
                       dst_rows: &[(i64, &str)]|
         -> Result<(), Box<dyn std::error::Error>> {
            let mut c = PostgresClient::connect(&parse_postgres_uri(&pg.uri_verify_full())?)?;
            c.execute(
                "CREATE TABLE src (id BIGINT PRIMARY KEY NOT NULL, v TEXT NOT NULL)",
                &[],
            )?;
            c.execute(
                "CREATE TABLE dst (id BIGINT PRIMARY KEY NOT NULL, v TEXT NOT NULL)",
                &[],
            )?;
            c.execute(
                "INSERT INTO src VALUES ($1, $2)",
                &[SqlParam::Int(1), SqlParam::Text("probe".to_owned())],
            )?;
            for (id, v) in dst_rows {
                c.execute(
                    "INSERT INTO dst VALUES ($1, $2)",
                    &[SqlParam::Int(*id), SqlParam::Text((*v).to_owned())],
                )?;
            }
            Ok(())
        };
        init_pg(&pg_a, &[])?;
        init_pg(&pg_b, &[(1, "probe")])?;

        let pg_pub_lock = dir.join("pub_pg.lock");
        fs::write(&pg_pub_lock, make_public_lock("postgres"))?;
        let pa = run_dry_run_cli(
            &src_path,
            &write_only_policy,
            &pg_pub_lock,
            &pg_a.uri_verify_full(),
            None,
        )?;
        let pb = run_dry_run_cli(
            &src_path,
            &write_only_policy,
            &pg_pub_lock,
            &pg_b.uri_verify_full(),
            None,
        )?;
        assert_eq!(pa.0, 0, "stderr: {}", String::from_utf8_lossy(&pa.2));
        assert_eq!(pa, pb);
        assert!(String::from_utf8(pa.1)?.contains("diff: [WITHHELD]\n"));

        let pg_ord_lock = dir.join("ord_pg.lock");
        fs::write(&pg_ord_lock, make_order_pii_lock("postgres"))?;
        let poa = run_dry_run_cli(
            &src_path,
            &read_write_policy,
            &pg_ord_lock,
            &pg_a.uri_verify_full(),
            None,
        )?;
        let pob = run_dry_run_cli(
            &src_path,
            &read_write_policy,
            &pg_ord_lock,
            &pg_b.uri_verify_full(),
            None,
        )?;
        assert_eq!(poa.0, 0, "stderr: {}", String::from_utf8_lossy(&poa.2));
        assert_eq!(poa, pob);
        assert!(String::from_utf8(poa.1)?.contains("diff: [WITHHELD]\n"));
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn non_null_sink_into_nullable_db_column_with_existing_null()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = temp_dir("nullable_diff")?;
    let sq_path = dir.join("nulls.sqlite");
    let sq = SqliteConn::open_nofollow(
        sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    sq.execute_batch(
        "CREATE TABLE src (id INTEGER PRIMARY KEY NOT NULL, bio TEXT NOT NULL);\
         CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, bio TEXT);",
    )?;
    for (id, bio) in [(1, "filled"), (2, "same"), (3, "new")] {
        let mut st = sq.prepare("INSERT INTO src VALUES (?, ?)")?;
        st.bind_int64(1, id)?;
        st.bind_text(2, bio)?;
        assert_eq!(st.step()?, StepResult::Done);
    }
    {
        let mut st = sq.prepare("INSERT INTO dst VALUES (1, NULL)")?;
        assert_eq!(st.step()?, StepResult::Done);
        let mut st2 = sq.prepare("INSERT INTO dst VALUES (2, 'same')")?;
        assert_eq!(st2.step()?, StepResult::Done);
    }

    let dana_src = r#"schema Note {
  id: Int
  bio: Text [untrusted]
  key(.id)
}
source s = db(Store, "src") as Note
sink up = db_upsert(Store, "dst", key: .id, allows: []) from s
"#;
    let make_lock = |engine: &str| {
        format!(
            "database Store {engine}\n\
             table \"dst\" {{\n  row []\n  order []\n  id: bigint []\n  bio: text? [untrusted]\n  key(.id)\n}}\n\
             table \"src\" {{\n  row []\n  order []\n  id: bigint []\n  bio: text [untrusted]\n  key(.id)\n}}\n"
        )
    };
    let pol_path = dir.join("p.policy");
    let src_path = dir.join("p.dana");
    let sq_lock = dir.join("sq.lock");
    fs::write(&src_path, dana_src)?;
    fs::write(
        &pol_path,
        "allow read db Store \"src\" []\nallow read db Store \"dst\" []\nallow write db Store \"dst\" []\n",
    )?;
    fs::write(&sq_lock, make_lock("sqlite"))?;

    let (code_sq, out_sq, err_sq) = run_dry_run_cli(
        &src_path,
        &pol_path,
        &sq_lock,
        sq_path.to_str().ok_or("non-utf8")?,
        None,
    )?;
    assert_eq!(code_sq, 0, "stderr: {}", String::from_utf8_lossy(&err_sq));
    let txt_sq = String::from_utf8(out_sq)?;
    assert!(
        txt_sq.contains("diff: inserts=1 updates=1 unchanged=1\n"),
        "txt={txt_sq}"
    );

    if let Some(pg) = EphemeralPostgres::start_or_skip()? {
        let mut pgc = PostgresClient::connect(&parse_postgres_uri(&pg.uri_verify_full())?)?;
        pgc.execute(
            "CREATE TABLE src (id BIGINT PRIMARY KEY NOT NULL, bio TEXT NOT NULL)",
            &[],
        )?;
        pgc.execute(
            "CREATE TABLE dst (id BIGINT PRIMARY KEY NOT NULL, bio TEXT)",
            &[],
        )?;
        for (id, bio) in [(1i64, "filled"), (2, "same"), (3, "new")] {
            pgc.execute(
                "INSERT INTO src VALUES ($1, $2)",
                &[SqlParam::Int(id), SqlParam::Text(bio.to_owned())],
            )?;
        }
        pgc.execute(
            "INSERT INTO dst VALUES ($1, $2)",
            &[SqlParam::Int(1), SqlParam::Null],
        )?;
        pgc.execute(
            "INSERT INTO dst VALUES ($1, $2)",
            &[SqlParam::Int(2), SqlParam::Text("same".to_owned())],
        )?;
        let pg_lock = dir.join("pg.lock");
        fs::write(&pg_lock, make_lock("postgres"))?;
        let (code_pg, out_pg, err_pg) =
            run_dry_run_cli(&src_path, &pol_path, &pg_lock, &pg.uri_verify_full(), None)?;
        assert_eq!(code_pg, 0, "stderr: {}", String::from_utf8_lossy(&err_pg));
        assert_eq!(txt_sq, String::from_utf8(out_pg)?);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn withheld_diff_enforces_duplicate_keys_and_schema_drift() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = temp_dir("withheld_checks")?;
    let root = dir.join("root");
    fs::create_dir_all(&root)?;
    fs::write(root.join("dup.csv"), "id,v\n1,a\n1,b\n")?;
    fs::write(root.join("ok.csv"), "id,v\n1,a\n")?;

    let sq_path = dir.join("t.sqlite");
    let sq = SqliteConn::open_nofollow(
        sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    sq.execute_batch("CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, v TEXT NOT NULL);")?;

    let lock_path = dir.join("s.lock");
    fs::write(
        &lock_path,
        "database Store sqlite\n\
         table \"dst\" {\n  row []\n  order []\n  id: bigint []\n  v: text [trusted]\n  key(.id)\n}\n\
         file \"dup.csv\" {\n  row []\n  order []\n  id: bigint []\n  v: text [trusted]\n  key(.id)\n}\n\
         file \"ok.csv\" {\n  row []\n  order []\n  id: bigint []\n  v: text [trusted]\n  key(.id)\n}\n",
    )?;
    let pol_path = dir.join("p.policy");
    fs::write(
        &pol_path,
        "allow read file \"dup.csv\" []\nallow read file \"ok.csv\" []\nallow write db Store \"dst\" []\n",
    )?;

    let dup_dana = dir.join("dup.dana");
    fs::write(
        &dup_dana,
        "schema Row {\n  id: Int\n  v: Text\n  key(.id)\n}\n\
         source s = file(\"dup.csv\") as Row\n\
         sink up = db_upsert(Store, \"dst\", key: .id, allows: []) from s.ok\n",
    )?;
    let (code_dup, _, err_dup) = run_dry_run_cli(
        &dup_dana,
        &pol_path,
        &lock_path,
        sq_path.to_str().ok_or("non-utf8")?,
        Some(&root),
    )?;
    assert_ne!(code_dup, 0);
    assert!(
        String::from_utf8_lossy(&err_dup).contains("duplicate"),
        "stderr={}",
        String::from_utf8_lossy(&err_dup)
    );

    let drift_sq_path = dir.join("drift.sqlite");
    let drift_sq = SqliteConn::open_nofollow(
        drift_sq_path.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    drift_sq
        .execute_batch("CREATE TABLE dst (id INTEGER PRIMARY KEY NOT NULL, v INTEGER NOT NULL);")?;

    let ok_dana = dir.join("ok.dana");
    fs::write(
        &ok_dana,
        "schema Row {\n  id: Int\n  v: Text\n  key(.id)\n}\n\
         source s = file(\"ok.csv\") as Row\n\
         sink up = db_upsert(Store, \"dst\", key: .id, allows: []) from s.ok\n",
    )?;
    let (code_drift, _, err_drift) = run_dry_run_cli(
        &ok_dana,
        &pol_path,
        &lock_path,
        drift_sq_path.to_str().ok_or("non-utf8")?,
        Some(&root),
    )?;
    assert_ne!(code_drift, 0);
    assert!(
        String::from_utf8_lossy(&err_drift).contains("drift"),
        "stderr={}",
        String::from_utf8_lossy(&err_drift)
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn static_preflight_errors_cli_flags_and_render_defense_in_depth()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = temp_dir("preflight_cli")?;

    let prot_file_dana = dir.join("prot_file.dana");
    fs::write(
        &prot_file_dana,
        "schema S {\n  id: Int [pii]\n}\n\
         source s = file(\"secret.csv\") as S\n\
         sink out = stdout from s.ok\n",
    )?;
    let prot_lock = dir.join("prot.lock");
    fs::write(
        &prot_lock,
        "database Store postgres\n\
         table \"t\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n\
         file \"secret.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n}\n",
    )?;
    let prot_pol = dir.join("prot.policy");
    fs::write(
        &prot_pol,
        "allow read file \"secret.csv\" [pii]\nallow read db Store \"t\" [pii]\n",
    )?;

    let mut no_root_cmd = Command::new(dana_bin());
    clean_dana_env(&mut no_root_cmd);
    let no_root = no_root_cmd
        .args(["dry-run", "--policy"])
        .arg(&prot_pol)
        .arg("--lock")
        .arg(&prot_lock)
        .arg(&prot_file_dana)
        .output()?;
    assert!(!no_root.status.success());
    assert!(String::from_utf8_lossy(&no_root.stderr).contains("--root"));

    let prot_pg_dana = dir.join("prot_pg.dana");
    fs::write(
        &prot_pg_dana,
        "schema S {\n  id: Int [pii]\n  key(.id)\n}\n\
         source s = db(Store, \"t\") as S\n\
         sink out = stdout from s\n",
    )?;
    let mut bad_uri_cmd = Command::new(dana_bin());
    clean_dana_env(&mut bad_uri_cmd);
    let bad_uri = bad_uri_cmd
        .args(["dry-run", "--policy"])
        .arg(&prot_pol)
        .arg("--lock")
        .arg(&prot_lock)
        .args(["--db", "Store=not-a-postgres-uri"])
        .arg(&prot_pg_dana)
        .output()?;
    assert!(!bad_uri.status.success());
    assert_ne!(
        String::from_utf8_lossy(&bad_uri.stdout),
        PROTECTED_DRY_RUN_ACK
    );

    let mut bad_flag_cmd = Command::new(dana_bin());
    clean_dana_env(&mut bad_flag_cmd);
    let bad_flag = bad_flag_cmd
        .args(["dry-run", "--parquet-compression", "zstd"])
        .arg(&prot_pg_dana)
        .output()?;
    assert!(!bad_flag.status.success());
    let bf_err = String::from_utf8_lossy(&bad_flag.stderr);
    assert!(bf_err.contains("dana dry-run"), "stderr={bf_err}");

    let mut no_args_cmd = Command::new(dana_bin());
    clean_dana_env(&mut no_args_cmd);
    let no_args = no_args_cmd.arg("dry-run").output()?;
    assert!(!no_args.status.success());
    let na_err = String::from_utf8_lossy(&no_args.stderr);
    assert!(na_err.contains("usage: dana dry-run"), "stderr={na_err}");
    assert!(!na_err.contains("--allow-export"), "stderr={na_err}");

    let cfg_export = RunConfig {
        file: prot_pg_dana.clone(),
        policy: Policy::default(),
        lock: None,
        root: None,
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Zstd,
    };
    assert!(dry_run_with_config(&cfg_export).is_err());

    let pii_col_upsert = Sink {
        name: "up".to_owned(),
        ty: SinkTy(
            Destination::DbUpsert("Store".to_owned(), "t".to_owned(), vec!["id".to_owned()]),
            TableTy {
                fields: vec![
                    Field {
                        name: "id".to_owned(),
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
                        name: "sec".to_owned(),
                        ty: ScalarTy {
                            base: Base::Int,
                            nullable: false,
                        },
                        label: Label {
                            tags: vec!["pii".to_owned()],
                            trust: Trust::Trusted,
                        },
                        grain: ColGrain {
                            risk: Risk::Current,
                            origins: vec![],
                        },
                        generation: Gen::Raw,
                    },
                ],
                membership: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                order: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
                grain: Grain {
                    keys: vec![],
                    singleton: false,
                },
                outcome: Label {
                    tags: vec![],
                    trust: Trust::Trusted,
                },
            },
            vec!["pii".to_owned()],
        ),
        plan: 0,
    };
    let rendered = render_sink_preview(
        &pii_col_upsert,
        &[vec![
            Value(ScalarTy::required(Base::Int), Payload::Int(1)),
            Value(ScalarTy::required(Base::Int), Payload::Int(99)),
        ]],
        &Vec::new(),
        Some(&DryRunUpsertDiff {
            inserts: 1,
            updates: 0,
            unchanged: 0,
        }),
    );
    assert!(
        rendered.contains("diff: [WITHHELD]\n"),
        "rendered={rendered}"
    );
    assert!(!rendered.contains("inserts="), "rendered={rendered}");
    assert!(rendered.contains("[REDACTED:pii]"), "rendered={rendered}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn public_preview_truncation_and_bidi_sanitization() -> Result<(), Box<dyn std::error::Error>> {
    let dir = temp_dir("truncation")?;
    let root = dir.join("root");
    fs::create_dir_all(&root)?;

    let mut csv = String::from("id,label\n");
    for i in 1..=65 {
        if i == 1 {
            csv.push_str("1,safe\u{202e}evil\n");
        } else {
            csv.push_str(&format!("{i},row_{i}\n"));
        }
    }
    fs::write(root.join("many.csv"), csv)?;

    let lock_path = dir.join("many.lock");
    fs::write(
        &lock_path,
        "file \"many.csv\" {\n  row []\n  order []\n  id: bigint []\n  label: text [trusted]\n}\n",
    )?;
    let pol_path = dir.join("many.policy");
    fs::write(&pol_path, "allow read file \"many.csv\" []\n")?;
    let src_path = dir.join("many.dana");
    fs::write(
        &src_path,
        "schema R {\n  id: Int\n  label: Text\n}\nsource s = file(\"many.csv\") as R\nsink out = stdout from s.ok\n",
    )?;

    let mut cmd = Command::new(dana_bin());
    clean_dana_env(&mut cmd);
    let out = cmd
        .args(["dry-run", "--root"])
        .arg(&root)
        .arg("--policy")
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg(&src_path)
        .output()?;
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let txt = String::from_utf8(out.stdout)?;
    assert!(txt.contains("rows: 65\n"), "txt={txt}");
    assert!(txt.contains("... (15 more rows omitted)\n"), "txt={txt}");
    assert!(!txt.contains('\u{202e}'), "raw bidi leaked in stdout");
    assert!(
        txt.contains("\\u{202e}"),
        "expected escaped bidi in txt={txt}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn dry_run_scrubs_cli_secrets_host_paths_and_hides_secret_decode_errors()
-> Result<(), Box<dyn std::error::Error>> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    let dir = temp_dir("dry_run_scrub")?;
    let root = dir.join("secret_host_root");
    fs::create_dir_all(&root)?;

    let file_secret = "DryRunCliSecretVal77QRS";
    let secret_path = dir.join("cli_hmac.key");
    fs::write(&secret_path, file_secret)?;
    #[cfg(unix)]
    fs::set_permissions(&secret_path, fs::Permissions::from_mode(0o600))?;

    let missing_file = format!("missing_{file_secret}.csv");
    let src_path = dir.join("missing.dana");
    let lock_path = dir.join("missing.lock");
    let pol_path = dir.join("missing.policy");
    fs::write(
        &src_path,
        format!(
            "schema S {{\n  id: Int [pii]\n  key(.id)\n}}\nsource s = file(\"{missing_file}\") as S\nsink out = stdout from s.ok\n"
        ),
    )?;
    fs::write(
        &lock_path,
        format!(
            "file \"{missing_file}\" {{\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}}\n"
        ),
    )?;
    fs::write(
        &pol_path,
        format!("allow read file \"{missing_file}\" [pii]\n"),
    )?;

    let mut cmd = Command::new(dana_bin());
    clean_dana_env(&mut cmd);
    let out = cmd
        .args(["dry-run", "--allow-preview", "--policy"])
        .arg(&pol_path)
        .arg("--lock")
        .arg(&lock_path)
        .arg("--root")
        .arg(&root)
        .arg("--secret-file")
        .arg(format!("hmac_key={}", secret_path.display()))
        .arg(&src_path)
        .output()?;
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains(file_secret), "secret leaked: {stderr}");
    assert!(
        !stderr.contains(&root.to_string_lossy().into_owned()),
        "host root leaked: {stderr}"
    );
    assert!(stderr.contains("[REDACTED:secret]"), "{stderr}");

    let pq_path = root.join("corrupt_sec.parquet");
    fs::write(&pq_path, b"NOT_PARQUET_PAYLOAD_DATA")?;
    let pq_src = dir.join("pq.dana");
    let pq_lock = dir.join("pq.lock");
    let pq_pol = dir.join("pq.policy");
    fs::write(
        &pq_src,
        "schema S {\n  sec: Text [secret]\n}\nsource s = file(\"corrupt_sec.parquet\") as S\nsink out = stdout from s.ok\n",
    )?;
    fs::write(
        &pq_lock,
        "file \"corrupt_sec.parquet\" {\n  row [secret]\n  order [secret]\n  sec: text [secret]\n}\n",
    )?;
    fs::write(
        &pq_pol,
        "allow read file \"corrupt_sec.parquet\" [secret]\n",
    )?;

    let mut pq_cmd = Command::new(dana_bin());
    clean_dana_env(&mut pq_cmd);
    let pq_out = pq_cmd
        .args(["dry-run", "--allow-preview", "--policy"])
        .arg(&pq_pol)
        .arg("--lock")
        .arg(&pq_lock)
        .arg("--root")
        .arg(&root)
        .arg(&pq_src)
        .output()?;
    assert!(!pq_out.status.success());
    let pq_err = String::from_utf8_lossy(&pq_out.stderr);
    assert!(pq_err.contains("dry-run failed [stage=exec"), "{pq_err}");
    assert!(pq_err.contains("code=host]"), "{pq_err}");
    assert!(!pq_err.contains("corrupt_sec.parquet"), "{pq_err}");
    assert!(!pq_err.contains("PAR1"), "{pq_err}");
    assert!(
        !pq_err.contains(&root.to_string_lossy().into_owned()),
        "{pq_err}"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
