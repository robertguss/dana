#![forbid(unsafe_code)]

use crate::temp::TempDir;
use dana_core::frontend::json::{self, Json};
use dana_core::frontend::{check_source, check_source_with_export};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{Code, check};
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::explain::{explain_source, explain_source_json};
use dana_exec::runtime::{DurabilityConfig, RunConfig, run_with_config};
use std::collections::BTreeMap;
use std::fs;

fn must_err<T, E>(res: Result<T, E>, msg: &str) -> Result<E, String> {
    match res {
        Ok(_) => Err(msg.to_owned()),
        Err(e) => Ok(e),
    }
}

fn extract_digest(msg: &str) -> Result<String, String> {
    msg.split_whitespace()
        .find(|tok| tok.len() == 64 && tok.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(str::to_owned)
        .ok_or_else(|| format!("no 64-hex digest found in: {msg}"))
}

#[test]
fn c1_cross_pipeline_and_dead_plan_release_never_unlocks_unrelated_sinks_or_stdout()
-> Result<(), String> {
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"a\" {\n  row []\n  order []\n  id: bigint []\n  val: bigint [pii]\n  key(.id)\n}\n\
          table \"b\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n\
          file \"pub_dst.csv\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;

    let src_two_files = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink out_a = file(\"out_a.csv\", allows: []) from pa
sink out_b = file(\"out_b.csv\", allows: []) from pb
";
    let base_pol = parse_policy(
        b"allow read db Store \"a\" [pii]\n\
          allow read db Store \"b\" []\n\
          allow write file \"out_a.csv\" [pii]\n\
          allow export file \"out_a.csv\" [pii]\n\
          allow write file \"out_b.csv\" [pii]\n\
          allow export file \"out_b.csv\" [pii]\n\
          allow write file \"pub_dst.csv\" [pii]\n\
          allow export file \"pub_dst.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let dig = extract_digest(
        &must_err(
            check_source(src_two_files.as_bytes(), &base_pol, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let approved_pol = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow write file \"out_a.csv\" [pii]\n\
             allow export file \"out_a.csv\" [pii]\n\
             allow write file \"out_b.csv\" [pii]\n\
             allow export file \"out_b.csv\" [pii]\n\
             allow write file \"pub_dst.csv\" [pii]\n\
             allow export file \"pub_dst.csv\" [pii]\n\
             allow release \"{dig}\" sink out_a plan 1 \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let err_pub_b = must_err(
        check_source(src_two_files.as_bytes(), &approved_pol, Some(&lock)),
        "Pipeline A approval must not unlock unrelated Pipeline B public file",
    )?;
    assert_eq!(err_pub_b.code, "E0201", "{}", err_pub_b.message);
    assert!(err_pub_b.message.contains("out_b"), "{}", err_pub_b.message);

    let src_locked_dst = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink out_a = file(\"out_a.csv\", allows: []) from pa
sink out_b = file(\"pub_dst.csv\", private: true, allows: [pii]) from pb
";
    let dig_lock = extract_digest(
        &must_err(
            check_source(src_locked_dst.as_bytes(), &base_pol, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let pol_lock = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow write file \"out_a.csv\" [pii]\n\
             allow export file \"out_a.csv\" [pii]\n\
             allow write file \"pub_dst.csv\" [pii]\n\
             allow export file \"pub_dst.csv\" [pii]\n\
             allow release \"{dig_lock}\" sink out_a plan 1 \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let err_lock_b = must_err(
        check_source(src_locked_dst.as_bytes(), &pol_lock, Some(&lock)),
        "unrelated Pipeline A approval must not clear destination floor on Pipeline B",
    )?;
    assert_eq!(err_lock_b.code, "E0203", "{}", err_lock_b.message);
    assert!(
        err_lock_b.message.contains("pub_dst.csv"),
        "{}",
        err_lock_b.message
    );

    let src_stdout = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline pa = sa |> declassify(.val, reason: \"release_a\")
pipeline pb = sb
sink std_a = stdout from pa
sink std_b = stdout from pb
";
    let pol_std_base = parse_policy(
        b"allow read db Store \"a\" [pii]\n\
          allow read db Store \"b\" []\n",
    )
    .map_err(|e| e.to_string())?;
    let std_dig = extract_digest(
        &must_err(
            check_source(src_stdout.as_bytes(), &pol_std_base, Some(&lock)),
            "unapproved declassify must report digest",
        )?
        .message,
    )?;
    let pol_std = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow release \"{std_dig}\" sink std_a plan 1 \"release_a\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let exp_json = explain_source_json(src_stdout.as_bytes(), &pol_std, Some(&lock))?;
    let parsed_exp = json::parse(&exp_json)?;
    assert_eq!(
        parsed_exp
            .obj_get("residual_outcome")
            .and_then(|o| o.obj_get("stdout_visibility")),
        Some(&Json::String("partial".into())),
        "{exp_json}"
    );
    let Some(Json::Array(sinks)) = parsed_exp.obj_get("sinks") else {
        return Err("missing sinks".into());
    };
    assert_eq!(
        sinks[0].obj_get("stdout_visibility"),
        Some(&Json::String("visible".into()))
    );
    assert_eq!(
        sinks[1].obj_get("stdout_visibility"),
        Some(&Json::String("withheld".into()))
    );

    let dir = TempDir::new("c1_stdout").map_err(|e| e.to_string())?;
    let db_path = dir.join("store.sqlite");
    {
        let c = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )
        .map_err(|e| e.to_string())?;
        c.execute_batch(
            "CREATE TABLE a (id INTEGER PRIMARY KEY NOT NULL, val INTEGER NOT NULL);\
             CREATE TABLE b (id INTEGER PRIMARY KEY NOT NULL);\
             INSERT INTO a VALUES (1, 101);\
             INSERT INTO b VALUES (202);",
        )
        .map_err(|e| e.to_string())?;
    }
    let mut dbs = BTreeMap::new();
    dbs.insert("Store".to_owned(), db_path.to_string_lossy().into_owned());
    let std_file = dir.join("std.dana");
    fs::write(&std_file, src_stdout).map_err(|e| e.to_string())?;
    let ledger_dir = dir.join("c1_ledger");
    fs::create_dir_all(&ledger_dir).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    let ledger_path = ledger_dir.join("dana.ledger");
    let cfg = RunConfig {
        file: std_file,
        policy: pol_std,
        lock: Some(lock.clone()),
        root: Some(dir.path.clone()),
        db_bindings: dbs.clone(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger_path.clone()),
            ..DurabilityConfig::default()
        },
    };
    let out = run_with_config(&cfg)?;
    assert!(out.contains("101"), "released sink A missing: {out}");
    assert!(!out.contains("202"), "unrelated sink B leaked: {out}");

    let src_dead_stdout = "\
schema A {
  id: Int
  val: Int [pii]
  key(.id)
}
schema B {
  id: Int
  key(.id)
}
source sa = db(Store, \"a\") as A
source sb = db(Store, \"b\") as B
pipeline dead = sa |> declassify(.val, reason: \"release_dead\")
pipeline pb = sb
sink std_b = stdout from pb
test \"touches dead\" {
  fake_db(sa, table {
    | id | val |
    | --- | --- |
    | 1 | 101 |
  })
  assert table(dead) == table {
    | id | val |
    | --- | --- |
    | 1 | 101 |
  }
}
";
    let dead_dig = extract_digest(
        &must_err(
            check_source(src_dead_stdout.as_bytes(), &pol_std_base, Some(&lock)),
            "unapproved dead declassify must report digest",
        )?
        .message,
    )?;
    let pol_dead = parse_policy(
        format!(
            "allow read db Store \"a\" [pii]\n\
             allow read db Store \"b\" []\n\
             allow release \"{dead_dig}\" plan 2 \"release_dead\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let exp_dead = explain_source(src_dead_stdout.as_bytes(), &pol_dead, Some(&lock))?;
    assert!(exp_dead.contains("withheld"), "{exp_dead}");
    let dead_file = dir.join("dead.dana");
    fs::write(&dead_file, src_dead_stdout).map_err(|e| e.to_string())?;
    let dead_cfg = RunConfig {
        file: dead_file,
        policy: pol_dead,
        lock: Some(lock),
        root: Some(dir.path.clone()),
        db_bindings: dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: true,
        parquet_compression: ParquetCompression::Uncompressed,
        max_memory_bytes: None,
        durability: DurabilityConfig {
            ledger: Some(ledger_path),
            ..DurabilityConfig::default()
        },
    };
    let out_dead = run_with_config(&dead_cfg)?;
    assert_eq!(out_dead, "ok\n");
    Ok(())
}

#[test]
fn h1_regulated_stdout_requires_export_enabled_and_preserves_fail_closed_check_source()
-> Result<(), String> {
    let lock = parse_lock(
        b"file \"a.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n\
          file \"pub.csv\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let policy = parse_policy(
        b"allow read file \"a.csv\" [pii]\n\
          allow read file \"pub.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;

    let reg_src = "\
schema A {
  id: Int [pii]
  key(.id)
}
source sa = file(\"a.csv\") as A
sink out = stdout from sa.ok
";
    let err = must_err(
        check_source_with_export(reg_src.as_bytes(), &policy, Some(&lock), false),
        "regulated stdout with allow_export=false must fail",
    )?;
    assert_eq!(err.code, "E0203");
    assert!(err.message.contains("export denied"), "{}", err.message);

    let unit = check_source(reg_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(reg_src)))?;
    assert!(!unit.context.export_enabled);
    assert_eq!(
        check::check(&unit.program, Some(&unit.context)),
        Err(Code::Denied)
    );

    let pub_src = "\
schema P {
  id: Int
  key(.id)
}
source sp = file(\"pub.csv\") as P
sink out = stdout from sp.ok
";
    check_source_with_export(pub_src.as_bytes(), &policy, Some(&lock), false)
        .map_err(|d| d.render(Some(pub_src)))?;
    Ok(())
}

#[test]
fn h2_try_parse_nullable_preserves_untrusted_while_non_null_discharges() -> Result<(), String> {
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"raw\" {\n  row []\n  order []\n  id: bigint []\n  raw_req: text [untrusted]\n  raw_opt: text? [untrusted]\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let policy = parse_policy(
        b"allow read db Store \"raw\" []\n\
          allow write file \"out.csv\" []\n",
    )
    .map_err(|e| e.to_string())?;

    let req_ok_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_req)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", allows: []) from p
";
    check_source(req_ok_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(req_ok_src)))?;

    let opt_unsanitized_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_opt)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", allows: []) from p
";
    let err = must_err(
        check_source(opt_unsanitized_src.as_bytes(), &policy, Some(&lock)),
        "nullable Text? try_parse_int must not discharge Untrusted",
    )?;
    assert_eq!(err.code, "E0202", "{}", err.message);

    let opt_sanitized_src = "\
schema In {
  id: Int
  raw_req: Text [untrusted]
  raw_opt: Text? [untrusted]
  key(.id)
}
source s = db(Store, \"raw\") as In
pipeline p = s |> derive(n: try_parse_int(.raw_opt)) |> derive(cell: \"v=${.n ?? 0}\") |> select(.id, .cell)
sink out = file(\"out.csv\", sanitize_formulas: true, allows: []) from p
";
    check_source(opt_sanitized_src.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(opt_sanitized_src)))?;
    Ok(())
}

#[test]
fn slice2a_per_sink_release_targeting_and_shared_plan_anti_piggyback() -> Result<(), String> {
    let lock = parse_lock(
        b"database Store sqlite\n\
          table \"people\" {\n\
            row [pii]\n\
            order []\n\
            id: bigint [pii, person_id]\n\
            dept: text [trusted]\n\
            val: bigint [ferpa]\n\
            key(.id)\n\
          }\n",
    )
    .map_err(|e| e.to_string())?;

    let two_pipelines_src = "\
schema Person {
  id: Int [pii]
  dept: Text
  val: Int [ferpa]
  key(.id)
}
source people = db(Store, \"people\") as Person
pipeline pa = people
  |> group_by(.dept)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_groups(min: 5, distinct_by: .id)
pipeline pb = people
  |> group_by(.dept)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_groups(min: 5, distinct_by: .id)
sink out_a = stdout from pa
sink out_b = stdout from pb
";
    let read_pol = parse_policy(b"allow read db Store \"people\" [pii, ferpa]\n")
        .map_err(|e| e.to_string())?;
    let base_unit = check_source(two_pipelines_src.as_bytes(), &read_pol, Some(&lock))
        .map_err(|d| d.render(Some(two_pipelines_src)))?;
    let dig = dana_core::ir::hex(&base_unit.digest);
    let plan_a = base_unit.program.sinks[0].plan;
    let plan_b = base_unit.program.sinks[1].plan;
    assert_ne!(plan_a, plan_b);

    let target_a_pol = parse_policy(
        format!(
            "allow read db Store \"people\" [pii, ferpa]\n\
             allow release \"{dig}\" sink out_a plan {plan_a} \"suppression\" [pii, ferpa]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let checked_a = check_source(two_pipelines_src.as_bytes(), &target_a_pol, Some(&lock))
        .map_err(|d| d.render(Some(two_pipelines_src)))?;
    assert!(
        checked_a.program.sinks[0].ty.1.fields[1]
            .label
            .tags
            .is_empty(),
        "approved sink out_a must clear its suppression output"
    );
    assert!(
        !checked_a.program.sinks[1].ty.1.fields[1]
            .label
            .tags
            .is_empty(),
        "unapproved sink out_b must stay protected even with identical reason"
    );

    let shared_src = "\
schema Person {
  id: Int [pii]
  dept: Text
  val: Int [ferpa]
  key(.id)
}
source people = db(Store, \"people\") as Person
pipeline shared = people
  |> group_by(.dept)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_groups(min: 5, distinct_by: .id)
sink out_a = stdout from shared
sink out_b = stdout from shared
";
    let shared_base = check_source(shared_src.as_bytes(), &read_pol, Some(&lock))
        .map_err(|d| d.render(Some(shared_src)))?;
    let shared_dig = dana_core::ir::hex(&shared_base.digest);
    let shared_plan = shared_base.program.sinks[0].plan;

    let half_pol = parse_policy(
        format!(
            "allow read db Store \"people\" [pii, ferpa]\n\
             allow release \"{shared_dig}\" sink out_a plan {shared_plan} \"suppression\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let err_half = must_err(
        check_source(shared_src.as_bytes(), &half_pol, Some(&lock)),
        "partial sink approval on shared release plan must fail closed",
    )?;
    assert_eq!(err_half.code, "E0201", "{}", err_half.message);
    assert!(err_half.message.contains("out_b"), "{}", err_half.message);

    let unattached_pol = parse_policy(
        format!(
            "allow read db Store \"people\" [pii, ferpa]\n\
             allow release \"{shared_dig}\" plan {shared_plan} \"suppression\" [pii]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let err_unattached = must_err(
        check_source(shared_src.as_bytes(), &unattached_pol, Some(&lock)),
        "unattached plan approval on sink-reachable node must fail closed",
    )?;
    assert_eq!(err_unattached.code, "E0201", "{}", err_unattached.message);

    let conflict_pol = parse_policy(
        format!(
            "allow read db Store \"people\" [pii, ferpa]\n\
             allow release \"{shared_dig}\" sink out_a plan {shared_plan} \"suppression\" [pii]\n\
             allow release \"{shared_dig}\" sink out_b plan {shared_plan} \"suppression\" [ferpa]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let err_conflict = must_err(
        check_source(shared_src.as_bytes(), &conflict_pol, Some(&lock)),
        "mismatched grants on shared release plan must fail closed",
    )?;
    assert_eq!(err_conflict.code, "E0201", "{}", err_conflict.message);

    let full_shared_pol = parse_policy(
        format!(
            "allow read db Store \"people\" [pii, ferpa]\n\
             allow release \"{shared_dig}\" sink out_a plan {shared_plan} \"suppression\" [pii, ferpa]\n\
             allow release \"{shared_dig}\" sink out_b plan {shared_plan} \"suppression\" [pii, ferpa]\n"
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    let checked_shared = check_source(shared_src.as_bytes(), &full_shared_pol, Some(&lock))
        .map_err(|d| d.render(Some(shared_src)))?;
    assert!(
        checked_shared.program.sinks[0].ty.1.fields[1]
            .label
            .tags
            .is_empty()
    );
    assert!(
        checked_shared.program.sinks[1].ty.1.fields[1]
            .label
            .tags
            .is_empty()
    );

    let exp_json = explain_source_json(shared_src.as_bytes(), &full_shared_pol, Some(&lock))?;
    let parsed = json::parse(&exp_json)?;
    let Some(Json::Array(releases)) = parsed.obj_get("releases") else {
        return Err("expected releases array in explain json".into());
    };
    assert_eq!(releases.len(), 1);
    assert_eq!(
        releases[0].obj_get("sinks"),
        Some(&Json::Array(vec![
            Json::String("out_a".into()),
            Json::String("out_b".into()),
        ]))
    );
    Ok(())
}
