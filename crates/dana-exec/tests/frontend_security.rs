#![forbid(unsafe_code)]

#[path = "frontend_security/release_and_integrity.rs"]
mod release_and_integrity;
#[path = "common/temp.rs"]
pub(crate) mod temp;

use dana_core::frontend::{
    CheckedUnit, Diagnostic, check_source, check_source_with_export, parse_source,
};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::hex;
use dana_exec::vm::fixtures::run_tests;

fn expect_err(
    src: &str,
    pol_src: &str,
    lock_src: Option<&str>,
    want_code: &str,
) -> Result<Diagnostic, String> {
    let pol = parse_policy(pol_src.as_bytes()).map_err(|e| e.to_string())?;
    let lock = match lock_src {
        Some(l) => Some(parse_lock(l.as_bytes()).map_err(|e| e.to_string())?),
        None => None,
    };
    match check_source(src.as_bytes(), &pol, lock.as_ref()) {
        Ok(_) => Err(format!(
            "expected {want_code}, but program checked cleanly:\n{src}"
        )),
        Err(d) => {
            assert_eq!(
                d.code,
                want_code,
                "expected {want_code}, got {} ({})",
                d.code,
                d.render(Some(src))
            );
            Ok(d)
        }
    }
}

fn expect_ok(src: &str, pol_src: &str, lock_src: Option<&str>) -> Result<CheckedUnit, String> {
    let pol = parse_policy(pol_src.as_bytes()).map_err(|e| e.to_string())?;
    let lock = match lock_src {
        Some(l) => Some(parse_lock(l.as_bytes()).map_err(|e| e.to_string())?),
        None => None,
    };
    check_source(src.as_bytes(), &pol, lock.as_ref())
        .map_err(|d| format!("expected success, got: {}", d.render(Some(src))))
}

#[test]
fn privacy_export_release_and_suppression_enforcement() -> Result<(), String> {
    let base_lock = "\
database Db postgres
table \"people\" {
  row [pii]
  order [pii]
  dept: text [trusted]
  id: bigint [pii, person_id]
  salary: bigint [pii]
  key(.id)
}
";
    let base_src = "\
schema Person {
  id: Int [pii]
  dept: Text
  salary: Int [pii]
  key(.id)
}
source people = db(Db, \"people\") as Person
pipeline out = people |> select(.dept)
sink report = file(\"out.parquet\", private: true, allows: [pii]) from out
";
    expect_err(
        base_src,
        "allow read db Db \"people\" [pii]\nallow write file \"out.parquet\" [pii]\n",
        Some(base_lock),
        "E0203",
    )?;
    let no_private = base_src.replace("private: true, ", "");
    expect_err(
        &no_private,
        "allow read db Db \"people\" [pii]\nallow write file \"out.parquet\" [pii]\nallow export file \"out.parquet\" [pii]\n",
        Some(base_lock),
        "E0201",
    )?;

    expect_err(
        "\
schema Row { x: Int [pii] }
source src = file(\"in.csv\") as Row
sink out = stdout from src.ok
",
        "allow read file \"in.csv\" []\n",
        Some("file \"in.csv\" {\n  row []\n  order []\n  x: bigint [pii]\n}\n"),
        "E0203",
    )?;

    let declass_src = "\
schema Row {
  id: Int [pii]
  key(.id)
}
source src = db(Db, \"people\") as Row
pipeline clean = src |> declassify(.id, reason: \"public id\")
sink out = stdout from clean
";
    let simple_lock = "\
database Db postgres
table \"people\" {
  row [pii]
  order []
  id: bigint [pii, person_id]
  key(.id)
}
";
    expect_err(
        declass_src,
        "forbid manual_declassify\nallow read db Db \"people\" [pii]\n",
        Some(simple_lock),
        "E0201",
    )?;
    expect_err(
        declass_src,
        "allow read db Db \"people\" [pii]\n",
        Some(simple_lock),
        "E0201",
    )?;
    expect_ok(
        declass_src,
        "allow read db Db \"people\" [pii]\nallow release \"4ebb1cd605544d8d8457ebc6754f38bad210242a6b7126301bf2c6541e7099ec\" sink out plan 1 \"public id\" [pii]\n",
        Some(simple_lock),
    )?;
    let blank_reason = declass_src.replace("public id", "   ");
    expect_err(
        &blank_reason,
        "allow read db Db \"people\" [pii]\n",
        Some(simple_lock),
        "E0201",
    )?;

    let release_src = "\
schema Person {
  id: Int [pii]
  salary: Int [pii]
  key(.id)
}
source people = db(Db, \"people\") as Person
pipeline agg = people
  |> derive(band: bucket(.salary, 1000))
  |> group_by(.band)
  |> summarize(avg_sal: mean(.salary))
  |> suppress_small_groups(min: 5, distinct_by: .id)
  |> shuffle
sink report = stdout from agg
";
    let bucket_lock = "\
database Db postgres
table \"people\" {
  row [pii]
  order []
  id: bigint [pii, person_id]
  salary: bigint [pii]
  key(.id)
}
";
    let pol_read_only = "allow read db Db \"people\" [pii]\n";
    let uncleared = expect_ok(release_src, pol_read_only, Some(bucket_lock))?;
    assert!(
        !uncleared.program.sinks[0].ty.1.fields[0]
            .label
            .tags
            .is_empty(),
        "without release approval, band must stay pii"
    );
    let digest_hex = hex(&uncleared.digest);

    expect_err(
        release_src,
        &format!(
            "{pol_read_only}allow release \"{digest_hex}\" sink report plan 3 \"suppression\" coarser [band] []\nallow release \"{digest_hex}\" sink report plan 4 \"shuffle\" [pii]\n"
        ),
        Some(bucket_lock),
        "E0201",
    )?;
    let cleared = expect_ok(
        release_src,
        &format!(
            "{pol_read_only}allow release \"{digest_hex}\" sink report plan 3 \"suppression\" coarser [band] [pii]\nallow release \"{digest_hex}\" sink report plan 4 \"shuffle\" [pii]\n"
        ),
        Some(bucket_lock),
    )?;
    let cleared_ty = &cleared.program.sinks[0].ty.1;
    assert!(cleared_ty.fields[0].label.tags.is_empty());
    assert!(cleared_ty.fields[1].label.tags.is_empty());
    assert!(cleared_ty.membership.tags.is_empty());
    assert!(cleared_ty.order.tags.is_empty());

    let non_blending = "\
schema Person {
  id: Int [pii]
  salary: Int [pii]
  key(.id)
}
source people = db(Db, \"people\") as Person
pipeline agg = people
  |> summarize(med: median(.salary))
  |> suppress_small_groups(min: 5, distinct_by: .id)
sink report = stdout from agg
";
    let med_digest = hex(&expect_ok(non_blending, pol_read_only, Some(bucket_lock))?.digest);
    let med_unit = expect_ok(
        non_blending,
        &format!(
            "{pol_read_only}allow release \"{med_digest}\" sink report plan 2 \"suppression\" [pii]\n"
        ),
        Some(bucket_lock),
    )?;
    assert!(
        !med_unit.program.sinks[0].ty.1.fields[0]
            .label
            .tags
            .is_empty()
    );

    let non_blending_cells = "\
schema Person {
  id: Int [pii]
  salary: Int [pii]
  key(.id)
}
source people = db(Db, \"people\") as Person
pipeline agg = people
  |> derive(band: bucket(.salary, 1000))
  |> group_by(.band)
  |> summarize(med: median(.salary))
  |> suppress_small_cells(min: 5, distinct_by: .id, columns: [.med])
sink report = stdout from agg
";
    let cells_digest =
        hex(&expect_ok(non_blending_cells, pol_read_only, Some(bucket_lock))?.digest);
    expect_err(
        non_blending_cells,
        &format!(
            "{pol_read_only}allow release \"{cells_digest}\" sink report plan 3 \"suppression\" [pii]\n"
        ),
        Some(bucket_lock),
        "E0201",
    )?;

    let fine_bucket = release_src.replace("bucket(.salary, 1000)", "bucket(.salary, 1)");
    let fine_digest = hex(&expect_ok(&fine_bucket, pol_read_only, Some(bucket_lock))?.digest);
    expect_err(
        &fine_bucket,
        &format!(
            "{pol_read_only}allow release \"{fine_digest}\" sink report plan 3 \"suppression\" coarser [band] [pii]\nallow release \"{fine_digest}\" sink report plan 4 \"shuffle\" [pii]\n"
        ),
        Some(bucket_lock),
        "E0201",
    )?;

    let low_min = release_src.replace("min: 5", "min: 4");
    expect_err(&low_min, pol_read_only, Some(bucket_lock), "E0201")?;

    let uncertified_id = release_src.replace("distinct_by: .id", "distinct_by: .salary");
    expect_err(&uncertified_id, pol_read_only, Some(bucket_lock), "E0201")?;

    let pseudo_src = "\
schema Row { id: Int [pii] }
source src = db(Db, \"people\") as Row
pipeline p = src |> pseudonymize(.id, key: secret(\"k\"), version: 1)
sink out = stdout from p
";
    expect_err(
        pseudo_src,
        "allow read db Db \"people\" [pii]\n",
        Some(simple_lock),
        "E0201",
    )?;
    let pseudo_with_test = format!(
        "{pseudo_src}\ntest \"short secret\" {{\n  fake_db(src, table {{\n    | id |\n    | --- |\n    | 1 |\n  }})\n  fake_secret(\"k\", \"short\")\n  assert table(p) == table {{\n    | id |\n    | --- |\n    | \"1-deadbeef\" |\n  }}\n}}\n"
    );
    let pol_pseudo = parse_policy(b"allow read db Db \"people\" [pii]\nallow secret \"k\"\n")
        .map_err(|e| e.to_string())?;
    let lock_pseudo = parse_lock(simple_lock.as_bytes()).map_err(|e| e.to_string())?;
    let short_err = run_tests(pseudo_with_test.as_bytes(), &pol_pseudo, Some(&lock_pseudo))
        .err()
        .ok_or("expected short secret failure")?;
    assert_eq!(short_err.code, "E0301");
    assert!(
        short_err.message.contains("at least 32 bytes"),
        "{}",
        short_err.message
    );
    Ok(())
}

#[test]
fn integrity_validation_csv_sanitization_and_doubles_checks() -> Result<(), String> {
    let lock_src = "\
file \"raw.csv\" {
  row []
  order []
  tok: text [untrusted]
}
";
    let csv_unsanitized = "\
schema Row { tok: Text }
source raw = file(\"raw.csv\") as Row
sink out = file(\"out.csv\") from raw.ok
";
    expect_err(
        csv_unsanitized,
        "allow read file \"raw.csv\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
        Some(lock_src),
        "E0202",
    )?;
    let csv_sanitized = csv_unsanitized.replace(
        "file(\"out.csv\")",
        "file(\"out.csv\", sanitize_formulas: true)",
    );
    expect_ok(
        &csv_sanitized,
        "allow read file \"raw.csv\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
        Some(lock_src),
    )?;

    let db_tok_lock = "\
database Db postgres
table \"tokens\" {
  row []
  order []
  id: bigint []
  tok: text [untrusted]
  key(.id)
}
";
    let discharge = "\
schema Row {
  id: Int
  tok: Text
  key(.id)
}
source raw = db(Db, \"tokens\") as Row
pipeline clean = raw |> derive(safe_tok: validate_token(.tok)) |> select(.safe_tok)
sink out = file(\"out.csv\") from clean
";
    expect_ok(
        discharge,
        "allow read db Db \"tokens\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
        Some(db_tok_lock),
    )?;

    let unvalidated = discharge.replace("validate_token(.tok)", ".tok.trim.lower");
    expect_err(
        &unvalidated,
        "allow read db Db \"tokens\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
        Some(db_tok_lock),
        "E0202",
    )?;

    let bad_ctrl_lock = "\
file \"raw.csv\" {
  row []
  order []
  label: text [trusted]
  n: bigint [untrusted]
}
";
    let bad_ctrl = "\
schema Row {
  label: Text
  n: Int
}
source raw = file(\"raw.csv\") as Row
pipeline side = raw.ok |> where(.n + 1 > 0)
pipeline safe_cols = raw.ok |> select(.label)
sink out = file(\"out.csv\") from safe_cols
";
    expect_err(
        bad_ctrl,
        "allow read file \"raw.csv\" []\nallow write file \"out.csv\" []\nallow export file \"out.csv\" []\n",
        Some(bad_ctrl_lock),
        "E0202",
    )?;

    Ok(())
}

#[test]
fn grain_e0205_expansion_non_additive_and_recovery() -> Result<(), String> {
    let lock_src = "\
database Db postgres
table \"orders\" {
  row []
  order []
  oid: bigint []
  uid: bigint []
  amt: bigint []
  avg_cost: numeric [non_additive]
  key(.oid)
}
table \"users\" {
  row []
  order []
  uid: bigint []
  dept: text [trusted]
  bonus: bigint []
  key(.uid)
}
";
    let pol_src = "allow read db Db \"orders\" []\nallow read db Db \"users\" []\n";

    let fanout = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
schema User {
  uid: Int
  dept: Text
  bonus: Int
  key(.uid)
}
source orders = db(Db, \"orders\") as Order
source users = db(Db, \"users\") as User
pipeline joined = users
  |> join_many(orders, on: .uid)
  |> group_by(.dept)
  |> summarize(total: sum(.bonus))
sink out = stdout from joined
";
    let d_fanout = expect_err(fanout, pol_src, Some(lock_src), "E0205")?;
    let full = d_fanout.render(Some(fanout));
    assert!(full.contains("join_many"), "{full}");
    assert!(full.contains("dedupe_by"), "{full}");

    let recovered = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
schema User {
  uid: Int
  dept: Text
  bonus: Int
  key(.uid)
}
source orders = db(Db, \"orders\") as Order
source users = db(Db, \"users\") as User
pipeline joined = users
  |> join_many(orders, on: .uid)
  |> dedupe_by(.uid)
  |> group_by(.dept)
  |> summarize(total: sum(.bonus))
sink out = stdout from joined
";
    expect_ok(recovered, pol_src, Some(lock_src))?;

    let avg_of_avg = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
source orders = db(Db, \"orders\") as Order
pipeline s1 = orders |> group_by(.uid) |> summarize(m: mean(.amt))
pipeline s2 = s1 |> summarize(overall: mean(.m))
sink out = stdout from s2
";
    expect_err(avg_of_avg, pol_src, Some(lock_src), "E0205")?;

    let lock_na = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
source orders = db(Db, \"orders\") as Order
pipeline s = orders |> group_by(.uid) |> summarize(m: sum(.avg_cost))
sink out = stdout from s
";
    expect_err(lock_na, pol_src, Some(lock_src), "E0205")?;

    let intra_row = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
source orders = db(Db, \"orders\") as Order
pipeline dbl = orders |> derive(x: .amt + .amt) |> group_by(.uid) |> summarize(t: sum(.x))
sink out = stdout from dbl
";
    expect_ok(intra_row, pol_src, Some(lock_src))?;

    let self_join_overlap = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
source orders = db(Db, \"orders\") as Order
pipeline rhs = orders |> select(.oid, .amt) |> rename(amt2: .amt)
pipeline joined = orders |> join_one(rhs, on: .oid) |> derive(x: .amt + .amt2) |> summarize(t: sum(.x))
sink out = stdout from joined
";
    expect_err(self_join_overlap, pol_src, Some(lock_src), "E0205")?;

    let bad_upsert = "\
schema Order {
  oid: Int
  uid: Int
  amt: Int
  avg_cost: Decimal
  key(.oid)
}
source orders = db(Db, \"orders\") as Order
sink up = db_upsert(Db, \"orders\", key: .uid) from orders
";
    expect_err(
        bad_upsert,
        &format!("{pol_src}allow write db Db \"orders\" []\nallow export db Db \"orders\" []\n"),
        Some(lock_src),
        "E0204",
    )?;
    Ok(())
}

#[test]
fn resolver_types_literals_and_protected_test_diagnostics() -> Result<(), String> {
    let pol = parse_policy(b"").map_err(|e| e.to_string())?;

    let unused_cycle = "\
fn a(x: Int) -> Int { b(x) }
fn b(x: Int) -> Int { a(x) }
test \"ok\" { assert 1 == 1 }
";
    expect_err(unused_cycle, "", None, "E0101")?;

    let dup_title = "\
test \"same\" { assert true }
test \"same\" { assert true }
";
    expect_err(dup_title, "", None, "E0101")?;

    let ambig_none = "test \"x\" { assert none == none }\n";
    expect_err(ambig_none, "", None, "E0102")?;

    let bad_mix = "test \"x\" { assert 1 + 1.0 == 2.0 }\n";
    expect_err(bad_mix, "", None, "E0102")?;

    let nested_opt = "fn f(x: Int??) -> Int { 1 }\n";
    assert!(parse_source(nested_opt.as_bytes()).is_err());

    let min_i64_ok = "test \"bounds\" { assert -9223372036854775808 < 0 }\n";
    assert!(run_tests(min_i64_ok.as_bytes(), &pol, None).is_ok());

    let overflow_pos = "test \"bounds\" { assert 9223372036854775808 > 0 }\n";
    expect_err(overflow_pos, "", None, "E0102")?;

    let paren_min = "test \"bounds\" { assert -(9223372036854775808) < 0 }\n";
    expect_err(paren_min, "", None, "E0102")?;

    let protected_fail = "\
schema Secret {
  id: Int [pii]
  email: Text [pii]
}
source src = file(\"s.csv\") as Secret
pipeline view = src.ok |> select(.email)
test \"leaks withheld\" {
  fake_file(src, table {
    | id | email |
    | --- | --- |
    | 1 | \"alice_secret_address@example.org\" |
  })
  assert table(view) == table {
    | email |
    | --- |
    | \"different@example.org\" |
  }
}
";
    let s_pol = parse_policy(b"allow read file \"s.csv\" [pii]\n").map_err(|e| e.to_string())?;
    let s_lock = parse_lock(
        b"file \"s.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  email: text [pii]\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let err = run_tests(protected_fail.as_bytes(), &s_pol, Some(&s_lock))
        .err()
        .ok_or("expected protected test failure")?;
    let rendered = err.render(Some(protected_fail));
    assert!(rendered.contains("E0301"), "{rendered}");
    assert!(
        rendered.contains("alice_secret_address@example.org"),
        "{rendered}"
    );
    assert!(rendered.contains("different@example.org"), "{rendered}");
    Ok(())
}

#[test]
fn checked_unit_context_is_fail_closed_for_export() -> Result<(), Box<dyn std::error::Error>> {
    let lock = parse_lock(b"file \"s.csv\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n}\n")
        .map_err(|e| e.to_string())?;
    let pol = parse_policy(
        b"allow read file \"s.csv\" [pii]\nallow write file \"out.parquet\" [pii]\nallow export file \"out.parquet\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let src = "\
schema Row { id: Int [pii] }
source s = file(\"s.csv\") as Row
pipeline p = s.ok
sink out = file(\"out.parquet\", private: true, allows: [pii]) from p
";
    let unit = check_source(src.as_bytes(), &pol, Some(&lock)).map_err(|d| d.render(Some(src)))?;
    assert!(!unit.context.export_enabled);
    assert_eq!(
        dana_core::ir::check::check(&unit.program, Some(&unit.context)),
        Err(dana_core::ir::Code::Denied)
    );

    let denied = check_source_with_export(src.as_bytes(), &pol, Some(&lock), false)
        .err()
        .ok_or("expected export_enabled=false to reject protected file sink")?;
    assert_eq!(denied.code, "E0203");
    assert!(
        denied.message.contains("export denied"),
        "{}",
        denied.message
    );
    assert!(
        denied.message.contains("--allow-export"),
        "{}",
        denied.message
    );

    let allowed = check_source_with_export(src.as_bytes(), &pol, Some(&lock), true)
        .map_err(|d| d.render(Some(src)))?;
    assert!(allowed.context.export_enabled);
    assert_eq!(
        dana_core::ir::check::check(&allowed.program, Some(&allowed.context)),
        Ok(())
    );
    Ok(())
}

#[test]
fn multi_job_row_and_order_trust_floors_block_laundering() -> Result<(), Box<dyn std::error::Error>>
{
    let pol = "allow read db App \"src\" []\nallow read db App \"stage\" []\nallow write db App \"stage\" []\nallow write db App \"trusted_dst\" []\nallow read file \"stage.parquet\" []\nallow write file \"stage.parquet\" []\nallow write file \"report.csv\" []\n";
    let make_lock = |floor: &str| {
        format!(
            "database App sqlite\ntable \"src\" {{\n  row []\n  order []\n  id: bigint []\n  note: text [untrusted]\n  key(.id)\n}}\ntable \"stage\" {{\n  row [{floor}]\n  order [{floor}]\n  id: bigint []\n  key(.id)\n}}\ntable \"trusted_dst\" {{\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}}\nfile \"stage.parquet\" {{\n  row [{floor}]\n  order [{floor}]\n  id: bigint []\n  note: text [untrusted]\n}}\n"
        )
    };
    let trusted_lock = make_lock("");
    let untrusted_lock = make_lock("untrusted");
    let src_hdr = "schema Src {\n  id: Int\n  note: Text [untrusted]\n  key(.id)\n}\nsource s = db(App, \"src\") as Src\n";
    let db_filter = format!(
        "{src_hdr}pipeline p = s |> where(.note != \"\") |> select(.id)\nsink out = db_upsert(App, \"stage\", key: .id) from p\n"
    );
    let db_sort = format!(
        "{src_hdr}pipeline p = s |> sort(asc(.note)) |> select(.id)\nsink out = db_upsert(App, \"stage\", key: .id) from p\n"
    );
    let file_partial = format!(
        "{src_hdr}pipeline p = s |> where(.note != \"\")\nsink out = file(\"stage.parquet\") from p\n"
    );
    let trusted_proj = format!(
        "{src_hdr}pipeline p = s |> select(.id)\nsink out = db_upsert(App, \"stage\", key: .id) from p\n"
    );
    expect_err(&db_filter, pol, Some(&trusted_lock), "E0203")?;
    expect_err(&db_sort, pol, Some(&trusted_lock), "E0203")?;
    expect_err(&file_partial, pol, Some(&trusted_lock), "E0203")?;

    let pol_p = parse_policy(pol.as_bytes()).map_err(|e| e.to_string())?;
    let t_lock = parse_lock(trusted_lock.as_bytes()).map_err(|e| e.to_string())?;
    let u_lock = parse_lock(untrusted_lock.as_bytes()).map_err(|e| e.to_string())?;
    check_source(trusted_proj.as_bytes(), &pol_p, Some(&t_lock))
        .map_err(|d| d.render(Some(&trusted_proj)))?;
    check_source(db_filter.as_bytes(), &pol_p, Some(&u_lock))
        .map_err(|d| d.render(Some(&db_filter)))?;
    check_source(file_partial.as_bytes(), &pol_p, Some(&u_lock))
        .map_err(|d| d.render(Some(&file_partial)))?;

    let job2_csv = "schema Stage {\n  id: Int\n  key(.id)\n}\nsource st = db(App, \"stage\") as Stage\npipeline p = st |> derive(label: \"ok\")\nsink out = file(\"report.csv\") from p\n";
    expect_err(job2_csv, pol, Some(&untrusted_lock), "E0202")?;

    let job2_ignore = "schema StageId {\n  id: Int\n  key(.id)\n}\nsource st = file(\"stage.parquet\", extra_columns: ignore) as StageId\nsink out = db_upsert(App, \"trusted_dst\", key: .id) from st.ok\n";
    expect_err(job2_ignore, pol, Some(&untrusted_lock), "E0203")?;
    Ok(())
}
