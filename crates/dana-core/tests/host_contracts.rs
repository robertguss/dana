#![forbid(unsafe_code)]

mod common;
use common::repo_root;
use dana_core::host::{
    lock::{DbEngine, NativeType, parse_lock},
    policy::{BudgetTarget, Policy, ReleaseKey, ReleaseTarget, intersect_policies, parse_policy},
};
use dana_core::ir::{Base, Target, Trust};
use std::collections::BTreeSet;
use std::fs;

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn example_policy_and_lock_parse_accurately() -> Result<(), String> {
    let root = repo_root();
    let pol_bytes = fs::read(root.join("examples/dana.policy")).map_err(|e| e.to_string())?;
    let pol = parse_policy(&pol_bytes).map_err(|e| e.to_string())?;
    assert_eq!(pol.min_group_size, 5);
    assert!(pol.forbid_manual_declassify);
    assert_eq!(
        pol.read.get(&Target::File("expenses.csv".into())),
        Some(&BTreeSet::new())
    );
    assert_eq!(
        pol.read
            .get(&Target::Db("Seminary".into(), "students".into())),
        Some(&set(&["pii", "ferpa"]))
    );
    assert_eq!(
        pol.write
            .get(&Target::File("reports/enrollment.parquet".into())),
        Some(&set(&["pii", "ferpa"]))
    );
    assert_eq!(
        pol.export
            .get(&Target::Db("Seminary".into(), "students".into())),
        Some(&set(&["pii", "ferpa"]))
    );
    assert_eq!(
        pol.read
            .get(&Target::File("staging/registrar_students.jsonl".into())),
        Some(&set(&["pii", "ferpa"]))
    );

    let lock_bytes = fs::read(root.join("examples/schema.lock")).map_err(|e| e.to_string())?;
    let lock = parse_lock(&lock_bytes).map_err(|e| e.to_string())?;

    let db = lock
        .databases
        .get("Seminary")
        .ok_or("missing Seminary database")?;
    assert_eq!(db.engine, DbEngine::Postgres);

    let students = lock
        .lookup_db("Seminary", "students")
        .ok_or("missing students table")?;
    assert_eq!(students.row, vec!["ferpa", "pii"]);
    assert_eq!(students.row_trust, Trust::Untrusted);
    assert_eq!(students.order, vec!["ferpa", "pii"]);
    assert_eq!(students.order_trust, Trust::Untrusted);
    assert_eq!(students.keys, vec![vec!["student_id"]]);
    let sid = students.col("student_id").ok_or("missing student_id")?;
    assert_eq!(sid.native_type, NativeType::Bigint);
    assert_eq!(sid.base, Base::Int);
    assert!(!sid.nullable);
    assert!(sid.person_id);
    assert_eq!(sid.effective_trust(), Trust::Trusted);
    let email = students.col("email").ok_or("missing email")?;
    assert_eq!(email.base, Base::Text);
    assert_eq!(email.effective_trust(), Trust::Untrusted);

    let expenses = lock
        .lookup_file("expenses.csv")
        .ok_or("missing expenses.csv")?;
    let cat = expenses.col("Category").ok_or("missing Category")?;
    assert_eq!(cat.effective_trust(), Trust::Trusted);
    let amt = expenses.col("Amount").ok_or("missing Amount")?;
    assert_eq!(amt.base, Base::Decimal);
    assert_eq!(amt.effective_trust(), Trust::Trusted);

    let api = lock
        .lookup_file("staging/registrar_students.jsonl")
        .ok_or("missing staged registrar entry")?;
    assert_eq!(api.keys, vec![vec!["student_id"]]);
    Ok(())
}

#[test]
fn policy_intersection_enforces_denials_and_minimum_thresholds() -> Result<(), String> {
    let p1 = parse_policy(
        b"\
min_group_size 3
allow read file \"a.csv\" [pii, ferpa]
allow write file \"out.parquet\" [pii, ferpa]
allow export file \"out.parquet\" [pii, ferpa]
allow secret \"hmac_key\"
allow secret \"other_key\"
allow release \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" sink report plan 4 \"ops\" coarser [dept, term] [pii, ferpa]
",
    )
    .map_err(|e| e.to_string())?;

    let p2 = parse_policy(
        b"\
min_group_size 8
forbid manual_declassify
allow read file \"a.csv\" [pii]
allow write file \"out.parquet\" [pii, health]
allow secret \"hmac_key\"
allow release \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" sink report plan 4 \"ops\" coarser [term] [ferpa]
",
    )
    .map_err(|e| e.to_string())?;

    let merged = intersect_policies(&[p1, p2]);
    assert_eq!(merged.min_group_size, 8);
    assert!(merged.forbid_manual_declassify);
    assert_eq!(
        merged.read.get(&Target::File("a.csv".into())),
        Some(&set(&["pii"]))
    );
    assert_eq!(
        merged.write.get(&Target::File("out.parquet".into())),
        Some(&set(&["pii"]))
    );
    assert!(
        !merged
            .export
            .contains_key(&Target::File("out.parquet".into()))
    );
    assert_eq!(merged.secrets, set(&["hmac_key"]));
    let rel = merged
        .releases
        .get(&ReleaseKey {
            digest: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
            target: ReleaseTarget::SinkPlan {
                sink: "report".into(),
                plan: 4,
            },
            reason: "ops".into(),
        })
        .ok_or("expected merged release")?;
    assert_eq!(rel.coarser, set(&["term"]));
    assert_eq!(rel.tags, set(&["ferpa"]));

    assert_eq!(intersect_policies(&[]), Policy::default());

    let pa = parse_policy(
        b"allow release \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\" sink report plan 2 \"suppression\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let pb = parse_policy(
        b"allow release \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\" sink report plan 2 \"suppression\" [ferpa]\n",
    )
    .map_err(|e| e.to_string())?;
    let disjoint = intersect_policies(&[pa, pb]);
    assert!(disjoint.releases.is_empty());
    Ok(())
}

#[test]
fn policy_parser_rejects_malformed_and_duplicate_directives() {
    let digest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let dup_rel = format!(
        "allow release \"{digest}\" sink out plan 1 \"audit\" [pii]\nallow release \"{digest}\" sink out plan 1 \"audit\" [ferpa]\n"
    );
    let untargeted_rel = format!("allow release \"{digest}\" \"audit\" [pii]\n");
    let cases: &[&[u8]] = &[
        b"min_group_size 0\n",
        b"min_group_size 5\nmin_group_size 6\n",
        b"forbid manual_declassify\nforbid manual_declassify\n",
        b"allow read file \"a.csv\" []\nallow read file \"a.csv\" [pii]\n",
        b"allow read file \"../secret.csv\" []\n",
        b"allow read file \"/etc/passwd\" []\n",
        b"allow read file \"a/./b.csv\" []\n",
        b"allow read file \"a.csv\" [untrusted]\n",
        b"allow secret \"k\"\nallow secret \"k\"\n",
        b"allow release \"short\" sink out plan 1 \"why\" []\n",
        dup_rel.as_bytes(),
        untargeted_rel.as_bytes(),
        b"allow write stdout []\n",
        b"allow https \"example.org\" \"/items\" none []\n",
        b"\xef\xbb\xbfmin_group_size 5\n",
        b"allow read file \"raw.exe\" []\n",
        b"allow read file \"report.CSV\" []\n",
        b"allow read file \"evil\\nname.csv\" []\n",
        b"allow secret \"bad\\nkey\"\n",
    ];
    for case in cases {
        assert!(
            parse_policy(case).is_err(),
            "expected policy error for {:?}",
            String::from_utf8_lossy(case)
        );
    }
}

#[test]
fn lock_parser_rejects_unsorted_ambiguous_and_unsafe_locks() -> Result<(), String> {
    let cases: &[&[u8]] = &[
        b"database B postgres\ntable \"a\" {\n  row []\n  order []\n  id: bigint []\n}\ndatabase A postgres\ntable \"a\" {\n  row []\n  order []\n  id: bigint []\n}\n",
        b"database A postgres\ntable \"b\" {\n  row []\n  order []\n  id: bigint []\n}\ntable \"a\" {\n  row []\n  order []\n  id: bigint []\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  id: bigint []\n}\ndatabase A postgres\ntable \"a\" {\n  row []\n  order []\n  id: bigint []\n}\n",
        b"file \"b.csv\" {\n  row []\n  order []\n  id: bigint []\n}\nfile \"a.csv\" {\n  row []\n  order []\n  id: bigint []\n}\n",
        b"file \"a.csv\" {\n  row [zeta, alpha]\n  order []\n  id: bigint []\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  id: text [trusted, pii]\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  id: text [trusted, untrusted]\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  id: bigint ? [person_id]\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: bigint []\n  b: bigint []\n  key(.b, .a)\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: bigint []\n  key(.missing)\n}\n",
        b"file \"../escape.csv\" {\n  row []\n  order []\n  a: bigint []\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  a: varchar []\n}\n",
        b"file \"raw.exe\" {\n  row []\n  order []\n  a: bigint []\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: blob []\n}\n",
        b"database A sqlite\ntable \"t\" {\n  row []\n  order []\n  a: bytea []\n}\n",
        b"database A sqlite\ntable \"t\" {\n  row []\n  order []\n  a: uuid []\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  a: uuid []\n}\n",
        b"database A sqlite\ntable \"t\" {\n  row []\n  order []\n  a: timestamp []\n}\n",
        b"file \"a.csv\" {\n  row []\n  order []\n  a: timestamp(6) []\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: uuid(16) []\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: timestamp(7) []\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: timestamp(-0) []\n}\n",
        b"database A postgres\ntable \"t\" {\n  row []\n  order []\n  a: timestamp(00) []\n}\n",
    ];
    for case in cases {
        assert!(
            parse_lock(case).is_err(),
            "expected lock error for {:?}",
            String::from_utf8_lossy(case)
        );
    }

    let ok_lock = b"\
database Alpha sqlite
table \"t\" {
  row [ferpa, pii]
  order [ferpa]
  id: integer [pii, person_id]
  amt: numeric [ferpa, non_additive]
  ratio: double []
  when: timestamptz []
  span: duration_us ? []
  raw: blob []
  key(.id)
}
";
    let parsed = parse_lock(ok_lock).map_err(|e| e.to_string())?;
    assert_eq!(
        parsed
            .lookup_db("Alpha", "t")
            .and_then(|t| t.col("id"))
            .map(|c| c.native_type),
        Some(NativeType::Integer)
    );

    let quoted_col_lock = b"\
file \"payroll.csv\" {
  row []
  order []
  \"Employee ID\": bigint [pii, person_id]
  \"Gross Pay\": numeric ? [financial]
  key(.\"Employee ID\")
}
";
    let qp = parse_lock(quoted_col_lock).map_err(|e| e.to_string())?;
    let pay = qp.lookup_file("payroll.csv").ok_or("missing payroll.csv")?;
    assert_eq!(pay.keys, vec![vec!["Employee ID"]]);
    assert_eq!(
        pay.col("Gross Pay").map(|c| (c.base, c.nullable)),
        Some((Base::Decimal, true))
    );

    let pg_lock_bytes = b"\
database Pg postgres
table \"events\" {
  row []
  order []
  event_id: uuid [trusted]
  created_at: timestamp []
  updated_at: timestamp(6) []
  coarse_at: timestamp(3) ? []
  key(.event_id)
}
";
    let pg_lock = parse_lock(pg_lock_bytes).map_err(|e| e.to_string())?;
    let formatted = dana_core::host::lock_fmt::format_lock(&pg_lock);
    assert_eq!(
        parse_lock(formatted.as_bytes()).map_err(|e| e.to_string())?,
        pg_lock
    );
    let ev = pg_lock
        .lookup_db("Pg", "events")
        .ok_or("missing events table")?;
    let eid = ev.col("event_id").ok_or("missing event_id")?;
    assert_eq!(eid.native_type, NativeType::Uuid);
    assert_eq!(eid.base, Base::Text);
    assert!(eid.native_type.narrows_postgres_write());
    let created = ev.col("created_at").ok_or("missing created_at")?;
    assert_eq!(created.native_type, NativeType::Timestamp);
    assert_eq!(created.base, Base::Timestamp);
    assert!(!created.native_type.narrows_postgres_write());
    let updated = ev.col("updated_at").ok_or("missing updated_at")?;
    assert_eq!(updated.native_type, NativeType::TimestampSized(6));
    assert!(!updated.native_type.narrows_postgres_write());
    let coarse = ev.col("coarse_at").ok_or("missing coarse_at")?;
    assert_eq!(coarse.native_type, NativeType::TimestampSized(3));
    assert!(coarse.native_type.narrows_postgres_write());

    let untrusted_floor = b"\
file \"stage.parquet\" {
  row [ferpa, pii, untrusted]
  order [untrusted]
  id: bigint []
}
";
    let uf = parse_lock(untrusted_floor).map_err(|e| e.to_string())?;
    let uf_fmt = dana_core::host::lock_fmt::format_lock(&uf);
    assert_eq!(uf_fmt.as_bytes(), untrusted_floor);
    let stage = uf.lookup_file("stage.parquet").ok_or("missing stage")?;
    assert_eq!(stage.row, vec!["ferpa", "pii"]);
    assert_eq!(stage.row_trust, Trust::Untrusted);
    assert!(stage.order.is_empty());
    assert_eq!(stage.order_trust, Trust::Untrusted);

    for bad_floor in [
        b"file \"x.csv\" {\n  row [trusted]\n  order []\n  id: bigint []\n}\n".as_slice(),
        b"file \"x.csv\" {\n  row [untrusted, pii]\n  order []\n  id: bigint []\n}\n".as_slice(),
        b"file \"x.csv\" {\n  row [untrusted, untrusted]\n  order []\n  id: bigint []\n}\n"
            .as_slice(),
        b"file \"x.csv\" {\n  row []\n  order [person_id]\n  id: bigint []\n}\n".as_slice(),
    ] {
        assert!(parse_lock(bad_floor).is_err());
    }
    Ok(())
}

#[test]
fn persisted_file_and_secondary_key_soundness_rejects_laundering() -> Result<(), String> {
    let pol = parse_policy(
        b"
allow read file \"in.csv\" [secret]
allow write file \"stage.parquet\" [secret]
allow export file \"stage.parquet\" [secret]
allow write file \"stage_ok.parquet\" [secret]
allow export file \"stage_ok.parquet\" [secret]
allow read file \"stage.csv\" [secret]
allow write file \"pub.csv\" []
allow write file \"pub_text.csv\" []
allow write file \"pub_stage.parquet\" []
allow write file \"pub_stage_u.parquet\" []
allow read db Store \"src\" []
allow write db Store \"dst_trusted\" []
allow write db Store \"dst_untrusted\" []
allow read db Store \"src_int\" []
allow write db Store \"dst_sec_row\" [secret]
allow export db Store \"dst_sec_row\" [secret]
allow write db Store \"dst_sec_row_order_pub\" [secret]
allow export db Store \"dst_sec_row_order_pub\" [secret]
allow write db Store \"dst_untrusted_row\" []
allow write db Store \"dst_sec_col\" [secret]
allow export db Store \"dst_sec_col\" [secret]
allow write file \"copy_pub.csv\" []
",
    )
    .map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"
database Store sqlite
table \"dst_sec_col\" {
  row []
  order []
  id: bigint []
  note: bigint [secret]
  key(.id)
  key(.note)
}
table \"dst_sec_row\" {
  row [secret]
  order [secret]
  id: bigint []
  note: bigint []
  key(.id)
  key(.note)
}
table \"dst_sec_row_order_pub\" {
  row [secret]
  order []
  id: bigint []
  note: bigint []
  key(.id)
  key(.note)
}
table \"dst_trusted\" {
  row []
  order []
  id: bigint []
  note: text [untrusted]
  key(.id)
  key(.note)
}
table \"dst_untrusted\" {
  row [untrusted]
  order [untrusted]
  id: bigint []
  note: text [untrusted]
  key(.id)
  key(.note)
}
table \"dst_untrusted_row\" {
  row [untrusted]
  order [untrusted]
  id: bigint []
  note: bigint []
  key(.id)
  key(.note)
}
table \"src\" {
  row []
  order []
  id: bigint []
  note: text [untrusted]
  key(.id)
}
table \"src_int\" {
  row []
  order []
  id: bigint []
  note: bigint []
  key(.id)
}
file \"in.csv\" {
  row [secret]
  order [secret]
  id: bigint []
  sec: bigint [secret]
}
file \"pub.csv\" {
  row []
  order []
  id: bigint []
}
file \"pub_stage.parquet\" {
  row []
  order []
  id: bigint []
}
file \"pub_stage_u.parquet\" {
  row [untrusted]
  order [untrusted]
  id: bigint []
}
file \"stage.csv\" {
  row []
  order []
  id: bigint []
  hidden: text [secret, untrusted]
}
file \"stage.parquet\" {
  row []
  order []
  id: bigint []
  sec: bigint [secret]
}
file \"stage_ok.parquet\" {
  row [secret]
  order [secret]
  id: bigint []
  sec: bigint [secret]
}
",
    )
    .map_err(|e| e.to_string())?;

    let launder_file = br#"
schema In { id: Int sec: Int [secret] }
source s = file("in.csv") as In
pipeline f = s.ok |> where(.sec == 1)
sink out = file("stage.parquet", private: true, allows: [secret]) from f
"#;
    let Err(err1) =
        dana_core::frontend::check_source_with_export(launder_file, &pol, Some(&lock), true)
    else {
        return Err("file sink must not inflate row floor from column tags".into());
    };
    assert_eq!(err1.code, "E0203");
    assert!(
        err1.message.contains("exceed locked file floor"),
        "expected locked-file floor diagnostic, got: {}",
        err1.message
    );

    let launder_file_ok = br#"
schema In { id: Int sec: Int [secret] }
source s = file("in.csv") as In
pipeline f = s.ok |> where(.sec == 1)
sink out = file("stage_ok.parquet", private: true, allows: [secret]) from f
"#;
    dana_core::frontend::check_source_with_export(launder_file_ok, &pol, Some(&lock), true)
        .map_err(|d| d.render(None))?;

    let ignore_extra = br#"
schema IdOnly { id: Int }
source s = file("stage.csv", extra_columns: ignore) as IdOnly
sink out = file("pub.csv") from s.ok
"#;
    let Err(err2) = dana_core::frontend::check_source(ignore_extra, &pol, Some(&lock)) else {
        return Err(
            "extra_columns: ignore must preserve unprojected file secret/trust floors".into(),
        );
    };
    assert!(matches!(err2.code, "E0201" | "E0202" | "E0203"));

    let ignore_check = br#"
schema IdOnly { id: Int }
source s = file("stage.csv", extra_columns: ignore) as IdOnly
sink out = stdout from s.ok
"#;
    let unit = dana_core::frontend::check_source(ignore_check, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;
    let src_ty = &unit.program.sources[0].ty.1;
    assert!(src_ty.membership.tags.iter().any(|t| t == "secret"));
    assert_eq!(src_ty.membership.trust, Trust::Untrusted);
    assert!(src_ty.order.tags.iter().any(|t| t == "secret"));
    assert_eq!(src_ty.order.trust, Trust::Untrusted);

    let sec_key_trusted = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
sink out = db_upsert(Store, "dst_trusted", key: .id, allows: []) from s
"#;
    let Err(err3) = dana_core::frontend::check_source(sec_key_trusted, &pol, Some(&lock)) else {
        return Err("secondary untrusted unique key must reject trusted DB row/order floor".into());
    };
    assert_eq!(err3.code, "E0203");

    let sec_key_untrusted = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
sink out = db_upsert(Store, "dst_untrusted", key: .id, allows: []) from s
"#;
    dana_core::frontend::check_source(sec_key_untrusted, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;

    let sec_key_sibling_trusted = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
pipeline ids = s |> select(.id)
sink up = db_upsert(Store, "dst_untrusted", key: .id, allows: []) from s
sink copy = file("pub_stage.parquet", private: false, allows: []) from ids
"#;
    let Err(err4) = dana_core::frontend::check_source(sec_key_sibling_trusted, &pol, Some(&lock))
    else {
        return Err("secondary untrusted unique key must taint sibling locked file sinks".into());
    };
    assert_eq!(err4.code, "E0203");
    assert!(
        err4.message.contains("trusted locked row floor"),
        "unexpected diagnostic: {}",
        err4.message
    );

    let sec_key_sibling_ok = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
pipeline ids = s |> select(.id)
sink up = db_upsert(Store, "dst_untrusted", key: .id, allows: []) from s
sink copy = file("pub_stage_u.parquet", private: false, allows: []) from ids
"#;
    dana_core::frontend::check_source(sec_key_sibling_ok, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;

    let sec_key_sibling_csv = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink up = db_upsert(Store, "dst_untrusted", key: .id, allows: []) from s
sink copy = file("pub_text.csv") from labels
"#;
    let Err(err5) = dana_core::frontend::check_source(sec_key_sibling_csv, &pol, Some(&lock))
    else {
        return Err("secondary untrusted unique key must taint unsanitized sibling CSV".into());
    };
    assert_eq!(err5.code, "E0202");
    assert!(
        err5.message.contains("unsanitized delimited sink"),
        "unexpected diagnostic: {}",
        err5.message
    );

    let sec_key_sibling_csv_ok = br#"
schema R { id: Int note: Text [untrusted] key(.id) }
source s = db(Store, "src") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink up = db_upsert(Store, "dst_untrusted", key: .id, allows: []) from s
sink copy = file("pub_text.csv", sanitize_formulas: true) from labels
"#;
    dana_core::frontend::check_source(sec_key_sibling_csv_ok, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;

    let existing_sec_row_ok = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
sink up = db_upsert(Store, "dst_sec_row", key: .id, allows: [secret]) from s
"#;
    dana_core::frontend::check_source_with_export(existing_sec_row_ok, &pol, Some(&lock), true)
        .map_err(|d| d.render(None))?;

    let existing_sec_row = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink up = db_upsert(Store, "dst_sec_row", key: .id, allows: [secret]) from s
sink copy = file("copy_pub.csv") from labels
"#;
    let Err(err6) =
        dana_core::frontend::check_source_with_export(existing_sec_row, &pol, Some(&lock), true)
    else {
        return Err("existing secret destination row must block public sibling file".into());
    };
    assert_eq!(err6.code, "E0201");
    assert!(
        err6.message.contains("sink 'copy'"),
        "expected copy sink failure, got: {}",
        err6.message
    );

    let existing_sec_row_no_export = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
sink up = db_upsert(Store, "dst_sec_row_order_pub", key: .id, allows: []) from s
"#;
    let Err(err7) = dana_core::frontend::check_source_with_export(
        existing_sec_row_no_export,
        &pol,
        Some(&lock),
        false,
    ) else {
        return Err("existing secret destination row conflict must require --allow-export".into());
    };
    assert_eq!(err7.code, "E0203");
    assert!(
        err7.message.contains("--allow-export"),
        "err={}",
        err7.message
    );

    let existing_untrusted_row = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink up = db_upsert(Store, "dst_untrusted_row", key: .id, allows: []) from s
sink copy = file("copy_pub.csv") from labels
"#;
    let Err(err8) = dana_core::frontend::check_source(existing_untrusted_row, &pol, Some(&lock))
    else {
        return Err("existing untrusted destination row must taint unsanitized sibling CSV".into());
    };
    assert_eq!(err8.code, "E0202");
    assert!(
        err8.message.contains("unsanitized delimited sink"),
        "err={}",
        err8.message
    );

    let existing_untrusted_row_ok = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink up = db_upsert(Store, "dst_untrusted_row", key: .id, allows: []) from s
sink copy = file("copy_pub.csv", sanitize_formulas: true) from labels
"#;
    dana_core::frontend::check_source(existing_untrusted_row_ok, &pol, Some(&lock))
        .map_err(|d| d.render(None))?;

    let existing_sec_col_sibling = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
pipeline labels = s |> select(.id) |> derive(lbl: "ok")
sink copy = file("copy_pub.csv") from labels
sink up = db_upsert(Store, "dst_sec_col", key: .id, allows: [secret]) from s
"#;
    let Err(err9) = dana_core::frontend::check_source_with_export(
        existing_sec_col_sibling,
        &pol,
        Some(&lock),
        true,
    ) else {
        return Err("existing secret secondary key column must block public sibling file".into());
    };
    assert_eq!(err9.code, "E0201");
    assert!(err9.message.contains("sink 'copy'"), "err={}", err9.message);

    let existing_sec_col_floor = br#"
schema R { id: Int note: Int key(.id) }
source s = db(Store, "src_int") as R
sink up = db_upsert(Store, "dst_sec_col", key: .id, allows: [secret]) from s
"#;
    let Err(err10) = dana_core::frontend::check_source_with_export(
        existing_sec_col_floor,
        &pol,
        Some(&lock),
        true,
    ) else {
        return Err("existing secret secondary key column must fail public row floor".into());
    };
    assert_eq!(err10.code, "E0203");
    assert!(err10.message.contains("row floor"), "err={}", err10.message);
    Ok(())
}

#[test]
fn policy_release_budget_parsing_and_intersection() -> Result<(), String> {
    let p1 = parse_policy(
        b"\
release_budget file \"reports/out.csv\" 10
release_budget db Warehouse \"summary\" 5
release_budget stdout 4
",
    )
    .map_err(|e| e.to_string())?;
    assert_eq!(
        p1.release_budgets.get(&BudgetTarget::Target(Target::File(
            "reports/out.csv".into()
        ))),
        Some(&10)
    );
    assert_eq!(
        p1.release_budgets.get(&BudgetTarget::Target(Target::Db(
            "Warehouse".into(),
            "summary".into()
        ))),
        Some(&5)
    );
    assert_eq!(p1.release_budgets.get(&BudgetTarget::Stdout), Some(&4));

    let p2 = parse_policy(
        b"\
release_budget file \"reports/out.csv\" 3
release_budget file \"reports/other.csv\" 2
",
    )
    .map_err(|e| e.to_string())?;
    let merged = intersect_policies(&[p1, p2]);
    assert_eq!(
        merged
            .release_budgets
            .get(&BudgetTarget::Target(Target::File(
                "reports/out.csv".into()
            ))),
        Some(&3)
    );
    assert_eq!(
        merged
            .release_budgets
            .get(&BudgetTarget::Target(Target::File(
                "reports/other.csv".into()
            ))),
        Some(&2)
    );
    assert_eq!(
        merged.release_budgets.get(&BudgetTarget::Target(Target::Db(
            "Warehouse".into(),
            "summary".into()
        ))),
        Some(&5)
    );
    assert_eq!(merged.release_budgets.get(&BudgetTarget::Stdout), Some(&4));

    assert!(parse_policy(b"release_budget stdout 0\n").is_err());
    assert!(
        parse_policy(b"release_budget file \"a.csv\" 1\nrelease_budget file \"a.csv\" 2\n")
            .is_err()
    );
    assert!(parse_policy(b"release_budget file \"../escape.csv\" 1\n").is_err());
    Ok(())
}
