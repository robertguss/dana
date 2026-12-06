#![forbid(unsafe_code)]

use dana::host::{
    lock::{DbEngine, NativeType, parse_lock},
    policy::{Policy, intersect_policies, parse_policy},
};
use dana::ir::{Base, Target, Trust};
use std::collections::BTreeSet;
use std::fs;

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn example_policy_and_lock_parse_accurately() -> Result<(), String> {
    let pol_bytes = fs::read("examples/dana.policy").map_err(|e| e.to_string())?;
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
    let https_grant = pol
        .https
        .get(&(
            "api.populiweb.com".into(),
            "/v2/students".into(),
            Some("registrar_token".into()),
        ))
        .ok_or("missing expected https grant")?;
    assert_eq!(https_grant.tags, set(&["pii", "ferpa"]));
    assert!(https_grant.query_keys.is_empty());

    let lock_bytes = fs::read("examples/schema.lock").map_err(|e| e.to_string())?;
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
    assert_eq!(students.order, vec!["ferpa", "pii"]);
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
        .lookup_https("api.populiweb.com", "/v2/students")
        .ok_or("missing https entry")?;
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
allow https \"api.example.org\" \"/v1/items\" \"tok\" query_keys [\"cursor\", \"limit\"] [pii, ferpa]
allow secret \"hmac_key\"
allow secret \"other_key\"
allow release \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"ops\" coarser [dept, term] [pii, ferpa]
",
    )
    .map_err(|e| e.to_string())?;

    let p2 = parse_policy(
        b"\
min_group_size 8
forbid manual_declassify
allow read file \"a.csv\" [pii]
allow write file \"out.parquet\" [pii, health]
allow https \"api.example.org\" \"/v1/items\" \"tok\" query_keys [\"cursor\"] [ferpa, health]
allow secret \"hmac_key\"
allow release \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"ops\" coarser [term] [ferpa]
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
    let h = merged
        .https
        .get(&(
            "api.example.org".into(),
            "/v1/items".into(),
            Some("tok".into()),
        ))
        .ok_or("expected merged https")?;
    assert_eq!(h.query_keys, set(&["cursor"]));
    assert_eq!(h.tags, set(&["ferpa"]));
    assert_eq!(merged.secrets, set(&["hmac_key"]));
    let rel = merged
        .releases
        .get(&(
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
            "ops".into(),
        ))
        .ok_or("expected merged release")?;
    assert_eq!(rel.coarser, set(&["term"]));
    assert_eq!(rel.tags, set(&["ferpa"]));

    assert_eq!(intersect_policies(&[]), Policy::default());

    let pa = parse_policy(
        b"allow release \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\" \"suppression\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let pb = parse_policy(
        b"allow release \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\" \"suppression\" [ferpa]\n",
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
        "allow release \"{digest}\" \"audit\" [pii]\nallow release \"{digest}\" \"audit\" [ferpa]\n"
    );
    let cases: &[&[u8]] = &[
        b"min_group_size 0\n",
        b"min_group_size 5\nmin_group_size 6\n",
        b"forbid manual_declassify\nforbid manual_declassify\n",
        b"allow read file \"a.csv\" []\nallow read file \"a.csv\" [pii]\n",
        b"allow read file \"../secret.csv\" []\n",
        b"allow read file \"/etc/passwd\" []\n",
        b"allow read file \"a/./b.csv\" []\n",
        b"allow read file \"a.csv\" [untrusted]\n",
        b"allow https \"https://api.org\" \"/v1\" none []\n",
        b"allow https \"api.org\" \"v1/bad\" none []\n",
        b"allow https \"api.org\" \"/v1\" \"cred\" [pii]\nallow https \"api.org\" \"/v1\" \"cred\" [ferpa]\n",
        b"allow secret \"k\"\nallow secret \"k\"\n",
        b"allow release \"short\" \"why\" []\n",
        dup_rel.as_bytes(),
        b"allow write stdout []\n",
        b"\xef\xbb\xbfmin_group_size 5\n",
        b"allow read file \"raw.exe\" []\n",
        b"allow read file \"report.CSV\" []\n",
        b"allow read file \"evil\\nname.csv\" []\n",
        b"allow https \"169.254.169.254\" \"/latest\" none []\n",
        b"allow https \"localhost\" \"/v1\" none []\n",
        b"allow https \"API.EXAMPLE.ORG\" \"/v1\" none []\n",
        b"allow https \"api.example.org\" \"/v1/%2e%2e/admin\" none []\n",
        b"allow https \"api.example.org\" \"//v1\" none []\n",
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
        b"https \"z.org\" \"/a\" {\n  row []\n  order []\n  id: bigint []\n}\nhttps \"a.org\" \"/a\" {\n  row []\n  order []\n  id: bigint []\n}\n",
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
        b"https \"127.0.0.1\" \"/v1\" {\n  row []\n  order []\n  a: bigint []\n}\n",
        b"https \"api.example.org\" \"/v1/%2e%2e/x\" {\n  row []\n  order []\n  a: bigint []\n}\n",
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
    Ok(())
}
