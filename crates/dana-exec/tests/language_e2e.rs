#![forbid(unsafe_code)]

#[path = "language_e2e/control_params_diags.rs"]
mod control_params_diags;
#[path = "language_e2e/ops_and_extra_cols.rs"]
mod ops_and_extra_cols;
#[path = "common/temp.rs"]
pub(crate) mod temp;
#[path = "language_e2e/test_diffs.rs"]
mod test_diffs;

use dana_core::frontend::check_source_with_export;
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::hex;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use temp::TempDir;

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

fn run_dana(args: &[&str], cwd: &Path) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_dana")));
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_LOCK")
        .env_remove("DANA_POLICY")
        .args(args)
        .current_dir(cwd);
    Ok(cmd.output()?)
}

fn expect_ok(out: &Output, label: &str) -> Result<String, Box<dyn Error>> {
    if !out.status.success() {
        return Err(format!(
            "{label} failed ({}): stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn expect_err(out: &Output, label: &str) -> Result<String, Box<dyn Error>> {
    if out.status.success() {
        return Err(format!(
            "{label} unexpectedly succeeded: stdout={}",
            String::from_utf8_lossy(&out.stdout)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn d07_live_vm_acceptance_arithmetic_conditionals_union_and_count_if_resum()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("d07_accept")?;
    fs::write(
        dir.path.join("orders_a.csv"),
        "id,gross,tax,qty,price,active,a,b\n1,100.00,15.00,4,25.00,true,true,true\n2,50.00,5.00,2,10.00,false,true,false\n",
    )?;
    fs::write(
        dir.path.join("orders_b.csv"),
        "id,gross,tax,qty,price,active,a,b\n3,30.00,3.00,3,5.00,true,true,true\n",
    )?;
    fs::write(
        dir.path.join("schema.lock"),
        "\
file \"orders_a.csv\" {
  row []
  order []
  id: bigint []
  gross: numeric []
  tax: numeric []
  qty: bigint []
  price: numeric []
  active: boolean []
  a: boolean []
  b: boolean []
  key(.id)
}
file \"orders_b.csv\" {
  row []
  order []
  id: bigint []
  gross: numeric []
  tax: numeric []
  qty: bigint []
  price: numeric []
  active: boolean []
  a: boolean []
  b: boolean []
  key(.id)
}
",
    )?;
    fs::write(
        dir.path.join("dana.policy"),
        "allow read file \"orders_a.csv\" []\nallow read file \"orders_b.csv\" []\n",
    )?;
    fs::write(
        dir.path.join("job.dana"),
        "\
schema Line {
  id: Int
  gross: Decimal
  tax: Decimal
  qty: Int
  price: Decimal
  active: Bool
  a: Bool
  b: Bool
  key(.id)
}
source a = file(\"orders_a.csv\") as Line
source b = file(\"orders_b.csv\") as Line

pipeline arith = a.ok
  |> group_by(.id)
  |> summarize(
    net: sum(.gross - .tax),
    rev: sum(to_decimal(.qty) * .price),
    act: sum(if .active { .gross } else { 0.00 }),
    both_n: count_if(.a and .b),
    half_q: sum(.qty / 2)
  )
pipeline resum = arith |> summarize(tot_net: sum(.net), tot_rev: sum(.rev), tot_act: sum(.act), tot_both: sum(.both_n), tot_half: sum(.half_q))

pipeline disj = a.ok |> union(b.ok) |> summarize(tot_gross: sum(.gross))

pipeline same_u = a.ok |> union(a.ok) |> dedupe_by(.id) |> summarize(tot_gross: sum(.gross))

sink s_resum = stdout from resum
sink s_disj = stdout from disj
sink s_same = stdout from same_u
",
    )?;

    let out = expect_ok(
        &run_dana(
            &[
                "run",
                "job.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
            ],
            &dir.path,
        )?,
        "d07 live run",
    )?;
    assert!(
        out.contains(
            "== s_resum ==\ntot_net,tot_rev,tot_act,tot_both,tot_half\n130.0,120.0,100.0,1,3\n"
        ),
        "unexpected arith/resum output:\n{out}"
    );
    assert!(
        out.contains("== s_disj ==\ntot_gross\n180.0\n"),
        "unexpected disjoint union output:\n{out}"
    );
    assert!(
        out.contains("== s_same ==\ntot_gross\n150.0\n"),
        "unexpected same-source union+dedupe output:\n{out}"
    );
    Ok(())
}

#[test]
fn d07_rejection_self_join_swapped_union_and_variable_div() -> Result<(), Box<dyn Error>> {
    let pol = parse_policy(b"allow read file \"in.csv\" []\n").map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"\
file \"in.csv\" {
  row []
  order []
  id: bigint []
  k2: bigint []
  x: bigint []
  y: bigint []
  key(.id, .k2)
  key(.id)
}
",
    )
    .map_err(|e| e.to_string())?;

    let header = "\
schema Row {
  id: Int
  k2: Int
  x: Int
  y: Int
  key(.id, .k2)
  key(.id)
}
source s = file(\"in.csv\") as Row
";

    let self_join = format!(
        "{header}\
pipeline rhs = s.ok |> select(.id, .x) |> rename(x2: .x)
pipeline bad = s.ok |> join_one(rhs, on: .id) |> summarize(t: sum(.x + .x2))
sink out = stdout from bad
"
    );
    let err = check_source_with_export(self_join.as_bytes(), &pol, Some(&lock), false)
        .err()
        .ok_or("self-join cross-stream sum must fail")?;
    assert_eq!(err.code, "E0205");

    let swapped_union_expr = format!(
        "{header}\
pipeline b = s.ok |> rename(x: .y, y: .x) |> select(.id, .k2, .x, .y)
pipeline u = s.ok |> union(b) |> dedupe_by(.id)
pipeline bad = u |> summarize(t: sum(.x + .y))
sink out = stdout from bad
"
    );
    let err = check_source_with_export(swapped_union_expr.as_bytes(), &pol, Some(&lock), false)
        .err()
        .ok_or("swapped-column union cross-stream expr must fail")?;
    assert_eq!(err.code, "E0205");

    let swapped_union_single = format!(
        "{header}\
pipeline b = s.ok |> rename(x: .y, y: .x) |> select(.id, .k2, .x, .y)
pipeline u = s.ok |> union(b) |> dedupe_by(.id)
pipeline ok_p = u |> summarize(t: sum(.x))
sink out = stdout from ok_p
"
    );
    assert!(
        check_source_with_export(swapped_union_single.as_bytes(), &pol, Some(&lock), false).is_ok()
    );

    let swapped_comp_key = "\
schema Pair {
  a: Int
  b: Int
  v: Int
  key(.a, .b)
}
source s = file(\"pair.csv\") as Pair
pipeline l = s.ok |> rename(k1: .a, k2: .b)
pipeline r = s.ok |> rename(k1: .b, k2: .a) |> select(.k1, .k2, .v)
pipeline bad = l |> union(r) |> dedupe_by(.k1, .k2) |> summarize(t: sum(.v))
sink out = stdout from bad
";
    let pair_pol = parse_policy(b"allow read file \"pair.csv\" []\n").map_err(|e| e.to_string())?;
    let pair_lock = parse_lock(
        b"file \"pair.csv\" {\n  row []\n  order []\n  a: bigint []\n  b: bigint []\n  v: bigint []\n  key(.a, .b)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let err = check_source_with_export(
        swapped_comp_key.as_bytes(),
        &pair_pol,
        Some(&pair_lock),
        false,
    )
    .err()
    .ok_or("swapped composite-key union dedupe must not recover")?;
    assert_eq!(err.code, "E0205");

    let var_div = format!(
        "{header}\
pipeline bad = s.ok |> summarize(t: sum(.x / .y))
sink out = stdout from bad
"
    );
    let err = check_source_with_export(var_div.as_bytes(), &pol, Some(&lock), false)
        .err()
        .ok_or("variable division must fail")?;
    assert_eq!(err.code, "E0205");
    Ok(())
}

#[test]
fn d08_post_release_public_file_visible_stdout_partial_clearance_and_rejections()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("d08_release")?;
    #[cfg(unix)]
    fs::set_permissions(&dir.path, fs::Permissions::from_mode(0o755))?;
    let mut csv_rows = String::from("pid,dept,salary\n");
    for i in 1..=6 {
        csv_rows.push_str(&format!("{i},eng,{}\n", i * 100));
    }
    fs::write(dir.path.join("people.csv"), &csv_rows)?;
    let lock_txt = "\
file \"people.csv\" {
  row [pii]
  order [pii]
  pid: bigint [pii, person_id]
  dept: text [trusted]
  salary: bigint [pii]
  key(.pid)
}
file \"public_out.csv\" {
  row []
  order []
  n: bigint []
  total_sal: bigint []
}
";
    fs::write(dir.path.join("schema.lock"), lock_txt)?;
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;

    let dana_src = "\
schema Person {
  pid: Int [pii]
  dept: Text
  salary: Int [pii]
  key(.pid)
}
source people = file(\"people.csv\") as Person
pipeline cleared = people.ok
  |> summarize(n: count(), total_sal: sum(.salary))
  |> suppress_small_groups(min: 5, distinct_by: .pid)
  |> shuffle
sink pub_csv = file(\"public_out.csv\", private: false, sanitize_formulas: true) from cleared
sink preview = stdout from cleared
";
    fs::write(dir.path.join("release.dana"), dana_src)?;

    let pre_pol = parse_policy(
        b"allow read file \"people.csv\" [pii]\nallow write file \"public_out.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let extract_digest = |msg: &str| -> Result<String, Box<dyn Error>> {
        msg.split_whitespace()
            .find(|tok| tok.len() == 64 && tok.bytes().all(|b| b.is_ascii_hexdigit()))
            .map(str::to_owned)
            .ok_or_else(|| format!("missing 64-hex digest in: {msg}").into())
    };
    let digest = match check_source_with_export(dana_src.as_bytes(), &pre_pol, Some(&lock), false) {
        Err(d) => extract_digest(&d.render(Some(dana_src)))?,
        Ok(u) => hex(&u.digest),
    };

    let approved_pol = format!(
        "\
allow read file \"people.csv\" [pii]
allow write file \"public_out.csv\" []
allow export file \"public_out.csv\" []
allow release \"{digest}\" sink pub_csv plan 2 \"suppression\" [pii]
allow release \"{digest}\" sink preview plan 2 \"suppression\" [pii]
allow release \"{digest}\" sink pub_csv plan 3 \"shuffle\" [pii]
allow release \"{digest}\" sink preview plan 3 \"shuffle\" [pii]
"
    );
    fs::write(dir.path.join("dana.policy"), &approved_pol)?;

    let no_flag_err = expect_err(
        &run_dana(
            &[
                "run",
                "release.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
            ],
            &dir.path,
        )?,
        "released run without --allow-export",
    )?;
    assert!(
        no_flag_err.contains("E0201") || no_flag_err.contains("export"),
        "unexpected error without --allow-export: {no_flag_err}"
    );
    assert!(!dir.path.join("public_out.csv").exists());

    let explain_out = expect_ok(
        &run_dana(
            &[
                "explain",
                "release.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
            ],
            &dir.path,
        )?,
        "explain released job",
    )?;
    assert!(
        explain_out.contains("(protected)")
            && explain_out.contains("residual_outcome:")
            && explain_out.contains("(visible)"),
        "explain must report protected job_outcome and visible residual_outcome:\n{explain_out}"
    );

    let ledger_dir = dir.path.join("ledger");
    fs::create_dir_all(&ledger_dir)?;
    #[cfg(unix)]
    fs::set_permissions(&ledger_dir, fs::Permissions::from_mode(0o700))?;
    let ledger_path = ledger_dir.join("dana.ledger");
    let ledger_str = ledger_path.to_string_lossy().into_owned();
    let run_out = expect_ok(
        &run_dana(
            &[
                "run",
                "release.dana",
                "--policy",
                "dana.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
                "--allow-export",
                "--ledger",
                &ledger_str,
            ],
            &dir.path,
        )?,
        "released run with --allow-export",
    )?;
    assert!(
        run_out.contains("== preview ==\nn,total_sal\n6,2100\n"),
        "stdout must render visible rows after approved release:\n{run_out}"
    );
    assert!(!run_out.contains("[WITHHELD]"), "{run_out}");

    let pub_path = dir.path.join("public_out.csv");
    assert!(pub_path.exists());
    let pub_csv = fs::read_to_string(&pub_path)?;
    assert_eq!(pub_csv, "n,total_sal\n6,2100\n");
    #[cfg(unix)]
    {
        let mode = fs::metadata(&pub_path)?.permissions().mode() & 0o777;
        assert_ne!(
            mode, 0o600,
            "public file sink (private: false) must not force 0600 mode"
        );
    }

    let db_path = dir.path.join("app.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE people (id INTEGER PRIMARY KEY NOT NULL, val INTEGER NOT NULL, secret_col INTEGER NOT NULL) STRICT;
         INSERT INTO people VALUES (1, 10, 100), (2, 20, 200);",
    )?;
    drop(conn);
    let db_lock_txt = "\
database App sqlite
table \"people\" {
  row []
  order []
  id: integer [trusted]
  val: integer [pii, trusted]
  secret_col: integer [pii, trusted]
  key(.id)
}
";
    fs::write(dir.path.join("db.lock"), db_lock_txt)?;
    let db_lock = parse_lock(db_lock_txt.as_bytes()).map_err(|e| e.to_string())?;
    let partial_src = "\
schema DbPerson {
  id: Int
  val: Int [pii]
  secret_col: Int [pii]
  key(.id)
}
source people = db(App, \"people\") as DbPerson
pipeline part_col = people |> declassify(.val, reason: \"public_val\")
pipeline part_mem = part_col |> where(.secret_col > 0)
sink s_col = stdout from part_col
sink s_mem = stdout from part_mem
";
    fs::write(dir.path.join("partial.dana"), partial_src)?;
    let db_pre_pol =
        parse_policy(b"allow read db App \"people\" [pii]\n").map_err(|e| e.to_string())?;
    let part_digest = match check_source_with_export(
        partial_src.as_bytes(),
        &db_pre_pol,
        Some(&db_lock),
        false,
    ) {
        Err(d) => extract_digest(&d.render(Some(partial_src)))?,
        Ok(u) => hex(&u.digest),
    };
    fs::write(
        dir.path.join("partial.policy"),
        format!(
            "allow read db App \"people\" [pii]\n\
             allow release \"{part_digest}\" sink s_col plan 1 \"public_val\" [pii]\n\
             allow release \"{part_digest}\" sink s_mem plan 1 \"public_val\" [pii]\n"
        ),
    )?;
    let mut cmd = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_dana")));
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_LOCK")
        .env_remove("DANA_POLICY")
        .env("DANA_DB_App", db_path.to_str().ok_or("utf8")?)
        .args([
            "run",
            "partial.dana",
            "--policy",
            "partial.policy",
            "--lock",
            "db.lock",
            "--allow-export",
            "--ledger",
            &ledger_str,
        ])
        .current_dir(&dir.path);
    let part_out = expect_ok(&cmd.output()?, "partial clearance run")?;
    assert!(
        part_out
            .contains("== s_col ==\nid,val,secret_col\n1,10,[REDACTED:pii]\n2,20,[REDACTED:pii]\n"),
        "partially cleared column sink must redact remaining pii column:\n{part_out}"
    );
    assert!(
        part_out.contains("== s_mem ==\n[WITHHELD]\n"),
        "partially cleared sink with protected membership must withhold rows:\n{part_out}"
    );
    assert!(!part_out.contains("100") && !part_out.contains("200"));

    let unapproved_pub = "\
schema Person {
  pid: Int [pii]
  dept: Text
  salary: Int [pii]
  key(.pid)
}
source people = file(\"people.csv\") as Person
sink bad_pub = file(\"bad_out.csv\", private: false, sanitize_formulas: true, allows: [pii]) from people.ok
";
    let unapp_pol = parse_policy(
        b"allow read file \"people.csv\" [pii]\nallow write file \"bad_out.csv\" [pii]\nallow export file \"bad_out.csv\" [pii]\n",
    )
    .map_err(|e| e.to_string())?;
    let unapp_lock = parse_lock(
        b"\
file \"bad_out.csv\" {
  row [pii]
  order [pii]
  pid: bigint [pii]
  dept: text []
  salary: bigint [pii]
}
file \"people.csv\" {
  row [pii]
  order [pii]
  pid: bigint [pii, person_id]
  dept: text [trusted]
  salary: bigint [pii]
  key(.pid)
}
",
    )
    .map_err(|e| e.to_string())?;
    let err = check_source_with_export(
        unapproved_pub.as_bytes(),
        &unapp_pol,
        Some(&unapp_lock),
        true,
    )
    .err()
    .ok_or("unapproved protected private:false file must fail")?;
    assert_eq!(err.code, "E0201", "{}", err.render(Some(unapproved_pub)));
    assert!(err.render(Some(unapproved_pub)).contains("private"));

    let unapproved_stdout = "\
schema Person {
  pid: Int [pii]
  dept: Text
  salary: Int [pii]
  key(.pid)
}
source people = file(\"people.csv\") as Person
sink s = stdout from people.ok
";
    fs::write(dir.path.join("unapproved_stdout.dana"), unapproved_stdout)?;
    fs::write(
        dir.path.join("unapproved_stdout.policy"),
        "allow read file \"people.csv\" [pii]\n",
    )?;
    let unapp_out = expect_ok(
        &run_dana(
            &[
                "run",
                "unapproved_stdout.dana",
                "--policy",
                "unapproved_stdout.policy",
                "--lock",
                "schema.lock",
                "--root",
                ".",
                "--allow-export",
                "--ledger",
                &ledger_str,
            ],
            &dir.path,
        )?,
        "unapproved protected stdout with --allow-export",
    )?;
    assert_eq!(unapp_out, "ok\n");

    let secret_src = "\
schema Vault {
  id: Int [secret]
}
source vault = file(\"vault.csv\") as Vault
pipeline p = vault.ok |> declassify(.id, reason: \"bad\")
sink s = stdout from p
";
    let secret_lock =
        parse_lock(b"file \"vault.csv\" {\n  row []\n  order []\n  id: bigint [secret]\n}\n")
            .map_err(|e| e.to_string())?;
    let secret_pre =
        parse_policy(b"allow read file \"vault.csv\" [secret]\n").map_err(|e| e.to_string())?;
    let sec_digest = match check_source_with_export(
        secret_src.as_bytes(),
        &secret_pre,
        Some(&secret_lock),
        true,
    ) {
        Err(d) => extract_digest(&d.render(Some(secret_src)))?,
        Ok(u) => hex(&u.digest),
    };
    let secret_pol_res = parse_policy(
        format!(
            "allow read file \"vault.csv\" [secret]\nallow release \"{sec_digest}\" sink s plan 1 \"bad\" [secret]\n"
        )
        .as_bytes(),
    );
    match secret_pol_res {
        Err(_) => {}
        Ok(secret_pol) => {
            let err = check_source_with_export(
                secret_src.as_bytes(),
                &secret_pol,
                Some(&secret_lock),
                true,
            )
            .err()
            .ok_or("secret release approval must fail")?;
            assert_eq!(err.code, "E0201", "{}", err.render(Some(secret_src)));
        }
    }
    Ok(())
}
