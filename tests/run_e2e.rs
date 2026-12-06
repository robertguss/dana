#![forbid(unsafe_code)]

#[path = "run_e2e/regressions.rs"]
mod regressions;

use dana::ffi::{SqliteConn, SqliteOpenMode, StepResult};
use dana::formats::compress::{CompressionKind, StreamDecoder};
use dana::formats::parquet::reader::read_parquet_batches;
use dana::ir::sha256::hmac_sha256;
use dana::ir::{
    Base, ColGrain, Field, Gen, Label, Payload, Risk, ScalarTy, Trust, Value, Wire, hex,
};
use std::error::Error;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) struct TempDir {
    pub(crate) path: PathBuf,
}

impl TempDir {
    pub(crate) fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("dana_run_e2e_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let dir = fs::canonicalize(&dir)?;
        #[cfg(unix)]
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))?;
        Ok(Self { path: dir })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

pub(crate) fn run_cmd(
    args: &[&str],
    cwd: &Path,
    envs: &[(&str, &str)],
) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(dana_bin());
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_LOCK")
        .env_remove("DANA_POLICY")
        .args(args)
        .current_dir(cwd);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    Ok(cmd.output()?)
}

pub(crate) fn assert_ok(out: &Output, ctx: &str) -> Result<String, Box<dyn Error>> {
    if !out.status.success() {
        return Err(format!(
            "{ctx} failed (status={}): stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

pub(crate) fn assert_err(out: &Output, ctx: &str) -> Result<String, Box<dyn Error>> {
    if out.status.success() {
        return Err(format!(
            "{ctx} unexpectedly succeeded: stdout={}",
            String::from_utf8_lossy(&out.stdout)
        )
        .into());
    }
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

fn make_field(name: &str, base: Base, nullable: bool) -> Field {
    Field(
        name.to_owned(),
        ScalarTy(base, nullable),
        Label(Vec::new(), Trust::Trusted),
        ColGrain(Risk::Current, Vec::new()),
        Gen::Raw,
    )
}

#[test]
fn expenses_e2e_csv_quarantine_sanitization_compress_and_observer_stdout()
-> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("expenses")?;
    let root = repo_root();
    let examples_pol = root.join("examples/dana.policy");
    let examples_lock = root.join("examples/schema.lock");
    let examples_src = root.join("examples/expenses.dana");

    fs::write(
        tmp.path.join("expenses.csv"),
        "Category,Amount\nTravel,0.10\nTravel,0.20\nTravel,-1.00\nFood,1.50\n",
    )?;

    let out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("non-utf8 path")?,
            "--policy",
            examples_pol.to_str().ok_or("non-utf8 policy")?,
            "--lock",
            examples_lock.to_str().ok_or("non-utf8 lock")?,
            examples_src.to_str().ok_or("non-utf8 src")?,
        ],
        &root,
        &[],
    )?;
    let stdout = assert_ok(&out, "expenses.dana run")?;
    assert!(stdout.contains("Food,1.5\n"), "stdout={stdout}");
    assert!(stdout.contains("Travel,0.3\n"), "stdout={stdout}");
    assert!(stdout.contains("3,amount,constraint\n"), "stdout={stdout}");

    let haz_src = tmp.path.join("haz.dana");
    let haz_pol = tmp.path.join("haz.policy");
    let haz_lock = tmp.path.join("haz.lock");
    fs::write(
        &haz_pol,
        "allow read file \"in.csv.zst\" []\nallow write file \"out.tsv.gz\" []\nallow write file \"out.json\" []\nallow write file \"out.jsonl\" []\nallow write file \"out.parquet\" []\n",
    )?;
    fs::write(
        &haz_lock,
        "file \"in.csv.zst\" {\n  row []\n  order []\n  txt: text []\n  n: bigint []\n}\n",
    )?;
    fs::write(
        &haz_src,
        "schema Row {\n  txt: Text\n  n: Int\n}\nsource s = file(\"in.csv.zst\") as Row\npipeline p = s.ok\nsink out_tsv = file(\"out.tsv.gz\", sanitize_formulas: true) from p\nsink out_json = file(\"out.json\") from p\nsink out_jsonl = file(\"out.jsonl\") from p\nsink out_parq = file(\"out.parquet\") from p\nsink out_stdout = stdout from p\n",
    )?;

    let zst_csv =
        "txt,n\n\"=SUM(1+1)\",1\n\"+cmd\",2\n\"-1\",3\n\"@app\",4\n\"\tlead\",5\n\"safe\",6\n";
    let compressed = dana::ffi::zstd_compress_block(zst_csv.as_bytes(), 3)?;
    fs::write(tmp.path.join("in.csv.zst"), compressed)?;

    let out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            haz_pol.to_str().ok_or("non-utf8")?,
            "--lock",
            haz_lock.to_str().ok_or("non-utf8")?,
            haz_src.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let haz_stdout = assert_ok(&out, "haz codecs")?;
    assert!(
        haz_stdout.contains("[UNTRUSTED_TEXT:sha256:"),
        "expected hashed untrusted stdout, got: {haz_stdout}"
    );
    assert!(!haz_stdout.contains("=SUM(1+1)"));

    let gz_file = fs::File::open(tmp.path.join("out.tsv.gz"))?;
    let mut gz_dec = StreamDecoder::with_kind(gz_file, CompressionKind::Gzip)?;
    let mut tsv_text = String::new();
    gz_dec.read_to_string(&mut tsv_text)?;
    assert!(tsv_text.contains("\"'=SUM(1+1)\"\t1\n"), "tsv={tsv_text}");
    assert!(tsv_text.contains("\"'+cmd\"\t2\n"), "tsv={tsv_text}");
    assert!(tsv_text.contains("\"'-1\"\t3\n"), "tsv={tsv_text}");
    assert!(tsv_text.contains("\"'@app\"\t4\n"), "tsv={tsv_text}");
    assert!(tsv_text.contains("\"'\tlead\"\t5\n"), "tsv={tsv_text}");
    assert!(tsv_text.contains("\"'safe\"\t6\n"), "tsv={tsv_text}");

    let json_text = fs::read_to_string(tmp.path.join("out.json"))?;
    assert!(json_text.starts_with('['));
    assert!(json_text.trim_end().ends_with(']'));
    assert!(json_text.contains("\"=SUM(1+1)\""));

    let jsonl_text = fs::read_to_string(tmp.path.join("out.jsonl"))?;
    assert_eq!(jsonl_text.lines().count(), 6);

    let mut pf = fs::File::open(tmp.path.join("out.parquet"))?;
    let fields = vec![
        make_field("txt", Base::Text, false),
        make_field("n", Base::Int, false),
    ];
    let batches = read_parquet_batches(&mut pf, &fields, None)?;
    let total_rows: usize = batches.iter().map(|b| b.len).sum();
    assert_eq!(total_rows, 6);
    Ok(())
}

fn init_seminary_db(db_path: &Path) -> Result<(), Box<dyn Error>> {
    let db_str = db_path.to_str().ok_or("non-utf8 db path")?;
    let conn = SqliteConn::open_nofollow(db_str, SqliteOpenMode::ReadWriteCreate)?;
    conn.execute_batch(
        "
        CREATE TABLE students (
            student_id INTEGER PRIMARY KEY NOT NULL,
            email TEXT NOT NULL,
            program TEXT NOT NULL
        );
        CREATE TABLE enrollments (
            enrollment_id INTEGER PRIMARY KEY NOT NULL,
            student_id INTEGER NOT NULL,
            credits INTEGER NOT NULL
        );
        INSERT INTO students VALUES
            (1, 'a@example.org', 'Arts'),
            (2, 'b@example.org', 'Arts'),
            (3, 'c@example.org', 'Arts'),
            (4, 'd@example.org', 'Arts'),
            (5, 'e@example.org', 'Arts'),
            (6, 'f@example.org', 'Music'),
            (7, 'g@example.org', 'History');
        INSERT INTO enrollments VALUES
            (11, 1, 3),
            (12, 1, 2),
            (13, 2, 3),
            (14, 3, 3),
            (15, 4, 3),
            (16, 5, 3),
            (17, 6, 3),
            (18, 7, 3);
        ",
    )?;
    Ok(())
}

#[test]
fn protected_sqlite_to_parquet_export_gate_and_zero_leak_observer() -> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("enrollment_sqlite")?;
    let db_path = tmp.path.join("seminary.sqlite");
    init_seminary_db(&db_path)?;

    let root = repo_root();
    let src_bytes = fs::read(root.join("examples/enrollment_report.dana"))?;
    let src_path = tmp.path.join("enrollment_report.dana");
    fs::write(&src_path, src_bytes)?;

    let lock_bytes = fs::read(root.join("examples/schema.lock"))?
        .into_iter()
        .collect::<Vec<_>>();
    let lock_str = String::from_utf8(lock_bytes)?
        .replace("database Seminary postgres", "database Seminary sqlite");
    let lock_path = tmp.path.join("schema.lock");
    fs::write(&lock_path, lock_str)?;

    let pol_path = root.join("examples/dana.policy");

    for sub in ["check", "test"] {
        let out = run_cmd(
            &[
                sub,
                "--allow-export",
                "--policy",
                pol_path.to_str().ok_or("non-utf8")?,
                "--lock",
                lock_path.to_str().ok_or("non-utf8")?,
                src_path.to_str().ok_or("non-utf8")?,
            ],
            &tmp.path,
            &[],
        )?;
        let err = assert_err(&out, &format!("{sub} --allow-export"))?;
        assert!(err.contains("only accepted by 'dana run'"), "err={err}");
    }

    let denied = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            pol_path.to_str().ok_or("non-utf8")?,
            "--lock",
            lock_path.to_str().ok_or("non-utf8")?,
            "--db",
            &format!("Seminary={}", db_path.display()),
            src_path.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let denied_err = assert_err(&denied, "missing --allow-export")?;
    assert!(denied_err.contains("--allow-export"), "err={denied_err}");
    assert!(!tmp.path.join("reports/enrollment.parquet").exists());
    assert!(!tmp.path.join("reports").exists());

    let ok_out = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            pol_path.to_str().ok_or("non-utf8")?,
            "--lock",
            lock_path.to_str().ok_or("non-utf8")?,
            src_path.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[("DANA_DB_Seminary", db_path.to_str().ok_or("non-utf8 db")?)],
    )?;
    let stdout = assert_ok(&ok_out, "sqlite enrollment --allow-export")?;
    assert_eq!(stdout, "ok\n");
    assert!(!stdout.contains("Arts"));

    let out_parquet = tmp.path.join("reports/enrollment.parquet");
    assert!(out_parquet.exists());
    #[cfg(unix)]
    {
        let dir_mode = fs::symlink_metadata(tmp.path.join("reports"))?.mode() & 0o777;
        let file_mode = fs::symlink_metadata(&out_parquet)?.mode() & 0o777;
        assert_eq!(dir_mode, 0o700);
        assert_eq!(file_mode, 0o600);
    }

    let mut pf = fs::File::open(&out_parquet)?;
    let fields = vec![
        make_field("program", Base::Text, false),
        make_field("headcount", Base::Int, false),
        make_field("credits", Base::Int, false),
        make_field("rank", Base::Int, false),
    ];
    let batches = read_parquet_batches(&mut pf, &fields, None)?;
    assert_eq!(batches.len(), 1);
    assert_eq!(batches[0].len, 1);
    assert_eq!(
        batches[0].cols[0].get_payload(0),
        Payload::Text("Arts".into())
    );
    assert_eq!(batches[0].cols[1].get_payload(0), Payload::Int(5));
    assert_eq!(batches[0].cols[2].get_payload(0), Payload::Int(17));
    assert_eq!(batches[0].cols[3].get_payload(0), Payload::Int(1));

    if let Ok(duck) = Command::new("duckdb")
        .arg(":memory:")
        .arg("-csv")
        .arg("-noheader")
        .arg("-c")
        .arg(format!(
            "SELECT program, headcount, credits, rank FROM read_parquet('{}')",
            out_parquet.display()
        ))
        .output()
        && duck.status.success()
    {
        assert_eq!(String::from_utf8_lossy(&duck.stdout).trim(), "Arts,5,17,1");
    }

    let fail_pol = tmp.path.join("fail.policy");
    let fail_lock = tmp.path.join("fail.lock");
    let fail_src = tmp.path.join("fail.dana");
    fs::write(
        &fail_pol,
        "allow read file \"sec.csv\" [pii]\nallow write file \"out.csv\" [pii]\nallow export file \"out.csv\" [pii]\n",
    )?;
    fs::write(
        &fail_lock,
        "file \"sec.csv\" {\n  row [pii]\n  order []\n  d: bigint [pii]\n}\n",
    )?;
    fs::write(
        &fail_src,
        "schema S {\n  d: Int [pii]\n}\nsource s = file(\"sec.csv\") as S\npipeline p = s.ok |> derive(q: 100 / .d)\nsink out = file(\"out.csv\", private: true, sanitize_formulas: true, allows: [pii]) from p\n",
    )?;
    fs::write(tmp.path.join("sec.csv"), "d\n0\n")?;
    let prot_fail = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            fail_pol.to_str().ok_or("non-utf8")?,
            "--lock",
            fail_lock.to_str().ok_or("non-utf8")?,
            fail_src.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let prot_err = assert_err(&prot_fail, "protected division by zero")?;
    assert!(
        prot_err.contains("protected transcript withheld"),
        "protected error leaked: {prot_err}"
    );
    assert!(!prot_err.contains("sec.csv"));
    assert!(!prot_err.contains("arithmetic"));
    assert!(!tmp.path.join("out.csv").exists());
    Ok(())
}

#[test]
fn fail_closed_postgres_https_security_boundaries_and_sqlite_tx_rollback()
-> Result<(), Box<dyn Error>> {
    let tmp = TempDir::new("sec_boundaries")?;
    let root = repo_root();

    let enroll_pg = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            root.join("examples/dana.policy")
                .to_str()
                .ok_or("non-utf8")?,
            "--lock",
            root.join("examples/schema.lock")
                .to_str()
                .ok_or("non-utf8")?,
            root.join("examples/enrollment_report.dana")
                .to_str()
                .ok_or("non-utf8")?,
        ],
        &root,
        &[],
    )?;
    let pg_err = assert_err(&enroll_pg, "postgres fail-closed")?;
    assert!(pg_err.contains("unsupported") || pg_err.contains("missing host"));

    let registrar_https = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            root.join("examples/dana.policy")
                .to_str()
                .ok_or("non-utf8")?,
            "--lock",
            root.join("examples/schema.lock")
                .to_str()
                .ok_or("non-utf8")?,
            root.join("examples/registrar_sync.dana")
                .to_str()
                .ok_or("non-utf8")?,
        ],
        &root,
        &[],
    )?;
    let https_err = assert_err(&registrar_https, "https fail-closed")?;
    assert!(https_err.contains("unsupported") || https_err.contains("https"));

    #[cfg(unix)]
    {
        let pol = tmp.path.join("sym.policy");
        let lock = tmp.path.join("sym.lock");
        let src = tmp.path.join("sym.dana");
        fs::write(
            &pol,
            "allow read file \"real.csv\" []\nallow read file \"link.csv\" []\nallow write file \"out.csv\" []\nallow write file \"real.csv\" []\n",
        )?;
        fs::write(
            &lock,
            "file \"link.csv\" {\n  row []\n  order []\n  x: bigint []\n}\nfile \"real.csv\" {\n  row []\n  order []\n  x: bigint []\n}\n",
        )?;
        fs::write(tmp.path.join("real.csv"), "x\n1\n")?;
        symlink(tmp.path.join("real.csv"), tmp.path.join("link.csv"))?;
        fs::write(
            &src,
            "schema R { x: Int }\nsource s = file(\"link.csv\") as R\npipeline p = s.ok\nsink o = file(\"out.csv\") from p\n",
        )?;
        let sym_out = run_cmd(
            &[
                "run",
                "--root",
                tmp.path.to_str().ok_or("non-utf8")?,
                "--policy",
                pol.to_str().ok_or("non-utf8")?,
                "--lock",
                lock.to_str().ok_or("non-utf8")?,
                src.to_str().ok_or("non-utf8")?,
            ],
            &tmp.path,
            &[],
        )?;
        let sym_err = assert_err(&sym_out, "symlink input")?;
        assert!(sym_err.contains("symlink"), "err={sym_err}");

        fs::write(tmp.path.join("hl.csv"), "x\n1\n")?;
        fs::hard_link(tmp.path.join("hl.csv"), tmp.path.join("hl_alias.csv"))?;
        fs::write(
            &pol,
            "allow read file \"hl.csv\" []\nallow write file \"hl_alias.csv\" []\n",
        )?;
        fs::write(
            &lock,
            "file \"hl.csv\" {\n  row []\n  order []\n  x: bigint []\n}\n",
        )?;
        fs::write(
            &src,
            "schema R { x: Int }\nsource s = file(\"hl.csv\") as R\npipeline p = s.ok\nsink o = file(\"hl_alias.csv\") from p\n",
        )?;
        let ov_out = run_cmd(
            &[
                "run",
                "--root",
                tmp.path.to_str().ok_or("non-utf8")?,
                "--policy",
                pol.to_str().ok_or("non-utf8")?,
                "--lock",
                lock.to_str().ok_or("non-utf8")?,
                src.to_str().ok_or("non-utf8")?,
            ],
            &tmp.path,
            &[],
        )?;
        let ov_err = assert_err(&ov_out, "hardlink overlap")?;
        assert!(ov_err.contains("overlaps"), "err={ov_err}");
    }

    let db_path = tmp.path.join("upsert.sqlite");
    {
        let conn = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )?;
        conn.execute_batch(
            "
            CREATE TABLE target_tbl (
                dept TEXT NOT NULL,
                item_id INTEGER NOT NULL,
                score INTEGER NOT NULL,
                PRIMARY KEY (dept, item_id)
            );
            INSERT INTO target_tbl VALUES ('eng', 1, 10);
            ",
        )?;
    }

    let sec_file = tmp.path.join("hmac.key");
    let secret_val = "0123456789abcdef0123456789abcdef";
    fs::write(&sec_file, secret_val)?;
    #[cfg(unix)]
    fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o600))?;

    let up_pol = tmp.path.join("up.policy");
    let up_lock = tmp.path.join("up.lock");
    let up_src = tmp.path.join("up.dana");
    fs::write(
        &up_pol,
        "allow read file \"items.csv\" []\nallow write db App \"target_tbl\" []\nallow write file \"pseudo.csv\" []\nallow export db App \"target_tbl\" []\nallow secret \"hmac_key\"\n",
    )?;
    fs::write(
        &up_lock,
        "database App sqlite\ntable \"target_tbl\" {\n  row []\n  order []\n  dept: text [trusted]\n  item_id: bigint []\n  score: bigint []\n  key(.dept, .item_id)\n}\nfile \"items.csv\" {\n  row []\n  order []\n  dept: text [trusted]\n  item_id: bigint []\n  score: bigint []\n  key(.dept, .item_id)\n}\n",
    )?;
    fs::write(
        &up_src,
        "schema Item {\n  dept: Text\n  item_id: Int\n  score: Int\n  key(.dept, .item_id)\n}\nsource items = file(\"items.csv\") as Item\npipeline keyed = items.ok\npipeline hashed = items.ok |> pseudonymize(.dept, key: secret(\"hmac_key\"), version: 1)\nsink db_s = db_upsert(App, \"target_tbl\", key: .dept, .item_id) from keyed\nsink file_s = file(\"pseudo.csv\", sanitize_formulas: true) from hashed\n",
    )?;

    fs::write(
        tmp.path.join("items.csv"),
        "dept,item_id,score\neng,1,99\nsales,2,42\n",
    )?;
    let up_ok = run_cmd(
        &[
            "run",
            "--allow-export",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            up_pol.to_str().ok_or("non-utf8")?,
            "--lock",
            up_lock.to_str().ok_or("non-utf8")?,
            "--db",
            &format!("App={}", db_path.display()),
            "--secret-file",
            &format!("hmac_key={}", sec_file.display()),
            up_src.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let _ = assert_ok(&up_ok, "composite upsert + hmac")?;

    let pseudo_txt = fs::read_to_string(tmp.path.join("pseudo.csv"))?;
    let expected_mac = {
        let v = Value(ScalarTy(Base::Text, false), Payload::Text("eng".into()));
        let msg = format!("(pseudonym 1 \"dept\" {})\n", v.render());
        format!(
            "1-{}",
            hex(&hmac_sha256(secret_val.as_bytes(), msg.as_bytes()))
        )
    };
    assert!(pseudo_txt.contains(&expected_mac), "pseudo={pseudo_txt}");

    let mut rows = Vec::new();
    {
        let conn = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadOnly,
        )?;
        let mut stmt =
            conn.prepare("SELECT dept, item_id, score FROM target_tbl ORDER BY dept, item_id")?;
        while stmt.step()? == StepResult::Row {
            rows.push((
                stmt.column_text(0)?,
                stmt.column_int64(1),
                stmt.column_int64(2),
            ));
        }
    }
    assert_eq!(
        rows,
        vec![("eng".to_owned(), 1, 99), ("sales".to_owned(), 2, 42)]
    );

    let rb_src = tmp.path.join("rb.dana");
    let rb_lock = tmp.path.join("rb.lock");
    let rb_pol = tmp.path.join("rb.policy");
    fs::write(
        &rb_pol,
        "allow read file \"dup.csv\" []\nallow write db App \"target_tbl\" []\nallow write file \"sibling.csv\" []\n",
    )?;
    fs::write(
        &rb_lock,
        "database App sqlite\ntable \"target_tbl\" {\n  row []\n  order []\n  dept: text [trusted]\n  item_id: bigint []\n  score: bigint []\n  key(.dept, .item_id)\n}\nfile \"dup.csv\" {\n  row []\n  order []\n  dept: text [trusted]\n  item_id: bigint []\n  score: bigint []\n  key(.dept, .item_id)\n}\n",
    )?;
    fs::write(
        &rb_src,
        "schema Row {\n  dept: Text\n  item_id: Int\n  score: Int\n  key(.dept, .item_id)\n}\nsource s = file(\"dup.csv\") as Row\npipeline p = s.ok\nsink db_s = db_upsert(App, \"target_tbl\", key: .dept, .item_id) from p\nsink sib_s = file(\"sibling.csv\", sanitize_formulas: true) from p\n",
    )?;
    let mut csv_dup = String::from("dept,item_id,score\n");
    for idx in 0..2100 {
        csv_dup.push_str(&format!("batch,{idx},{idx}\n"));
    }
    csv_dup.push_str("batch,5,9999\n");
    fs::write(tmp.path.join("dup.csv"), csv_dup)?;

    let rb_out = run_cmd(
        &[
            "run",
            "--root",
            tmp.path.to_str().ok_or("non-utf8")?,
            "--policy",
            rb_pol.to_str().ok_or("non-utf8")?,
            "--lock",
            rb_lock.to_str().ok_or("non-utf8")?,
            "--db",
            &format!("App={}", db_path.display()),
            rb_src.to_str().ok_or("non-utf8")?,
        ],
        &tmp.path,
        &[],
    )?;
    let _ = assert_err(&rb_out, "multi-batch duplicate db_upsert rollback")?;
    assert!(!tmp.path.join("sibling.csv").exists());

    for entry in fs::read_dir(&tmp.path)? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        assert!(!name.starts_with(".dana.tmp."), "leaked temp file {name}");
    }

    let mut after_rb = Vec::new();
    {
        let conn = SqliteConn::open_nofollow(
            db_path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadOnly,
        )?;
        let mut stmt =
            conn.prepare("SELECT dept, item_id, score FROM target_tbl ORDER BY dept, item_id")?;
        while stmt.step()? == StepResult::Row {
            after_rb.push((
                stmt.column_text(0)?,
                stmt.column_int64(1),
                stmt.column_int64(2),
            ));
        }
    }
    assert_eq!(after_rb, rows);

    #[cfg(unix)]
    {
        fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o644))?;
        let bad_mode = run_cmd(
            &[
                "run",
                "--allow-export",
                "--root",
                tmp.path.to_str().ok_or("non-utf8")?,
                "--policy",
                up_pol.to_str().ok_or("non-utf8")?,
                "--lock",
                up_lock.to_str().ok_or("non-utf8")?,
                "--db",
                &format!("App={}", db_path.display()),
                "--secret-file",
                &format!("hmac_key={}", sec_file.display()),
                up_src.to_str().ok_or("non-utf8")?,
            ],
            &tmp.path,
            &[],
        )?;
        let mode_err = assert_err(&bad_mode, "0644 secret file")?;
        assert!(mode_err.contains("insecure permissions"), "err={mode_err}");

        fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o600))?;
        fs::write(&sec_file, "too_short_secret")?;
        let short_out = run_cmd(
            &[
                "run",
                "--allow-export",
                "--root",
                tmp.path.to_str().ok_or("non-utf8")?,
                "--policy",
                up_pol.to_str().ok_or("non-utf8")?,
                "--lock",
                up_lock.to_str().ok_or("non-utf8")?,
                "--db",
                &format!("App={}", db_path.display()),
                "--secret-file",
                &format!("hmac_key={}", sec_file.display()),
                up_src.to_str().ok_or("non-utf8")?,
            ],
            &tmp.path,
            &[],
        )?;
        let short_err = assert_err(&short_out, "short secret")?;
        assert!(short_err.contains("32 bytes"), "err={short_err}");
    }
    Ok(())
}
