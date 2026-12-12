#![forbid(unsafe_code)]

use dana_core::frontend::check_source;
use dana_core::host::lock::parse_lock;
use dana_core::host::policy::parse_policy;
use dana_core::ir::{Payload, Source, Value};
use dana_exec::ffi::{SecretBuf, SqliteConn, SqliteOpenMode};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::runtime::{RunConfig, run_with_config_opts};
use dana_exec::vm::batch::ColumnBatch;
use dana_exec::vm::optimize::ParquetScanOpt;
use dana_exec::vm::{
    LiveHost, LiveSinkWriter, PushFlow, SourceCallbacks, VmError, execute_live_program,
};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::{self, Cursor, Read};
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dana_slice1g_perf_{tag}_{}_{id}",
            std::process::id()
        ));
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

struct CountingBatchHost {
    total_batches: usize,
    rows_per_batch: usize,
    batches_pushed: Cell<usize>,
    out_rows: Rc<RefCell<Vec<Vec<Value>>>>,
}

struct CollectSink(Rc<RefCell<Vec<Vec<Value>>>>);

impl LiveSinkWriter for CollectSink {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        self.0.borrow_mut().extend(batch.to_rows());
        Ok(())
    }

    fn finish(self: Box<Self>) -> Result<(), VmError> {
        Ok(())
    }
}

impl LiveHost for CountingBatchHost {
    fn read_source(
        &self,
        _source_idx: usize,
        source: &Source,
        _opt: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        let Some(on_ok) = callbacks.on_ok else {
            return Ok(());
        };
        for bi in 0..self.total_batches {
            let mut rows = Vec::with_capacity(self.rows_per_batch);
            for r in 0..self.rows_per_batch {
                let id = (bi * self.rows_per_batch + r + 1) as i64;
                rows.push(vec![
                    Value(source.columns[0].ty, Payload::Int(id)),
                    Value(source.columns[1].ty, Payload::Int(2)),
                ]);
            }
            let mut batches =
                ColumnBatch::from_rows(&source.ty.1.fields, &rows, self.rows_per_batch);
            self.batches_pushed.set(self.batches_pushed.get() + 1);
            if let Some(b) = batches.pop()
                && on_ok(b)? == PushFlow::Done
            {
                break;
            }
        }
        Ok(())
    }

    fn open_sink(&mut self, _sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        Ok(Box::new(CollectSink(Rc::clone(&self.out_rows))))
    }

    fn secret(&self, _key_name: &str) -> Option<Rc<SecretBuf>> {
        None
    }
}

struct CountingReader {
    inner: Cursor<Vec<u8>>,
    bytes_read: Rc<Cell<usize>>,
}

impl Read for CountingReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.bytes_read.set(self.bytes_read.get() + n);
        Ok(n)
    }
}

#[test]
fn sound_limit_cancels_db_upstream_but_scans_hostile_files_to_eof() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"database App postgres
table "big" {
  row []
  order []
  id: bigint []
  y: bigint []
}
file "big.csv" {
  row []
  order []
  id: bigint []
  y: bigint []
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read db App "big" []
allow read file "big.csv" []
"#,
    )?;

    for (prog_src, expected_len) in [
        (
            r#"schema Row { id: Int y: Int }
source s = db(App, "big") as Row
pipeline p = s |> where(.id > 0) |> select(.id) |> limit(5)
sink out = stdout from p
"#,
            5usize,
        ),
        (
            r#"schema Row { id: Int y: Int }
source s = db(App, "big") as Row
pipeline p = s |> limit(0)
sink out = stdout from p
"#,
            0usize,
        ),
        (
            r#"schema Row { id: Int y: Int }
source s = db(App, "big") as Row
pipeline p = s |> limit(5) |> derive(q: 100 / .y)
sink out = stdout from p
"#,
            5usize,
        ),
    ] {
        let unit = check_source(prog_src.as_bytes(), &policy, Some(&lock))
            .map_err(|d| d.render(Some(prog_src)))?;
        let out_rows = Rc::new(RefCell::new(Vec::new()));
        let mut host = CountingBatchHost {
            total_batches: 50,
            rows_per_batch: 64,
            batches_pushed: Cell::new(0),
            out_rows: Rc::clone(&out_rows),
        };
        execute_live_program(&unit.program, &mut host, 64)
            .map_err(|e| format!("vm failed: {e:?}"))?;
        assert_eq!(out_rows.borrow().len(), expected_len);
        assert_eq!(
            host.batches_pushed.get(),
            1,
            "sound DB limit must stop after first batch"
        );
    }

    let file_unit = check_source(
        br#"schema Row { id: Int y: Int }
source s = file("big.csv") as Row
pipeline p = s.ok |> limit(5)
sink out = stdout from p
"#,
        &policy,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let file_out = Rc::new(RefCell::new(Vec::new()));
    let mut file_host = CountingBatchHost {
        total_batches: 50,
        rows_per_batch: 64,
        batches_pushed: Cell::new(0),
        out_rows: Rc::clone(&file_out),
    };
    execute_live_program(&file_unit.program, &mut file_host, 64)
        .map_err(|e| format!("vm failed: {e:?}"))?;
    assert_eq!(file_out.borrow().len(), 5);
    assert_eq!(
        file_host.batches_pushed.get(),
        50,
        "hostile file sources must scan to EOF even under limit"
    );

    let mut csv_data = String::from("id,y\n");
    for i in 1..=25_000 {
        csv_data.push_str(&format!("{i},2\n"));
    }
    let total_bytes = csv_data.len();
    let unit = check_source(
        br#"schema Row { id: Int y: Int }
source s = file("big.csv") as Row
pipeline p = s.ok |> limit(5)
sink out = stdout from p
"#,
        &policy,
        Some(&lock),
    )
    .map_err(|d| d.render(None))?;
    let bytes_read = Rc::new(Cell::new(0usize));
    let reader = CountingReader {
        inner: Cursor::new(csv_data.into_bytes()),
        bytes_read: Rc::clone(&bytes_read),
    };
    let mut seen_batches = 0usize;
    let mut on_ok = |_b: ColumnBatch| -> Result<PushFlow, String> {
        seen_batches += 1;
        Ok(PushFlow::Done)
    };
    let mut on_bad = |_b: ColumnBatch| -> Result<(), String> { Ok(()) };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: false,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    stream_csv_source(reader, &unit.program.sources[0], b',', 256, &mut sinks)?;
    assert_eq!(seen_batches, 1);
    assert!(
        bytes_read.get() < total_bytes / 2,
        "CSV reader should stop well before EOF (read {} / {total_bytes} bytes)",
        bytes_read.get()
    );
    Ok(())
}

#[test]
fn unsound_limit_preserves_full_scan_for_keys_fallible_ops_bad_arm_and_sqlite_admission()
-> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("unsound_limit")?;

    let mut dup_csv = String::from("id,y\n");
    for i in 1..=4500 {
        let id = if i == 4000 { 1 } else { i };
        dup_csv.push_str(&format!("{id},2\n"));
    }
    fs::write(dir.0.join("dup.csv"), dup_csv)?;

    let mut div0_csv = String::from("id,y\n");
    for i in 1..=4500 {
        let y = if i == 4000 { 0 } else { 2 };
        div0_csv.push_str(&format!("{i},{y}\n"));
    }
    fs::write(dir.0.join("div0.csv"), div0_csv)?;

    let mut bad_csv = String::from("id,y\n");
    for i in 1..=4500 {
        if i == 4000 {
            bad_csv.push_str("not_an_int,2\n");
        } else {
            bad_csv.push_str(&format!("{i},2\n"));
        }
    }
    fs::write(dir.0.join("bad.csv"), bad_csv)?;

    let lock = parse_lock(
        br#"file "bad.csv" {
  row []
  order []
  id: bigint []
  y: bigint []
}
file "div0.csv" {
  row []
  order []
  id: bigint []
  y: bigint []
}
file "dup.csv" {
  row []
  order []
  id: bigint []
  y: bigint []
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        br#"allow read file "dup.csv" []
allow read file "div0.csv" []
allow read file "bad.csv" []
"#,
    )?;

    let dup_job = dir.0.join("dup.dana");
    fs::write(
        &dup_job,
        r#"schema Row { id: Int y: Int key(.id) }
source s = file("dup.csv") as Row
pipeline p = s.ok |> limit(5)
sink out = stdout from p
"#,
    )?;
    let dup_err = run_with_config_opts(
        &RunConfig {
            file: dup_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )
    .err()
    .ok_or("duplicate key past limit(5) must still fail")?;
    assert!(dup_err.contains("duplicate"), "{dup_err}");

    for (name, body) in [
        (
            "derive_div0.dana",
            r#"schema Row { id: Int y: Int }
source s = file("div0.csv") as Row
pipeline p = s.ok |> derive(q: 100 / .y) |> limit(5)
sink out = stdout from p
"#,
        ),
        (
            "where_div0.dana",
            r#"schema Row { id: Int y: Int }
source s = file("div0.csv") as Row
pipeline p = s.ok |> where((100 / .y) > 0) |> limit(5)
sink out = stdout from p
"#,
        ),
    ] {
        let job = dir.0.join(name);
        fs::write(&job, body)?;
        let err = run_with_config_opts(
            &RunConfig {
                file: job,
                policy: policy.clone(),
                lock: Some(lock.clone()),
                root: Some(dir.0.clone()),
                db_bindings: BTreeMap::new(),
                secret_files: BTreeMap::new(),
                params: BTreeMap::new(),
                allow_export: false,
                parquet_compression: ParquetCompression::Zstd,
            },
            true,
        )
        .err()
        .ok_or(format!("{name}: fallible op before limit(5) must fail"))?;
        assert!(err.contains("arithmetic"), "{name}: {err}");
    }

    let after_limit_job = dir.0.join("after_limit.dana");
    fs::write(
        &after_limit_job,
        r#"schema Row { id: Int y: Int }
source s = file("div0.csv") as Row
pipeline p = s.ok |> limit(5) |> derive(q: 100 / .y)
sink out = stdout from p
"#,
    )?;
    let after_out = run_with_config_opts(
        &RunConfig {
            file: after_limit_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )?;
    assert!(after_out.contains("1,2,50"), "{after_out}");
    assert!(after_out.contains("5,2,50"), "{after_out}");
    assert!(!after_out.contains("6,2,50"), "{after_out}");

    let bad_job = dir.0.join("bad_arm.dana");
    fs::write(
        &bad_job,
        r#"schema Row { id: Int y: Int }
source s = file("bad.csv") as Row
pipeline p = s.ok |> limit(5)
sink ok_out = stdout from p
sink bad_out = stdout from s.bad
"#,
    )?;
    let bad_out = run_with_config_opts(
        &RunConfig {
            file: bad_job,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: Some(dir.0.clone()),
            db_bindings: BTreeMap::new(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        },
        true,
    )?;
    assert!(
        bad_out.contains("4000,id,decode"),
        "bad row past limit(5) must still be quarantined: {bad_out}"
    );

    let db_path = dir.0.join("admit.sqlite");
    let conn = SqliteConn::open_nofollow(
        db_path.to_str().ok_or("utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch("CREATE TABLE nums (id BIGINT NOT NULL, y BIGINT NOT NULL); BEGIN;")?;
    for i in 1..=4500i64 {
        if i == 4000 {
            conn.execute_batch("INSERT INTO nums VALUES (4000, 'corrupt_cell');")?;
        } else {
            conn.execute_batch(&format!("INSERT INTO nums VALUES ({i}, 2);"))?;
        }
    }
    conn.execute_batch("COMMIT;")?;
    drop(conn);

    let db_lock = parse_lock(
        br#"database App sqlite
table "nums" {
  row []
  order []
  id: bigint []
  y: bigint []
}
"#,
    )?;
    let db_policy = parse_policy(br#"allow read db App "nums" []"#)?;
    let db_job = dir.0.join("sqlite_limit.dana");
    fs::write(
        &db_job,
        r#"schema Num { id: Int y: Int }
source s = db(App, "nums") as Num
pipeline p = s |> limit(5)
sink out = stdout from p
"#,
    )?;
    let db_cfg = RunConfig {
        file: db_job,
        policy: db_policy,
        lock: Some(db_lock),
        root: None,
        db_bindings: BTreeMap::from([("App".into(), db_path.to_string_lossy().into_owned())]),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    for pushdown in [false, true] {
        let err = run_with_config_opts(&db_cfg, pushdown)
            .err()
            .ok_or(format!(
                "SQLite corrupt cell past limit(5) must fail (pushdown={pushdown})"
            ))?;
        assert!(err.contains("expected INTEGER"), "{err}");
    }
    Ok(())
}
