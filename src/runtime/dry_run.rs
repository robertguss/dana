#![forbid(unsafe_code)]

use crate::db::postgres::{PostgresClient, stream_postgres_source, stream_postgres_sql_group};
use crate::db::sqlite::{
    decode_sqlite_cell, map_sqlite_err, stream_sqlite_source, verify_sqlite_table_lock,
};
use crate::db::sqlite_ext::stream_sqlite_sql_group;
use crate::db::{
    DbBinding, is_postgres_uri, parse_postgres_uri, quote_pg_table_ref, quote_sql_ident,
};
use crate::ffi::{SecretBuf, SqliteConn, SqliteOpenMode, StepResult};
use crate::formats::compress::StreamDecoder;
use crate::formats::csv::stream_csv_source;
use crate::formats::fs_safe::{HostFs, read_private_secret_file, resolve_host_sqlite_path};
use crate::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use crate::formats::parquet::reader::stream_parquet_source;
use crate::formats::{
    ExactKeySet, FileFormat, StreamSinks, detect_file_format, encode_payload_key,
};
use crate::frontend::check_source;
use crate::host::lock::{DbEngine, EntryLock, SchemaLock};
use crate::host::sanitize_display;
use crate::ir::integrity::job_outcome;
use crate::ir::{
    Adapter, Destination, Op, Payload, Program, ScalarTy, Sink, Source, TagSet, Value,
};
use crate::oracle::observer::render as observer_render;
use crate::plan::{PlanAnalysis, SqlGroup, analyze_program};
use crate::runtime::args::{
    RunConfig, collect_env_bindings, collect_env_secrets, lookup_env_binding, lookup_env_secret,
    parse_run_args,
};
use crate::vm::batch::{ColumnBatch, DEFAULT_BATCH_SIZE, batches_to_rows};
use crate::vm::optimize::ParquetScanOpt;
use crate::vm::stream::VmError;
use crate::vm::{LiveHost, LiveSinkWriter, SourceCallbacks, execute_live_program};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufReader, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;

const MAX_PREVIEW_ROWS: usize = 50;
pub const PROTECTED_DRY_RUN_ACK: &str = "dry-run: protected transcript withheld\n";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DryRunUpsertDiff {
    pub inserts: usize,
    pub updates: usize,
    pub unchanged: usize,
}

pub fn dry_run_cli(rest: &[String]) -> Result<(), String> {
    if rest.iter().any(|a| a == "--allow-export") {
        return Err("--allow-export is only accepted by 'dana run'".into());
    }
    let cfg = parse_run_args(rest)?;
    let out = dry_run_with_config(&cfg)?;
    io::stdout()
        .write_all(out.as_bytes())
        .map_err(|e| format!("write error: {e}"))
}

pub fn dry_run_with_config(cfg: &RunConfig) -> Result<String, String> {
    if cfg.allow_export {
        return Err("--allow-export is not permitted on dry-run".into());
    }
    let bytes = fs::read(&cfg.file)
        .map_err(|e| format!("failed to read file {}: {e}", cfg.file.display()))?;
    let unit = check_source(&bytes, &cfg.policy, cfg.lock.as_ref()).map_err(|d| {
        let txt = std::str::from_utf8(&bytes).ok();
        d.render(txt)
    })?;

    validate_dry_run_static(&unit.program, cfg)?;
    let is_protected = !job_outcome(&unit.program).within(&Vec::new());

    let exec_res = execute_dry_run(cfg, &unit.program);
    if is_protected {
        return Ok(PROTECTED_DRY_RUN_ACK.to_owned());
    }
    match exec_res {
        Ok(rendered) => Ok(rendered),
        Err(msg) => Err(sanitize_display(&msg)),
    }
}

fn validate_dry_run_static(program: &Program, cfg: &RunConfig) -> Result<(), String> {
    let lock = cfg.lock.as_ref();
    let env_dbs = collect_env_bindings("DANA_DB_");
    let check_db = |conn: &str, label: &str| -> Result<(), String> {
        let lock = lock.ok_or_else(|| format!("{label} requires schema.lock"))?;
        let sec = lock
            .databases
            .get(conn)
            .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
        let has_cli = cfg.db_bindings.contains_key(conn);
        let has_env = lookup_env_binding(&env_dbs, conn)?.is_some();
        if !has_cli && !has_env {
            let kind = match sec.engine {
                DbEngine::Sqlite => "SQLite path",
                DbEngine::Postgres => "PostgreSQL URI",
            };
            return Err(format!(
                "missing host {kind} for database '{conn}' (pass --db {conn}=... or set DANA_DB_{conn})"
            ));
        }
        Ok(())
    };

    for src in &program.1 {
        match &src.1.0 {
            Adapter::Https(host, path, ..) => {
                return Err(format!(
                    "live HTTPS source '{host}{path}' is unsupported in Phase 4 (deferred to Phase 5)"
                ));
            }
            Adapter::Db(conn, table) => {
                check_db(conn, &format!("database source '{conn}.{table}'"))?;
            }
            Adapter::File(rel) => {
                let _ = detect_file_format(rel)?;
            }
        }
    }
    for sink in &program.3 {
        match &sink.1.0 {
            Destination::DbUpsert(conn, table, _) => {
                check_db(conn, &format!("db_upsert target '{conn}.{table}'"))?;
            }
            Destination::File(rel, ..) => {
                let _ = detect_file_format(rel)?;
            }
            Destination::Stdout => {}
        }
    }
    Ok(())
}

struct DryRunHost<'a> {
    fs_host: Option<HostFs>,
    lock: Option<&'a SchemaLock>,
    db_resolved: BTreeMap<String, DbBinding>,
    secrets: BTreeMap<String, Rc<SecretBuf>>,
    plan_analysis: PlanAnalysis,
    collected: Rc<RefCell<Vec<Vec<ColumnBatch>>>>,
}

struct MemorySinkWriter {
    sink_idx: usize,
    collected: Rc<RefCell<Vec<Vec<ColumnBatch>>>>,
    batches: Vec<ColumnBatch>,
}

impl LiveSinkWriter for MemorySinkWriter {
    fn write_batch(&mut self, batch: &ColumnBatch) -> Result<(), VmError> {
        if !batch.is_empty() {
            self.batches.push(batch.clone());
        }
        Ok(())
    }

    fn finish(mut self: Box<Self>) -> Result<(), VmError> {
        let mut guard = self.collected.borrow_mut();
        if let Some(slot) = guard.get_mut(self.sink_idx) {
            *slot = std::mem::take(&mut self.batches);
        }
        Ok(())
    }
}

fn execute_dry_run(cfg: &RunConfig, program: &Program) -> Result<String, String> {
    let env_dbs = collect_env_bindings("DANA_DB_");
    let env_secrets = collect_env_secrets();

    let mut db_names: BTreeSet<String> = BTreeSet::new();
    let mut need_secrets: BTreeSet<String> = BTreeSet::new();
    let mut has_file_source = false;

    for src in &program.1 {
        match &src.1.0 {
            Adapter::Db(conn, _) => {
                db_names.insert(conn.clone());
            }
            Adapter::File(_) => has_file_source = true,
            Adapter::Https(..) => {}
        }
    }
    for sink in &program.3 {
        if let Destination::DbUpsert(conn, ..) = &sink.1.0 {
            db_names.insert(conn.clone());
        }
    }
    for plan in &program.2 {
        if let Op::Pseudonymize(_, _, key, _) = &plan.1 {
            need_secrets.insert(key.clone());
        }
    }

    let mut secrets: BTreeMap<String, Rc<SecretBuf>> = BTreeMap::new();
    for (k, path) in &cfg.secret_files {
        if lookup_env_secret(&env_secrets, k)?.is_some() {
            return Err(format!(
                "conflicting --secret-file and DANA_SECRET_* binding for '{k}'"
            ));
        }
        let (raw, _) = read_private_secret_file(path)?;
        secrets.insert(k.clone(), Rc::new(SecretBuf::new(raw)));
    }
    for key in &need_secrets {
        if !secrets.contains_key(key)
            && let Some(val) = lookup_env_secret(&env_secrets, key)?
        {
            secrets.insert(key.clone(), Rc::new(SecretBuf::new(val.to_vec())));
        }
        let sec = secrets
            .get(key)
            .ok_or_else(|| format!("missing runtime secret '{key}'"))?;
        if sec.len() < 32 {
            return Err(format!(
                "runtime secret '{key}' must be at least 32 bytes for pseudonymize"
            ));
        }
    }

    let mut db_resolved: BTreeMap<String, DbBinding> = BTreeMap::new();
    for conn in &db_names {
        let engine = cfg
            .lock
            .as_ref()
            .and_then(|l| l.databases.get(conn))
            .map(|d| d.engine)
            .ok_or_else(|| format!("database '{conn}' missing from schema.lock"))?;
        let cli_spec = cfg.db_bindings.get(conn);
        let env_spec = lookup_env_binding(&env_dbs, conn)?;
        match engine {
            DbEngine::Sqlite => {
                let raw_path = match (cli_spec, env_spec) {
                    (Some(c), Some(e)) => {
                        let c_res = resolve_host_sqlite_path(&PathBuf::from(c))?.0;
                        let e_res = resolve_host_sqlite_path(&PathBuf::from(&e))?.0;
                        if c_res != e_res {
                            return Err(format!(
                                "conflicting --db and DANA_DB_* binding for '{conn}'"
                            ));
                        }
                        PathBuf::from(c)
                    }
                    (Some(c), None) => PathBuf::from(c),
                    (None, Some(e)) => PathBuf::from(e),
                    (None, None) => {
                        return Err(format!("missing host SQLite path for database '{conn}'"));
                    }
                };
                if is_postgres_uri(&raw_path.to_string_lossy()) {
                    return Err(format!(
                        "database '{conn}' is locked as sqlite but bound to a PostgreSQL URI"
                    ));
                }
                let (resolved, _) = resolve_host_sqlite_path(&raw_path)?;
                db_resolved.insert(conn.clone(), DbBinding::SqlitePath(PathBuf::from(resolved)));
            }
            DbEngine::Postgres => {
                let uri = match (cli_spec, env_spec) {
                    (Some(c), Some(e)) => {
                        let cu = parse_postgres_uri(c)?;
                        let eu = parse_postgres_uri(&e)?;
                        if cu != eu {
                            return Err(format!(
                                "conflicting --db and DANA_DB_* binding for '{conn}'"
                            ));
                        }
                        cu
                    }
                    (Some(c), None) => parse_postgres_uri(c)?,
                    (None, Some(e)) => parse_postgres_uri(&e)?,
                    (None, None) => {
                        return Err(format!("missing host PostgreSQL URI for database '{conn}'"));
                    }
                };
                db_resolved.insert(conn.clone(), DbBinding::PostgresUri(uri));
            }
        }
    }

    let fs_host = match &cfg.root {
        Some(root_dir) => Some(HostFs::new(root_dir)?),
        None if has_file_source => {
            return Err("file sources require --root DIR or DANA_ROOT environment variable".into());
        }
        None => None,
    };

    let plan_analysis = analyze_program(program, cfg.lock.as_ref());
    let collected = Rc::new(RefCell::new(vec![Vec::new(); program.3.len()]));
    let mut host = DryRunHost {
        fs_host,
        lock: cfg.lock.as_ref(),
        db_resolved,
        secrets,
        plan_analysis,
        collected: Rc::clone(&collected),
    };

    execute_live_program(program, &mut host, DEFAULT_BATCH_SIZE).map_err(VmError::into_message)?;

    let empty_clearance = Vec::new();
    let collected_ref = collected.borrow();
    let mut out = String::new();
    for (si, sink) in program.3.iter().enumerate() {
        let rows = batches_to_rows(&collected_ref[si]);
        let diff = if let Destination::DbUpsert(conn, table, keys) = &sink.1.0 {
            let binding = host
                .db_resolved
                .get(conn)
                .ok_or_else(|| format!("missing DB binding for '{conn}'"))?;
            let entry_lock = cfg
                .lock
                .as_ref()
                .and_then(|l| l.lookup_db(conn, table))
                .ok_or_else(|| format!("missing schema.lock entry for '{conn}.{table}'"))?;
            let can_show_diff = sink.1.1.1.within(&empty_clearance)
                && sink.1.1.4.within(&empty_clearance)
                && entry_lock.row.is_empty()
                && entry_lock.columns.iter().all(|c| c.tags.is_empty())
                && sink.1.1.0.iter().all(|f| f.2.within(&empty_clearance));
            if can_show_diff {
                Some(compute_readonly_upsert_diff(
                    binding, table, entry_lock, sink, keys, &rows,
                )?)
            } else {
                None
            }
        } else {
            None
        };
        out.push_str(&render_sink_preview(
            sink,
            &rows,
            &empty_clearance,
            diff.as_ref(),
        ));
    }
    Ok(out)
}

pub fn render_sink_preview(
    sink: &Sink,
    rows: &[Vec<Value>],
    clearance: &TagSet,
    diff: Option<&DryRunUpsertDiff>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "== {} ==", sanitize_display(&sink.0));
    let owned_rows = rows.to_vec();
    let Some(rendered_rows) = observer_render(&sink.1.1, &owned_rows, clearance, true) else {
        out.push_str("[WITHHELD]\n");
        return out;
    };
    if let Some(d) = diff {
        let _ = writeln!(
            out,
            "diff: inserts={} updates={} unchanged={}",
            d.inserts, d.updates, d.unchanged
        );
    } else if matches!(sink.1.0, Destination::DbUpsert(..)) {
        out.push_str("diff: [WITHHELD]\n");
    }
    let _ = writeln!(out, "rows: {}", rendered_rows.len());
    for line in rendered_rows.iter().take(MAX_PREVIEW_ROWS) {
        let _ = writeln!(out, "{line}");
    }
    if rendered_rows.len() > MAX_PREVIEW_ROWS {
        let _ = writeln!(
            out,
            "... ({} more rows omitted)",
            rendered_rows.len() - MAX_PREVIEW_ROWS
        );
    }
    out
}

fn compute_readonly_upsert_diff(
    binding: &DbBinding,
    table: &str,
    lock: &EntryLock,
    sink: &Sink,
    keys: &[String],
    incoming: &[Vec<Value>],
) -> Result<DryRunUpsertDiff, String> {
    let fields = &sink.1.1.0;
    let key_indices: Vec<usize> = keys
        .iter()
        .map(|k| {
            fields
                .iter()
                .position(|f| f.0 == *k)
                .ok_or_else(|| format!("db_upsert key '{k}' missing from sink"))
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut seen_incoming = ExactKeySet::new();
    for r in incoming {
        if !seen_incoming.insert_payloads(key_indices.iter().map(|&ci| &r[ci].1)) {
            return Err("duplicate key in db_upsert input".into());
        }
    }

    let existing_rows = read_existing_target_rows_readonly(binding, table, lock, fields)?;
    let mut existing_by_key: HashMap<Vec<u8>, Vec<Payload>> =
        HashMap::with_capacity(existing_rows.len());
    for er in existing_rows {
        let mut kbuf = Vec::new();
        for &ki in &key_indices {
            encode_payload_key(&er[ki], &mut kbuf);
        }
        existing_by_key.insert(kbuf, er);
    }

    let mut inserts = 0usize;
    let mut updates = 0usize;
    let mut unchanged = 0usize;
    let mut kbuf = Vec::new();
    for r in incoming {
        kbuf.clear();
        for &ki in &key_indices {
            encode_payload_key(&r[ki].1, &mut kbuf);
        }
        match existing_by_key.get(&kbuf) {
            None => inserts += 1,
            Some(prev) => {
                let same = prev.len() == r.len() && prev.iter().zip(r).all(|(a, b)| a == &b.1);
                if same {
                    unchanged += 1;
                } else {
                    updates += 1;
                }
            }
        }
    }

    Ok(DryRunUpsertDiff {
        inserts,
        updates,
        unchanged,
    })
}

fn read_existing_target_rows_readonly(
    binding: &DbBinding,
    table: &str,
    lock: &EntryLock,
    fields: &[crate::ir::Field],
) -> Result<Vec<Vec<Payload>>, String> {
    let cols_quoted: Vec<String> = fields
        .iter()
        .map(|f| quote_sql_ident(&f.0))
        .collect::<Result<Vec<_>, _>>()?;
    let tys: Vec<ScalarTy> = fields.iter().map(|f| f.1).collect();

    match binding {
        DbBinding::SqlitePath(path) => {
            read_sqlite_target_readonly(path, table, lock, &cols_quoted, &tys)
        }
        DbBinding::PostgresUri(uri) => {
            let mut client = PostgresClient::connect(uri)?;
            client.execute("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY", &[])?;
            let res = (|| {
                client.verify_table_lock(table, lock)?;
                let qtbl = quote_pg_table_ref(table)?;
                let sql = format!("SELECT {} FROM {qtbl}", cols_quoted.join(", "));
                let mut rows = Vec::new();
                client.query_batches(&sql, &[], &tys, &mut |batch| {
                    for r in 0..batch.len {
                        let row: Vec<Payload> =
                            batch.cols.iter().map(|c| c.get_payload(r)).collect();
                        rows.push(row);
                    }
                    Ok(())
                })?;
                Ok(rows)
            })();
            let _ = client.execute("ROLLBACK", &[]);
            res
        }
    }
}

fn read_sqlite_target_readonly(
    path: &Path,
    table: &str,
    lock: &EntryLock,
    cols_quoted: &[String],
    tys: &[ScalarTy],
) -> Result<Vec<Vec<Payload>>, String> {
    let (resolved, _) = resolve_host_sqlite_path(path)?;
    let conn =
        SqliteConn::open_nofollow(&resolved, SqliteOpenMode::ReadOnly).map_err(map_sqlite_err)?;
    conn.execute_batch("PRAGMA query_only = ON; BEGIN DEFERRED;")
        .map_err(map_sqlite_err)?;
    let res = (|| {
        verify_sqlite_table_lock(&conn, table, lock)?;
        conn.set_read_authorizer(true).map_err(map_sqlite_err)?;
        let qtbl = quote_sql_ident(table)?;
        let sql = format!("SELECT {} FROM {qtbl}", cols_quoted.join(", "));
        let mut stmt = conn.prepare(&sql).map_err(map_sqlite_err)?;
        let mut rows = Vec::new();
        while stmt.step().map_err(map_sqlite_err)? == StepResult::Row {
            let mut row = Vec::with_capacity(tys.len());
            for (ci, &ty) in tys.iter().enumerate() {
                let cname = stmt.column_name(ci).unwrap_or_else(|| format!("col_{ci}"));
                row.push(decode_sqlite_cell(&stmt, ci, &cname, ty)?);
            }
            rows.push(row);
        }
        Ok(rows)
    })();
    let _ = conn.set_read_authorizer(false);
    let _ = conn.execute_batch("ROLLBACK;");
    res
}

impl LiveHost for DryRunHost<'_> {
    fn read_source(
        &self,
        _source_idx: usize,
        source: &Source,
        opt: &ParquetScanOpt,
        callbacks: SourceCallbacks<'_>,
    ) -> Result<(), VmError> {
        let cb_err: RefCell<Option<VmError>> = RefCell::new(None);
        let mut on_ok = callbacks.on_ok;
        let mut on_bad = callbacks.on_bad;
        let collect_ok = on_ok.is_some();
        let collect_bad = on_bad.is_some();

        let mut forward_ok = |batch: ColumnBatch| -> Result<(), String> {
            if let Some(ref mut cb) = on_ok
                && let Err(e) = cb(batch)
            {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
        };
        let mut forward_bad = |batch: ColumnBatch| -> Result<(), String> {
            if let Some(ref mut cb) = on_bad
                && let Err(e) = cb(batch)
            {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
        };
        let mut sinks = StreamSinks {
            collect_ok,
            collect_bad,
            on_ok: &mut forward_ok,
            on_bad: &mut forward_bad,
        };

        let res = match &source.1.0 {
            Adapter::File(rel) => {
                let host = self
                    .fs_host
                    .as_ref()
                    .ok_or_else(|| VmError::Host("missing --root directory".into()))?;
                read_file_source_ro(host, rel, source, opt, &mut sinks)
            }
            Adapter::Db(conn, table) => {
                let Some(binding) = self.db_resolved.get(conn) else {
                    return Err(VmError::Host(format!("missing DB binding for '{conn}'")));
                };
                let Some(entry_lock) = self.lock.and_then(|l| l.lookup_db(conn, table)) else {
                    return Err(VmError::Host(format!(
                        "missing schema.lock entry for '{conn}.{table}'"
                    )));
                };
                match binding {
                    DbBinding::SqlitePath(db_path) => stream_sqlite_source(
                        db_path,
                        DbEngine::Sqlite,
                        table,
                        entry_lock,
                        source,
                        sinks.on_ok,
                    ),
                    DbBinding::PostgresUri(uri) => {
                        stream_postgres_source(uri, table, entry_lock, source, sinks.on_ok)
                    }
                }
            }
            Adapter::Https(host, path, ..) => Err(format!(
                "live HTTPS source '{host}{path}' is unsupported in Phase 4"
            )),
        };

        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }

    fn open_sink(&mut self, sink_idx: usize) -> Result<Box<dyn LiveSinkWriter>, VmError> {
        Ok(Box::new(MemorySinkWriter {
            sink_idx,
            collected: Rc::clone(&self.collected),
            batches: Vec::new(),
        }))
    }

    fn secret(&self, key_name: &str) -> Option<Rc<SecretBuf>> {
        self.secrets.get(key_name).cloned()
    }

    fn sql_plan(&self) -> Option<&PlanAnalysis> {
        Some(&self.plan_analysis)
    }

    fn execute_sql_group(
        &self,
        group: &SqlGroup,
        on_batch: &mut dyn FnMut(ColumnBatch) -> Result<(), VmError>,
    ) -> Result<(), VmError> {
        let Some(binding) = self.db_resolved.get(&group.db_conn) else {
            return Err(VmError::Host(format!(
                "missing DB binding for '{}'",
                group.db_conn
            )));
        };
        let mut locks: Vec<(&str, &EntryLock)> = Vec::with_capacity(group.tables.len());
        for (tbl, _) in &group.tables {
            let entry_lock = self
                .lock
                .and_then(|l| l.lookup_db(&group.db_conn, tbl))
                .ok_or_else(|| {
                    VmError::Host(format!(
                        "missing schema.lock entry for '{}.{tbl}'",
                        group.db_conn
                    ))
                })?;
            locks.push((tbl.as_str(), entry_lock));
        }

        let cb_err: RefCell<Option<VmError>> = RefCell::new(None);
        let mut forward = |batch: ColumnBatch| -> Result<(), String> {
            if let Err(e) = on_batch(batch) {
                let msg = e.clone().into_message();
                *cb_err.borrow_mut() = Some(e);
                return Err(msg);
            }
            Ok(())
        };

        let res = match binding {
            DbBinding::SqlitePath(db_path) => {
                stream_sqlite_sql_group(db_path, &locks, group, &mut forward)
            }
            DbBinding::PostgresUri(uri) => {
                stream_postgres_sql_group(uri, &locks, group, &mut forward)
            }
        };
        match res {
            Ok(()) => Ok(()),
            Err(msg) => Err(cb_err.into_inner().unwrap_or(VmError::Host(msg))),
        }
    }
}

fn read_file_source_ro<FOk, FBad>(
    fs_host: &HostFs,
    rel: &str,
    source: &Source,
    opt: &ParquetScanOpt,
    sinks: &mut StreamSinks<'_, FOk, FBad>,
) -> Result<(), String>
where
    FOk: FnMut(ColumnBatch) -> Result<(), String>,
    FBad: FnMut(ColumnBatch) -> Result<(), String>,
{
    let (fmt, comp) = detect_file_format(rel)?;
    let (file, _, _) = fs_host.open_read(rel)?;
    match fmt {
        FileFormat::Csv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open CSV stream '{rel}': {e}"))?;
            stream_csv_source(dec, source, b',', DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Tsv => {
            let dec = StreamDecoder::with_kind(file, comp)
                .map_err(|e| format!("failed to open TSV stream '{rel}': {e}"))?;
            stream_csv_source(dec, source, b'\t', DEFAULT_BATCH_SIZE, sinks)
        }
        FileFormat::Json => stream_json_array_source(file, source, DEFAULT_BATCH_SIZE, sinks),
        FileFormat::Jsonl => stream_jsonl_source(file, source, DEFAULT_BATCH_SIZE, sinks),
        FileFormat::Parquet => {
            let mut br = BufReader::with_capacity(256 * 1024, file);
            stream_parquet_source(
                &mut br,
                source,
                opt.projected_source_cols.as_deref(),
                opt.predicate.as_ref(),
                sinks,
            )
        }
    }
}
